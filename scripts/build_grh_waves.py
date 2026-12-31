import argparse
import os
import re
import shutil
import subprocess
import sys
import time
from collections import defaultdict, deque
from pathlib import Path


def resolve_grh_dir(cli_grh_dir: str | None) -> Path:
    if cli_grh_dir:
        raw = cli_grh_dir
    elif os.environ.get("GRH_DIR"):
        raw = os.environ["GRH_DIR"]
    else:
        raw = str(Path.cwd())
    grh_dir = Path(raw).expanduser().resolve()
    if not (grh_dir / "lakefile.toml").exists() or not (grh_dir / "src").is_dir():
        raise SystemExit(
            f"ERROR: '{grh_dir}' does not appear to be a grh-lean readable checkout "
            f"(expected lakefile.toml and src/ directory). Pass --grh-dir PATH or set GRH_DIR."
        )
    return grh_dir


def resolve_lake_executable() -> tuple[str, dict[str, str]]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
    found = shutil.which("lake", path=env.get("PATH"))
    if found:
        return found, env
    fallback = elan_bin / ("lake.exe" if os.name == "nt" else "lake")
    if fallback.exists():
        return str(fallback), env
    raise SystemExit(
        "ERROR: Could not locate 'lake' on PATH or in ~/.elan/bin. Install elan / Lean v4.35.0 first."
    )


def module_to_olean(build_lean: Path, mod: str) -> Path:
    return build_lean.joinpath(*mod.split(".")).with_suffix(".olean")


def discover_graph(src_dir: Path, roots: list[str]):
    mod_to_file = {}
    for p in src_dir.rglob("*.lean"):
        rel = p.relative_to(src_dir).with_suffix("")
        mod = ".".join(rel.parts)
        mod_to_file[mod] = p

    imports_re = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
    deps = {}
    for mod, p in mod_to_file.items():
        text = p.read_text(encoding="utf-8", errors="ignore")
        local_deps = [m for m in imports_re.findall(text) if m in mod_to_file]
        deps[mod] = local_deps

    # Restrict to transitive closure of roots
    needed = set()
    q = deque(roots)
    while q:
        m = q.popleft()
        if m in needed or m not in mod_to_file:
            continue
        needed.add(m)
        for d in deps[m]:
            if d not in needed:
                q.append(d)

    # Topological waves (Kahn's algorithm)
    indeg = {m: 0 for m in needed}
    rdeps = defaultdict(list)
    for m in needed:
        for d in deps[m]:
            if d in needed:
                indeg[m] += 1
                rdeps[d].append(m)

    waves = []
    frontier = sorted([m for m, deg in indeg.items() if deg == 0])
    seen = 0
    while frontier:
        waves.append(frontier)
        seen += len(frontier)
        nxt = []
        for m in frontier:
            for u in rdeps[m]:
                indeg[u] -= 1
                if indeg[u] == 0:
                    nxt.append(u)
        frontier = sorted(nxt)

    if seen != len(needed):
        raise RuntimeError(f"Cycle detected: {seen} vs {len(needed)}")
    return needed, waves


def run_lake(lake_exe: str, grh_dir: Path, env: dict[str, str], args: list[str]):
    proc = subprocess.run(
        [lake_exe] + args,
        cwd=str(grh_dir),
        env=env,
        capture_output=True,
        text=True,
    )
    return proc.returncode, proc.stdout, proc.stderr


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Bounded-concurrency topological wave builder for lsernau/grh-lean (grh/ readable edition). "
            "Prevents out-of-memory failures on 32 GB RAM workstations."
        )
    )
    parser.add_argument(
        "--grh-dir",
        default=None,
        help="Path to the grh-lean/grh directory containing lakefile.toml and src/ (defaults to GRH_DIR env var, then current working directory).",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=4,
        help="Maximum number of Lean modules built per Lake batch wave (default: 4).",
    )
    args = parser.parse_args(argv)
    if args.workers < 1:
        parser.error("--workers must be a positive integer")
    return args


def main(argv: list[str] | None = None):
    args = parse_args(argv)
    grh_dir = resolve_grh_dir(args.grh_dir)
    lake_exe, env = resolve_lake_executable()
    src_dir = grh_dir / "src"
    build_lean = grh_dir / ".lake" / "build" / "lib" / "lean"
    batch_size = args.workers

    t0 = time.time()
    # Build cone of Main + Statements (includes LongForms, MainInequality, OneSidedBound)
    needed, waves = discover_graph(src_dir, ["Main", "Statements"])
    total = len(needed)
    already = sum(1 for m in needed if module_to_olean(build_lean, m).exists())
    print(
        f"=== WAVE BUILDER START: {total} modules in {len(waves)} waves "
        f"({already} already built, workers={batch_size}) ===",
        flush=True,
    )

    done = already
    for wi, wave in enumerate(waves):
        todo = [m for m in wave if not module_to_olean(build_lean, m).exists()]
        if not todo:
            continue
        for bi in range(0, len(todo), batch_size):
            batch = todo[bi:bi + batch_size]
            bt0 = time.time()
            rc, out, err = run_lake(lake_exe, grh_dir, env, ["build"] + batch)
            dt = time.time() - bt0
            if rc != 0:
                # Retry one-by-one to distinguish transient mmap vs real Lean error
                print(f"[WAVE {wi+1}/{len(waves)}] Batch failed ({dt:.1f}s), retrying individually: {batch}", flush=True)
                for m in batch:
                    if module_to_olean(build_lean, m).exists():
                        done += 1
                        continue
                    mt0 = time.time()
                    rc1, out1, err1 = run_lake(lake_exe, grh_dir, env, ["build", m])
                    mdt = time.time() - mt0
                    if rc1 != 0:
                        print(f"FATAL LEAN ERROR in {m} ({mdt:.1f}s):", flush=True)
                        print(out1[-4000:], flush=True)
                        print(err1[-2000:], flush=True)
                        sys.exit(rc1)
                    done += 1
                    print(f"  [OK {done}/{total}] {m} ({mdt:.1f}s)", flush=True)
            else:
                done += len(batch)
                elapsed_min = (time.time() - t0) / 60.0
                print(f"[WAVE {wi+1}/{len(waves)} | {done}/{total} | {elapsed_min:.1f}m] Built {batch} ({dt:.1f}s)", flush=True)

    print("=== FINAL LAKE BUILD MAIN CHECK ===", flush=True)
    rc, out, err = run_lake(lake_exe, grh_dir, env, ["build", "Main"])
    print(out[-2000:], flush=True)
    if rc != 0:
        print(err[-2000:], flush=True)
        sys.exit(rc)

    print("=== RUNNING PRINTAXIOMS.LEAN ===", flush=True)
    rc, out, err = run_lake(lake_exe, grh_dir, env, ["env", "lean", "scripts/PrintAxioms.lean"])
    print(out, flush=True)
    if err:
        print(err, flush=True)
    total_min = (time.time() - t0) / 60.0
    print(f"=== ALL DONE | EXIT={rc} | TOTAL_MIN={total_min:.2f} ===", flush=True)
    sys.exit(rc)


if __name__ == "__main__":
    main()
