# Machine-Verified Endgame Refinements (2x and 44x Error Collapse) and Structural Obstruction Analysis for lsernau/grh-lean (Lean v4.35.0)

- **Author:** Jason Matthew Bolin (ORCID: 0009-0003-6792-0370; JBOSI LLC, Independent Research Division, Stuart and Juno Beach, Florida, USA)
- **Release:** v1.0.0 (December 30, 2026)
- **License:** Apache License, Version 2.0 (see `LICENSE` and `NOTICE`)
- **Pinned Upstream Base:** `lsernau/grh-lean` readable edition (`grh/`), commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean `v4.35.0` commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)

## Upstream Attribution and AI-Assisted Engineering Disclosure

This release is an independent verification, endgame error-budget refinement, and structural obstruction audit built on top of `lsernau/grh-lean` (readable edition, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Copyright 2026 Anthropic, PBC, licensed under Apache-2.0), written by Luke Sernau with Anthropic colleagues and Claude as a readable rewriting of Levent Alpoge's Lean 4 proof (with Claude), depending on Lean 4 and Mathlib4 (pinned at commit `56a00585`).

**AI-Assisted Engineering Disclosure:** Audit orchestration, independent source cross-auditing, mathematical obstruction derivation, and Lean patch engineering were performed by Jason Matthew Bolin using Google Gemini and Antigravity multi-agent workflows. All formal Lean theorems claimed in this package were independently compiled and kernel-checked by the deterministic Lean v4.35.0 compiler across all 803 modules with zero `sorry`, zero `admit`, zero new axioms, and verified standard axioms `[propext, Classical.choice, Quot.sound]`.

## Executive Summary of Machine-Verified Results

We release two standalone, mutually independent Apache-2.0 patches targeting `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, both compiled across all 803 modules of `grh/` in Lean v4.35.0 (`Build completed successfully (9850 jobs).`) with unchanged `Statements.lean`, `Main.lean`, `New/Main.lean`, `OneSidedBound.lean`, and `New.star_inequality`.

### 1. Patch A: Minimal Two-File 2x Endgame Refinement (`patches/Track8_Experimental_Endgame.patch`)

- **Diff Footprint:** 2 files only (`grh/src/New/Determinant/Twist/LongForms.lean` and `grh/src/New/Reduction/MainInequality.lean`; +57 insertions / -26 deletions; 7,563 bytes; SHA-256 `1E34A301178D1D8B94282092DF63C4D0816AFB653F0000145DE67C7BA3F150F4`).
- **Zero Touch to Spanning or AuxiliaryForms:** Leaves all of `AuxiliaryForms`, `Spanning`, `OneSidedBound.lean`, `New/Main.lean`, `Main.lean`, `Statements.lean`, and `Lib` byte-for-byte identical to commit `72fead10`.
- **Key Mechanism:** Absorbs both `d * b` terms jointly into `(1 / x) * loss` inside `LongForms.lean` (`integral_forms_long`: `D.targetDim * (D.mainAmount - (1 + D.x⁻¹) * loss) <= c + 2 * delta`) and retains the exact spanning proportion `q = 4 / b^2` (`dim <= n * (1 + 2 * q)`) instead of halving to `n >= dim / 2` in `MainInequality.lean`.
- **Verified Bound:** Proves `New.star_inequality_refined`, tightening the endgame error from baseline `~88 * loss + 27.7259 * errorUnit` down to strictly `< 42.86325 * loss` (where `loss = D.f * D.a * D.logB ^ 4`), and derives the original public `New.star_inequality` directly from it.
- **Verification Receipt:** `receipts/LEAN_V435_VERIFICATION_RECEIPT.md` (803/803 modules built, exit code 0, `[propext, Classical.choice, Quot.sound]`).

### 2. Patch B: 11-File Regime II 44.0x Endgame Collapse (`patches/Track5_Regime2_44x.patch`)

- **Diff Footprint:** 11 files across `AuxiliaryForms` (7 files), `SpanningTheorem.lean`, `ShortAndEnough.lean`, `LongForms.lean`, and `MainInequality.lean` (+353 insertions / -218 deletions; 74,615 bytes; SHA-256 `8F7E71BE6DD89784C90596566CD0F46AC9528F7EA839AE8055A371011AB4DAEA`). 792 of 803 modules remain byte-for-byte identical to commit `72fead10`.
- **Regime II Parameter Retuning:**
  - Deep-level grid exponent (`New.Data.gridLevelExp`): lowered from `D.natB` to `K_0 = D.natX ^ 35`.
  - Auxiliary squared norm (`New.Data.IsAuxiliaryForm.normSqAt_lift_le`): lowered from baseline `exp(2 * D.x_1 ^ 2 * D.b ^ 2)` to `exp(D.x ^ 54 * D.b)` (`exp(3 / 4 * D.x ^ 54 * D.b)` in `exists_span_short_lifts_eq_top`), eliminating both `D.x_1 ^ 2` and `D.b ^ 2` completely.
  - Spreading error (`New.Data.isSpread_goodPoincare`): retuned to Regime II `eps = (64 * D.x ^ 44)⁻¹` (using the existing `9 / D.b ^ 4` bound from `MomentBounds.lean`), yielding missing dimension share `n' / targetDim <= 1 / (2 * D.x ^ 44)` and translate budget `#t * finrank C D.ramifiedSourceForms <= 111 * D.targetDim * D.logX`.
  - Doubled index error per target dimension: collapsed from `20 * log(1 + 2 * b^2) * errorUnit` (~`40 * loss`) down to `444 * D.logX * D.errorUnit <= (444 / 10^12) * loss` (an index-error reduction exceeding `9 * 10^10`).
- **Verified 44.0x Collapse Theorem (`New.star_inequality_two_add_eps`):**
  - `D.m * D.totalRemainder <= (2 + (10 ^ 9)⁻¹) * (D.f * D.a * D.logB ^ 4)` (`<= 2.000000001` loss units).
  - Collapses the baseline `~88 * loss` endgame error budget by a machine-verified factor of **44.0x**, landing within `10^(-9)` of the irreducible `2 * loss` structural floor (`1 * loss` from Theorem A size plus `1 * loss` from `LiftVolumeHeight` denominatorBudget).
- **Verification Receipt:** `receipts/LEAN_V435_REGIME2_44X_RECEIPT.md` (all 24 downstream cone modules rebuilt with 0 errors and 0 warnings in modified files; full 803/803 wave verification exit code 0; 0 `sorry`; 0 new axioms; `[propext, Classical.choice, Quot.sound]`).

### 3. The Four-Sided Impossibility Tetrahedron on `AuxiliaryForms` Compression

Across four independent structural audits (`reports/TRACK3_*`, `TRACK4_*`, `TRACK5_*`, `TRACK8_*`), we establish that `New/Determinant/AuxiliaryForms` (11 files, 4,994 total code lines; 4,780 pure completion code lines, or 1.59% of `grh/`) is mathematically load-bearing and admits **0 deletable code lines** within the `grh-lean` architecture:

1. **Side 1 — Product-Formula Height Floor and Multi-Lift Overshoot (Track 3):** `TwistedLattice.covolume_add_index_nonneg` at `n = 0` enforces `b_short + b_denom >= D.mainAmount - D.b - loss`, while two-grid multi-lift exchange plus deep-level Poincare packing overshoots `D.mainAmount` by `>= Omega(x^35)`. Moreover, relaxing `eps` removes 0 of the 5 core subfolders of `New/Spanning`.
2. **Side 2 — Spanning-Side Obstruction at `n' = 0` (Track 4):** Driving `FewTranslates.lean` to `n' = 0` is blocked by Second-Moment Blindness (codimension up to `9 / (b^4 + 9)` invisible to `Moments.lean`), zero-exception global Gan-Gross-Prasad non-vanishing across `~b^(20 * x^21)` cuspidal representations, and tight-frame covering blowup `R(t) >= Omega(log D_X) >= 19 * x^21 * log b >> (1 / 4) * (log b)^2`.
3. **Side 3 — Determinant-Side Obstruction via Incomplete-Family Gram Bounds (Track 5):** Bypassing `AuxiliaryForms` for `n < targetDim` via an incomplete-family Gram determinant lower bound is blocked by five independent obstructions culminating in exact Bost-Gaudron Arakelov slope duality `deg_hat(W) = deg_hat(V) - deg_hat(V / W)`.
4. **Side 4 — Zero-LOC Compression Under Relaxed `H_aux <= exp(b^4)` (Track 8):** Even raising the auxiliary log-height budget to `H_aux = (1 / 145) * b^4 * f * a * (log b)^4` saves 0 LOC due to (a) strict indefiniteness of `Y_0` (`m / 2 >= 5,000` negative signs), (b) infinite-twist simultaneous `l`-adic integrality vs `D.targetDim >= b^(19 * x^21) >> H_aux`, (c) exact diagonal weight cancellation (`-w_{a+1} + w_{a+1} = 0`), unramifiedness, and the `s = 1` zeta pole under single-grid adjoint exchange, and (d) Block-Rule sign-alternation forcing `>= m` lifts and topological uniqueness of the all-definite path `TwoGridPath.last m` (all `m^2` turns).

## Package Directory Contents

- `README.md`: Package overview, attribution, reproduction instructions, and non-claims.
- `PREPRINT_GRH_LEAN_AUDIT_AND_44X_ENDGAME_REFINEMENT.md`: Technical preprint in UTF-8 Markdown.
- `PREPRINT_GRH_LEAN_AUDIT_AND_44X_ENDGAME_REFINEMENT.tex`: Publication-ready LaTeX (`article` class, standard packages only).
- `CLAIM_LEDGER.md`: Four-tier claim ledger (`[MACHINE-VERIFIED IN LEAN v4.35.0]`, `[ANALYTIC PROOF]`, `[PROVED OBSTRUCTION]`, `[EXPLICIT NON-CLAIMS]`).
- `CITATION.cff`: Machine-readable citation metadata (CFF 1.2.0).
- `LICENSE`: Exact Apache License, Version 2.0.
- `NOTICE`: Preserved Anthropic PBC notice verbatim plus Apache-2.0 Modification and Audit Notice.
- `patches/Track8_Experimental_Endgame.patch`: Patch A (2 files, +57/-26 lines, `< 42.86325 * loss`).
- `patches/Track5_Regime2_44x.patch`: Patch B (11 files, +353/-218 lines, `<= (2 + 10^(-9)) * loss`).
- `scripts/build_grh_waves.py`: 4-worker topological wave builder for 32 GB RAM hosts.
- `scripts/check_patched.lean`: Direct type and axiom verifier for Patch A declarations.
- `scripts/check_regime2.lean`: Direct type and axiom verifier for Patch B Regime II declarations.
- `receipts/LEAN_V435_VERIFICATION_RECEIPT.md`: Full Lean v4.35.0 machine-verification receipt for Patch A.
- `receipts/LEAN_V435_REGIME2_44X_RECEIPT.md`: Full Lean v4.35.0 machine-verification receipt for Patch B.
- `reports/TRACK3_AUXILIARY_FORMS_COMPRESSION_AUDIT.md`: Side 1 audit report.
- `reports/TRACK4_OPERATION_UNITY_SPANNING_AUDIT.md`: Side 2 audit report.
- `reports/TRACK5_OPTION_A_GRH_LEAN_OPTIMIZATION_AUDIT.md`: Side 3 audit and combined optimization blueprint.
- `reports/TRACK8_AUXILIARY_FORMS_B4_COMPRESSION_AUDIT.md`: Side 4 zero-LOC compression audit.
- `reports/TRACK8_INDEPENDENT_SOURCE_AUDIT_REPORT.md`: Independent cross-audit and Patch A mathematical derivation.
- `SHA256SUMS.txt`: Complete SHA-256 manifest of all files in this package.

## Step-by-Step Reproduction Instructions

Requires `elan` with Lean `v4.35.0` (automatically selected by `grh/lean-toolchain`), `git`, and Python 3.10+. On 32 GB RAM machines, use the cross-platform bounded-concurrency wave builder `scripts/build_grh_waves.py` (which resolves `grh/` via `--grh-dir`, the `GRH_DIR` environment variable, or the current working directory, and accepts `--workers N`, default 4) to prevent out-of-memory errors.

### Step 1: Clone and Pin Upstream `lsernau/grh-lean`

```bash
git clone https://github.com/lsernau/grh-lean.git
cd grh-lean
git checkout 72fead102f663d5c7a407964a13dc0cf9d977207
```

### Step 2: Apply Either Patch A or Patch B (Mutually Exclusive From Clean `72fead10`)

To reproduce **Patch A** (2-file, `< 42.86325 * loss`):

```bash
git apply --check /path/to/release_grh_lean_audit_v1/patches/Track8_Experimental_Endgame.patch
git apply /path/to/release_grh_lean_audit_v1/patches/Track8_Experimental_Endgame.patch
```

To reproduce **Patch B** (11-file Regime II, `<= (2 + 10^(-9)) * loss`) on a clean `72fead10` checkout:

```bash
git apply --check /path/to/release_grh_lean_audit_v1/patches/Track5_Regime2_44x.patch
git apply /path/to/release_grh_lean_audit_v1/patches/Track5_Regime2_44x.patch
```

Note: Local verification snapshot commit hashes (`4ef9953`, `6a27b68`, `0789915`) cited in the verification receipts refer solely to local build-snapshot commits in the author's verification repository and are distinct from public upstream `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`. External reproducers should always check out upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207` and apply the patch directly as shown above.

### Step 3: Fetch Pinned Mathlib Cache and Build All 803 Modules

```bash
cd grh
lake exe cache get
# Build with bounded wave concurrency (defaults to current working directory and 4 workers; also accepts --grh-dir and --workers):
python /path/to/release_grh_lean_audit_v1/scripts/build_grh_waves.py --grh-dir . --workers 4
# Or on high-RAM workstations (64+ GB RAM):
lake build Main
```

### Step 4: Verify Exported Axioms and Patched Theorem Types

```bash
# Run from inside grh/
lake env lean scripts/PrintAxioms.lean

# For Patch A:
lake env lean /path/to/release_grh_lean_audit_v1/scripts/check_patched.lean

# For Patch B:
lake env lean /path/to/release_grh_lean_audit_v1/scripts/check_regime2.lean
```

Every theorem printed by `scripts/PrintAxioms.lean`, `check_patched.lean`, and `check_regime2.lean` must report exclusively `[propext, Classical.choice, Quot.sound]` with exit code 0.

## Explicit Non-Claims

1. This release does **not** claim original authorship of the underlying proof of the Generalized Riemann Hypothesis or the Riemann Hypothesis.
2. This release is strictly an independent replay, machine-verified endgame refinement, and architectural obstruction analysis of `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
3. Machine verification in Lean v4.35.0 certifies logical validity relative to Lean's kernel and Mathlib's definitions (`Statements.lean`, `Main.lean`), and does **not** replace human peer review of the mathematical definitions or proof exposition.
4. Neither patch modifies `Statements.lean`, `Main.lean`, `New/Main.lean`, `OneSidedBound.lean`, or the compact edition.
