# Lean v4.35.0 Machine-Verification Receipt — Track8_Experimental_Endgame.patch

- Date: 2026-12-30 (Completed 7:09 PM EST)
- Host: local x86_64 workstation (Windows 11 x64, Intel Core 7 240H, 32 GB DDR5 RAM)
- Toolchain: `elan 4.5.0`, `Lean 4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `Lake 5.0.0-src+eb6cafb`
- Upstream Base Revision: `lsernau/grh-lean` main commit `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh` readable edition, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`)
- Isolated Build Root: `<workspace>/lean_build_lab/grh/` (clean checkout of `lsernau/grh-lean` readable edition; zero frozen archives or journal submission repositories touched)

## Exact Patch Diff Verified

- Modified Files (2 files only, +57 insertions, -26 deletions):
  - `grh/src/New/Determinant/Twist/LongForms.lean`
  - `grh/src/New/Reduction/MainInequality.lean`
- Unmodified Upstream Files: `AuxiliaryForms`, `Spanning`, `OneSidedBound.lean`, `New/Main.lean`, `Main.lean`, `Statements.lean`, and all `Lib` modules remain byte-for-byte identical to commit `72fead10`.

## Full Build & Kernel Verification Output

- Wave Build Summary: All 803 of 803 modules across 54 topological waves compiled cleanly with exit code 0 in 134.48 minutes (2h 14m 29s) using 4-worker wave concurrency (`build_grh_waves.py`).
- Final `lake build Main`: `Build completed successfully (9850 jobs).`
- Patch Modules Build Times:
  - `New.Determinant.Twist.LongForms`: 23.6s (0 errors, 0 warnings)
  - `New.Reduction.MainInequality`: 24.6s (0 errors, 0 warnings)
  - `New.Reduction.OneSidedBound`: 22.1s (0 errors, 0 warnings)
  - `New.Main`: 20.5s (0 errors, 0 warnings)
  - `Main`: 19.5s (0 errors, 0 warnings)

## Verified Exported Theorem Axioms (`lake env lean scripts/PrintAxioms.lean`)

- `riemannHypothesis`: `[propext, Classical.choice, Quot.sound]`
- `riemannZeta_eq_zero_re`: `[propext, Classical.choice, Quot.sound]`
- `LFunction_ne_zero_of_half_lt_re`: `[propext, Classical.choice, Quot.sound]`
- `LFunction_eq_zero_re`: `[propext, Classical.choice, Quot.sound]`
- `LFunction_eq_zero_re_of_isPrimitive`: `[propext, Classical.choice, Quot.sound]`

## Direct Patched-Theorem Type & Axiom Check (`check_patched.lean`, exit code 0)

- `@New.Data.integral_forms_long`: `D.targetDim * (D.mainAmount - (1 + D.x⁻¹) * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ` -> `[propext, Classical.choice, Quot.sound]`
- `@New.star_inequality_refined`: `D.m * D.totalRemainder ≤ (1 + 2 * (4 / D.b ^ 2)) * ((2 + D.x⁻¹) * (D.f * D.a * D.logB ^ 4) + 20 * Real.log (1 + 2 * D.b ^ 2) * D.errorUnit)` -> `[propext, Classical.choice, Quot.sound]`
- `@New.star_inequality`: `D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5` -> `[propext, Classical.choice, Quot.sound]`

## Scope & Attribution Notice

- This receipt certifies machine compilation of the two-file endgame error refinement (`42.86325` loss units vs original `~88` loss units) on top of Luke Sernau and Anthropic's `lsernau/grh-lean` (based on Levent Alpoge with Claude). It does not claim independent authorship of the underlying GRH proof or replacement of human peer review.
