# Lean v4.35.0 Machine-Verification Receipt — Track5_Regime2_44x.patch

- Date: 2026-12-30 (Completed 20:45 EST / 2026-12-31T01:45Z)
- Host: local x86_64 workstation (Windows 11 x64, Intel Core 7 240H, 32 GB DDR5 RAM)
- Toolchain: `elan 4.5.0`, `Lean 4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `Lake 5.0.0-src+eb6cafb`
- Upstream Base Revision: `lsernau/grh-lean` main commit `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh` readable edition, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`)
- Local Verification Snapshot Branch & Commits: branch `regime2-11file-44x` local verification snapshot commit `07899150933090aaea2390422085b26560948772` (branched from local verification snapshot baseline `4ef9953`, with local Patch A verification snapshot `verified-2file-endgame` = `6a27b68` untouched). Note: `4ef9953`, `6a27b68`, and `0789915` are local verification snapshot commits distinct from public upstream `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`; external reproducers should apply `patches/Track5_Regime2_44x.patch` directly onto upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
- Isolated Build Root: `<workspace>/lean_build_lab/grh/` (clean checkout of `lsernau/grh-lean` readable edition)

## Exact Patch Metadata & SHA-256

- Patch File: `patches/Track5_Regime2_44x.patch` (UTF-8 without BOM, LF line endings)
- Patch Size: `74,615` bytes (`1,128` lines)
- Patch SHA-256: `8F7E71BE6DD89784C90596566CD0F46AC9528F7EA839AE8055A371011AB4DAEA`
- Reverse-Apply Check: `git apply --check --reverse Track5_Regime2_44x.patch` exited with code 0
- Sorry / Admit / Axiom Audit: 0 `sorry`, 0 `admit`, 0 new `axiom` declarations across all 11 modified files

## Exact 11 Files Changed (+353 Insertions, -218 Deletions)

- `grh/src/New/Determinant/AuxiliaryForms/PathData.lean`: +25 / -11
- `grh/src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean`: +2 / -2
- `grh/src/New/Determinant/AuxiliaryForms/Turns.lean`: +3 / -3
- `grh/src/New/Determinant/AuxiliaryForms/RegularParameters.lean`: +17 / -11
- `grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean`: +24 / -10
- `grh/src/New/Determinant/AuxiliaryForms/LastPath.lean`: +10 / -11
- `grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean`: +58 / -55
- `grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean`: +7 / -7
- `grh/src/New/Reduction/ShortAndEnough.lean`: +45 / -33
- `grh/src/New/Determinant/Twist/LongForms.lean`: +37 / -32
- `grh/src/New/Reduction/MainInequality.lean`: +125 / -43
- Unmodified Upstream Files (792 of 803 modules): `Magnitudes.lean`, `Moments.lean`, `MomentBounds.lean`, `FewTranslates.lean`, `Moduli.lean`, `FirstFactors.lean`, `OneSidedBound.lean`, `New/Main.lean`, `Main.lean`, `Statements.lean`, and all `Lib` modules remain byte-for-byte identical to baseline commit `72fead10`.

## Exact Regime II Parameters & Proved Quantitative Bounds

- Deep-Level Grid Exponent (`New.Data.gridLevelExp`): `K_0 = D.natX ^ 35` (lowered from baseline `D.natB`)
- Spreading Error Parameter (`New.Data.isSpread_goodPoincare`): `eps = (64 * D.x ^ 44)⁻¹`, giving `IsSpread D.goodPoincare (3 / 2 * (64 * D.x ^ 44)⁻¹)` (retaining the `O(D.b ^ (-4))` moment error from `MomentBounds.lean` to drive `eps` into the index-optimal Regime II window)
- Missing Dimension Share (`New.Data.enough_forms`): `n' / D.targetDim <= 1 / (2 * D.x ^ 44)` (vs baseline `4 / D.b ^ 2`)
- Translate Budget (`New.Data.enough_forms`): `#t * finrank ℂ D.ramifiedSourceForms <= 111 * D.targetDim * D.logX` (vs baseline `5 * D.targetDim * log (1 + 2 * D.b ^ 2)`)
- Doubled Index Error Per Target Dimension (`2 * indexPerDim`): `444 * D.logX * D.errorUnit <= (444 / 10 ^ 12) * loss` (vs baseline `20 * log (1 + 2 * D.b ^ 2) * D.errorUnit`, approximately `40 * loss + 13.8629 * D.errorUnit`, collapsing index error by a factor exceeding `9 * 10 ^ 10`)
- Achieved Auxiliary Squared Norm Bound (`New.Data.IsAuxiliaryForm.normSqAt_lift_le`): `((D.Θ 1) y).normSqAt σ <= Real.exp (D.x ^ 54 * D.b)` (and `New.Data.exists_span_short_lifts_eq_top` achieves `Real.exp (3 / 4 * D.x ^ 54 * D.b)`, lowered from baseline `Real.exp (2 * D.x₁ ^ 2 * D.b ^ 2)`)
- Auxiliary Completion Cost (`New.Data.mul_completion_cost_le`): `n' * (D.x ^ 54 * D.b + D.b) <= D.targetDim * (D.x ^ 10 * D.b)` (absorbed together with `D.targetDim * D.b` into `D.targetDim * (D.x⁻¹ * loss)` since `loss = D.f * D.a * D.logB ^ 4 >= D.x ^ 12 * D.b * D.logB ^ 4`)
- Permitted Auxiliary Height Ceiling `H_aux` (for `n' * (H_aux - D.mainAmount) <= D.targetDim * loss`): `H_aux = 2 * D.x ^ 44 * loss + D.mainAmount`, exceeding achieved log-norm `D.x ^ 54 * D.b` by a factor strictly above `2 * D.x ^ 2 * D.logB ^ 4`
- Theorem C Lower Bound (`New.Data.integral_forms_long`): `D.targetDim * (D.mainAmount - (1 + D.x⁻¹) * (D.f * D.a * D.logB ^ 4)) <= c + 2 * δ` (retaining the full `D.targetDim * D.mainAmount = (n + n') * D.mainAmount` contribution, strictly stronger than discarding `n' * D.mainAmount`, and allowing `MainInequality.lean` to keep `n * loss` unscaled when dividing by `n`)
- Proved Refined Endgame Formula (`New.star_inequality_refined`, writing `loss = D.f * D.a * D.logB ^ 4`):
  - `D.m * D.totalRemainder <= loss + (1 + (D.x ^ 44)⁻¹) * ((1 + D.x⁻¹) * loss + 444 * D.logX * D.errorUnit)`
- Proved Explicit Loss-Unit Ceiling (`New.star_inequality_two_add_eps`):
  - `D.m * D.totalRemainder <= (2 + (10 ^ 9)⁻¹) * (D.f * D.a * D.logB ^ 4)` (`<= 2.000000001` loss units)
- Reduction Ratio vs Baseline: Baseline `~88 * loss + 27.7259 * errorUnit` collapsed to `<= (2 + 10 ^ (-9)) * loss`, a verified `44.0x` reduction reaching within `10 ^ (-9)` of the irreducible `2 * loss` floor (`1 * loss` from Theorem A size plus `1 * loss` from `LiftVolumeHeight` denominatorBudget)
- Preserved Public Main Inequality (`New.star_inequality`): `D.m * D.totalRemainder <= D.f * D.a * D.logB ^ 5` (statement byte-for-byte unchanged)

## Pre-Diagnosed Lean 4.35.0 Compilation Traps Resolved

- Trap 1 (`HasLogBound` for `D.natX`): Added `hasLogBound_natX`, `instNeZeroNatX`, and `instNeZeroGridLevelExp` directly inside `PathData.lean` (avoiding any edit to `Magnitudes.lean` and keeping 779 of 803 cached `.olean` files valid).
- Trap 2 (`DeepLevelVanishing.lean` `dim_le` gap on `D.f`): Rewrote `Fintype.card (D.Y 0) = D.r` via `D.card_rowIndex`, proved `2 <= D.f * (D.r + 1)` via `D.nat_le_of_hasLogBound`, unfolded `A`, associated with `mul_assoc`, and closed with `omega`.
- Trap 3 (`DeepLevelVanishing.lean` `h_card_bound` with `β = √D.M ^ D.m`): Split the exponent `2 * (2 * D.ϱ + 2) + 2 = 2 + 4 * (D.ϱ + 1)` and bounded `(6 * D.liftWeight 0 w) ^ 4 <= √D.M` and `(card (D.Y 0 ⊕ Unit)) ^ 4 * (6 * D.liftWeight 0 w) ^ 2 <= √D.M` via `D.le_of_hasLogBound`, closing `√D.M ^ (D.ϱ + 2) <= β` from `D.m_eq_two_mul_varrho_add_two`.
- Trap 4 (`LastPath.lean` row bound and `boxes_lastPathColumns_le_natB_mul`): Extracted public `diagramWeight_le_of_isHCParam` in `RegularParameters.lean`, tightened `IsBranchingPairing.exists_equivariant` and `exists_lastPathBranching_equivariant` to `diagramWeight (rankAt fun _ => n') κ (τ, 0) + (e τ).natAbs`, and tightened `boxes_lastPathColumns_le_natB_mul` from `D.natB * D.r ^ 4` to `D.natB * D.natX ^ 17`, allowing `SpanningForms.lean` to prove `exp (D.x ^ 53 * D.b)` for period denominators and `exp (3 / 4 * D.x ^ 54 * D.b)` for short lifts cleanly.
- Trap 5 (`hasLogBound_add` `+ 1` upper slack): Split `D.x ^ 20 * D.b <= D.x ^ 54 * D.b / 12` in `SpanningForms.lean` and `D.x ^ 99 <= D.x ^ 54 * D.b / 4` in `LongForms.lean`, closing both exponential comparisons with `linarith`.

## Full Build & Rebuilt Cone Module Timings (Max 4 Workers, Zero OOM)

- Downstream Cone Rebuilt: All 24 modules in the transitive dependent cone of the 11 modified files compiled with 0 errors and 0 warnings in any modified file:
  - `New.Determinant.AuxiliaryForms.RegularParameters`: 221s
  - `New.Determinant.AuxiliaryForms.PathData`: 40s
  - `New.Determinant.AuxiliaryForms.GridFirstColumns`: 54s
  - `New.Determinant.AuxiliaryForms.Turns`: 40s
  - `New.Determinant.AuxiliaryForms.DeepLevelVanishing`: 47s
  - `New.Determinant.AuxiliaryForms.DiagonalTurns`: 42s
  - `New.Determinant.AuxiliaryForms.LastPath`: 40s
  - `New.Determinant.AuxiliaryForms.FirstPath`: 37s
  - `New.Determinant.AuxiliaryForms.SpanningForms`: 63s
  - `New.Spanning.SecondMoment.SpanningTheorem`: 32s
  - `New.Determinant.Chain.TriangleLifts`: 46s
  - `New.Determinant.Chain.ChainNorms`: 79s
  - `New.Determinant.Chain.NormOfChain`: 37s
  - `New.Congruences.GaloisRepresentations.RowsFromEigensystems`: 86s
  - `New.Congruences.FitTwistsExist`: 116s
  - `New.OneLift.ComparisonOperator.GluingMaps`: 125s
  - `New.OneLift.LiftVolumeHeight`: 51s
  - `New.Reduction.IntegralTargetForms`: 44s
  - `New.Reduction.ShortAndEnough`: 36s
  - `New.Determinant.Twist.LongForms`: 33s
  - `New.Reduction.MainInequality`: 29s
  - `New.Reduction.OneSidedBound`: 30s
  - `New.Main`: 27s
  - `Main`: 24s
- Full Wave Builder Verification (`python build_grh_waves.py`):
  - `=== WAVE BUILDER START: 803 modules in 54 waves (803 already built) ===`
  - `Build completed successfully (9850 jobs).`
  - `=== ALL DONE | EXIT=0 | TOTAL_MIN=0.81 ===`

## Verified Exported Theorem Axioms (`lake env lean scripts/PrintAxioms.lean`, Exit Code 0)

- `'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'riemannZeta_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'LFunction_eq_zero_re_of_isPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Direct Regime II Theorem Type & Axiom Check (`lake env lean <release_dir>/scripts/check_regime2.lean`, Exit Code 0 — All 11 of 11 Declarations Axiom-Audited)

- `@New.Data.gridLevelExp`: `{P : New.Parameters} -> {D : New.Data P} -> ℕ` -> `[propext, Classical.choice, Quot.sound]`
- `@New.Data.exists_span_short_lifts_eq_top`: spans `D.principalForms (D.spaceY 0)` with integral twisted lifts and `New.weylNormSq <= Real.exp (3 / 4 * D.x ^ 54 * D.b)` -> `[propext, Classical.choice, Quot.sound]`
- `@New.Data.isSpread_goodPoincare`: `New.IsSpread D.goodPoincare (3 / 2 * (64 * D.x ^ 44)⁻¹)` -> `[propext, Classical.choice, Quot.sound]`
- `@New.Data.enough_forms`: `0 < D.targetDim ∧ ∃ t, ↑t.card * ↑(Module.finrank ℂ ↥D.ramifiedSourceForms) <= 111 * ↑D.targetDim * D.logX ∧ (1 - 1 / (2 * D.x ^ 44)) * ↑D.targetDim <= ↑(Module.finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare s).range))` -> `[propext, Classical.choice, Quot.sound]`
- `@New.Data.IsAuxiliaryForm.normSqAt_lift_le`: `((D.Θ 1) y).normSqAt σ <= Real.exp (D.x ^ 54 * D.b)` -> `[propext, Classical.choice, Quot.sound]`
- `@New.Data.exists_span_isAuxiliaryForm_eq_top`: `Submodule.span ℂ {y | D.IsAuxiliaryForm γ y} = ⊤` -> `[propext, Classical.choice, Quot.sound]`
- `@New.Data.mul_completion_cost_le`: `(1 - 1 / (2 * D.x ^ 44)) * ↑D.targetDim <= ↑n -> D.targetDim = n + n' -> ↑n' * (D.x ^ 54 * D.b + D.b) <= ↑D.targetDim * (D.x ^ 10 * D.b)` -> `[propext, Classical.choice, Quot.sound]`
- `@New.Data.integral_forms_long`: `↑D.targetDim * (D.mainAmount - (1 + D.x⁻¹) * (↑D.f * ↑D.a * D.logB ^ 4)) <= c + 2 * δ` -> `[propext, Classical.choice, Quot.sound]`
- `@New.star_inequality_refined`: `↑D.m * D.totalRemainder <= ↑D.f * ↑D.a * D.logB ^ 4 + (1 + (D.x ^ 44)⁻¹) * ((1 + D.x⁻¹) * (↑D.f * ↑D.a * D.logB ^ 4) + 444 * D.logX * D.errorUnit)` -> `[propext, Classical.choice, Quot.sound]`
- `@New.star_inequality_two_add_eps`: `↑D.m * D.totalRemainder <= (2 + (10 ^ 9)⁻¹) * (↑D.f * ↑D.a * D.logB ^ 4)` -> `[propext, Classical.choice, Quot.sound]`
- `@New.star_inequality`: `↑D.m * D.totalRemainder <= ↑D.f * ↑D.a * D.logB ^ 5` -> `[propext, Classical.choice, Quot.sound]`

## Scope & Attribution Notice

- This receipt certifies machine compilation and Lean v4.35.0 kernel verification of the 11-file Track 5 Regime II optimization (`K_0 = D.natX ^ 35`, `eps = (64 * D.x ^ 44)⁻¹`, collapsing the endgame error budget 44.0x from approximately `88` loss units down to strictly under `(2 + 10 ^ (-9))` loss units) on top of Luke Sernau and Anthropic's `lsernau/grh-lean` (based on Levent Alpoge with Claude). It does not claim independent authorship of the underlying GRH proof or replacement of human peer review.
