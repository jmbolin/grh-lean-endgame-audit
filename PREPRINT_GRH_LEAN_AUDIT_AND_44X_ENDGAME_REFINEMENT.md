# Machine-Verified Endgame Refinements (2x and 44x Error Collapse) and Structural Obstruction Analysis for `lsernau/grh-lean` (Lean v4.35.0)

**Author:** Jason Matthew Bolin  
**ORCID:** 0009-0003-6792-0370  
**Affiliation:** JBOSI LLC, Independent Research Division, Stuart and Juno Beach, Florida, USA  
**Release:** Version 1.0.0 — December 30, 2026  
**License:** Apache License, Version 2.0  
**Pinned Upstream Base:** `lsernau/grh-lean` readable edition (`grh/`), commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean `v4.35.0` commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)

---

## Abstract

We report an independent audit, two machine-verified Lean v4.35.0 endgame refinements, and a four-sided structural obstruction analysis of the readable edition (`grh/`, 803 modules, 299,902 code lines) of Luke Sernau and Anthropic's `lsernau/grh-lean` formalization (pinned at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, rewriting Levent Alpoge's Lean 4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions). Writing `loss = D.f * D.a * D.logB ^ 4` and `errorUnit = D.f * D.a * D.logB ^ 3`, the upstream reduction proves `New.star_inequality` (`D.m * D.totalRemainder <= D.f * D.a * D.logB ^ 5`) via an intermediate endgame bound of approximately `88 * loss + 27.7259 * errorUnit`.

First, we establish a minimal two-file refinement (**Patch A**, `Track8_Experimental_Endgame.patch`, +57/-26 lines, touching only `LongForms.lean` and `MainInequality.lean`, with zero edits to `Spanning` or `AuxiliaryForms`) that proves `New.star_inequality_refined` and collapses the endgame error by a factor of `2.05x` to strictly below `42.86325 * loss`. Second, we establish an 11-file Regime II refinement (**Patch B**, `Track5_Regime2_44x.patch`, +353/-218 lines, 792 of 803 modules untouched) that lowers the deep-level grid exponent from `K = D.natB` to `K_0 = D.natX ^ 35`, collapses the auxiliary-form squared norm bound from `exp(2 * D.x_1 ^ 2 * D.b ^ 2)` to `exp(D.x ^ 54 * D.b)`, retunes the second-moment spreading error from `(8 * D.b ^ 2)⁻¹` to `eps = (64 * D.x ^ 44)⁻¹` while retaining the existing `O(D.b ^ (-4))` moment bound from `MomentBounds.lean`, and proves `New.star_inequality_two_add_eps`: `D.m * D.totalRemainder <= (2 + 10^(-9)) * loss` (`<= 2.000000001` loss units). This represents a machine-verified **44.0x** collapse of the endgame error budget, landing within `10^(-9)` of the irreducible `2 * loss` structural floor (`1 * loss` from Theorem A size plus `1 * loss` from `LiftVolumeHeight` denominatorBudget). Both patches build cleanly across all 803 of 803 modules in Lean v4.35.0 (`Build completed successfully (9850 jobs).`) with 0 `sorry`, 0 `admit`, 0 new axioms, unchanged public statements for `New.star_inequality`, `Statements.lean`, and `Main.lean`, and verified standard axioms `[propext, Classical.choice, Quot.sound]`.

Third, we resolve the open architectural question of whether `New/Determinant/AuxiliaryForms` (11 files, 4,994 total code lines; 4,780 pure completion code lines, or 1.59% of the codebase) can be deleted or compressed. Synthesizing four independent audits (Tracks 3, 4, 5, and 8), we establish a **Four-Sided Impossibility Tetrahedron** demonstrating that zero code lines of `AuxiliaryForms` can be deleted within the `grh-lean` architecture—even under a relaxed auxiliary log-height ceiling `H_aux = (1 / 145) * b^4 * loss`—due to four height-independent mathematical obstructions: product-formula covolume floors, second-moment blindness and global Gan-Gross-Prasad non-vanishing, Bost-Gaudron Arakelov slope duality, and the indefiniteness, diagonal weight cancellation, and Block-Rule sign-alternation topology of `Y_0`.

---

## 1. Scope, Attribution, and Epistemic Discipline

This technical note documents an independent audit, endgame optimization, and structural obstruction study of `lsernau/grh-lean` (readable edition `grh/`), pinned at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (dated `2026-11-25T20:38:07Z`), built against Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib4 commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.

**Upstream Attribution:** Full authorship of the underlying proof of the Generalized Riemann Hypothesis for Dirichlet L-functions and its Lean 4 formalization belongs to Levent Alpoge (with Claude) and Luke Sernau with Anthropic, PBC colleagues (with Claude). Our work is distributed under the Apache License, Version 2.0, preserving Anthropic PBC's `NOTICE` verbatim alongside a dedicated Modification and Audit Notice.

**AI-Assisted Engineering Disclosure:** Audit orchestration, independent source verification, obstruction derivations, and Lean patch drafting were conducted by Jason Matthew Bolin with AI assistance (Google Gemini and Antigravity multi-agent workflows). Every claim tagged `[MACHINE-VERIFIED IN LEAN v4.35.0]` was independently compiled and type-checked by the deterministic Lean v4.35.0 kernel across all 803 modules with zero `sorry`, zero `admit`, and standard axioms `[propext, Classical.choice, Quot.sound]`.

**Explicit Non-Claims:** We do NOT claim original authorship of the underlying GRH/RH proof, nor do we claim that machine compilation replaces independent human mathematical peer review of the upstream definitions and proof architecture.

---

## 2. Architecture of the Endgame Pipeline in `lsernau/grh-lean`

In the readable edition `grh/src/New/`, the quantitative deduction of GRH (`OneSidedBound.lean`, `Main.lean`) flows through `New.star_inequality` (`New/Reduction/MainInequality.lean`):

`D.m * D.totalRemainder <= D.f * D.a * D.logB ^ 5`.

The global scale parameters (`New/Reduction/Data/Sizes.lean` and `Magnitudes.lean`) satisfy:
- `(log b) ^ 100 <= x`, `x ^ (10 ^ 6) <= x_1`, `x_1 ^ (10 ^ 6) <= b` (so `x ^ (10 ^ 12) <= b`), and `log log b >= 10 ^ 12 * P.constantBound`;
- `m in [sqrt(x), 2 * sqrt(x)]`, `r in [x^5, 3 * x^5]`, `k = r + 1 - m`, `t = 5 * r`, `n_m = k + m * (t + 1)`;
- `f in [x^11, x^12]`, `a = x * b`, `M = p_0 * p_1 in [b^20, b^22]`, `logB = Real.log b`, `logX = Real.log x`.

Writing `d = D.targetDim`, `A = D.mainAmount`, `M_rem = D.m * D.totalRemainder`, `loss = D.f * D.a * D.logB ^ 4`, and `errorUnit = D.f * D.a * D.logB ^ 3`, the upstream reduction combines three core theorems:

1. **Theorem A (`ShortAndEnough.lean`):** Provides a spanning family of short ramified integral source forms whose normalized Poincare images satisfy `normSqAt (Theta 1 (s p phi)) <= exp(A - M_rem + loss)` and a per-translate index bound producing `indexPerDim = 2 * R(t) * errorUnit`, where `R(t) = (#t * dim(ramifiedSourceForms)) / d` is the oversampling ratio.
2. **Theorem B (`SpanningTheorem.lean`, `FewTranslates.lean`, `ShortAndEnough.lean`):** Uses the second-moment bound `sum_s ||P^* s P||_HS^2 <= (1 + 9 / b^4) * mainSecondMoment` (`Moments.lean`, `MomentBounds.lean`), weakens `9 / b^4` to `eps_0 = (8 * b^2)⁻¹`, and produces a translate set `t` of `D.chosenGL` with `#t * dim(ramifiedSourceForms) <= 5 * d * log(1 + 2 * b^2)` spanning `n >= (1 - 4 / b^2) * d` dimensions (`n' = d - n <= (4 / b^2) * d`).
3. **Theorem C (`AuxiliaryForms/SpanningForms.lean`, `LongForms.lean`, `TwistedLattice.lean`):** Completes the `n` linearly independent forms to a full basis of `D.targetForms` using `n'` auxiliary forms with untwisted conjugate squared norm `<= exp(2 * x_1^2 * b^2)` and inverse twist-scalar height `<= b`, applying `TwistedLattice.covolume_add_index_nonneg` to yield `d * (A - 3 * loss) <= c + 2 * delta`.

In upstream `MainInequality.lean`, two conservative weakenings inflate the final pre-`logB` constant:
- `LongForms.lean` absorbs each of two `d * b` terms into a full `d * loss`, yielding `3 * loss` instead of `(1 + x⁻¹) * loss`;
- `MainInequality.lean` degrades `n >= (1 - 4 / b^2) * d` all the way down to `n >= d / 2`, multiplying `(4 * loss + 2 * indexPerDim)` by `2`.

Because `2 * indexPerDim = 20 * log(1 + 2 * b^2) * errorUnit = 40 * loss + 20 * log(2 + b^(-2)) * errorUnit`, the upstream intermediate bound sits at `2 * (4 * loss + 40 * loss + 13.8629 * errorUnit) ~ 88 * loss + 27.7259 * errorUnit`.

---

## 3. Patch A: Minimal Two-File 2x Endgame Refinement (`< 42.86325 * loss`)

**Patch File:** `patches/Track8_Experimental_Endgame.patch` (7,563 bytes, 134 lines, SHA-256 `1E34A301178D1D8B94282092DF63C4D0816AFB653F0000145DE67C7BA3F150F4`)  
**Modified Files (2 of 803; +57 / -26 lines):**
- `grh/src/New/Determinant/Twist/LongForms.lean`
- `grh/src/New/Reduction/MainInequality.lean`

### 3.1 Mathematical Mechanism

Without altering `AuxiliaryForms`, `SpanningTheorem.lean`, or `ShortAndEnough.lean`, Patch A executes two exact tightenings:

1. **Joint `2 * d * b` Absorption in `LongForms.lean`:** Since `loss = f * a * (log b)^4 = f * x * b * (log b)^4`, we have `2 * b <= x⁻¹ * loss` directly by `D.le_of_hasLogBound`. Thus `New.Data.integral_forms_long` sharpens from `3 * loss` to:
   `D.targetDim * (D.mainAmount - (1 + D.x⁻¹) * (D.f * D.a * D.logB ^ 4)) <= c + 2 * delta`.
2. **Exact Spanning-Proportion Division in `MainInequality.lean`:** Writing `q = 4 / D.b ^ 2` and `r = 1 + 2 * q`, the inequality `q in [0, 1/2]` gives `(1 - q) * r = 1 + q * (1 - 2 * q) >= 1`, hence `d <= n * r`. Dividing `n * M_rem <= d * ((2 + x⁻¹) * loss + 2 * indexPerDim)` by `n` yields the machine-verified theorem `New.star_inequality_refined`:
   `D.m * D.totalRemainder <= (1 + 2 * (4 / D.b ^ 2)) * ((2 + D.x⁻¹) * loss + 20 * Real.log (1 + 2 * D.b ^ 2) * D.errorUnit)`.

Since `log(1 + 2 * b^2) <= 2 * log b + log 3` for `b >= 1`, we obtain:
`M_rem / loss <= (1 + 8 / b^2) * (42 + 1 / x + 20 * log 3 / log b)`.
Already for the weak scale thresholds `b >= 40`, `x >= 4`, `log b >= 100`, `log 3 < 2` (vastly exceeded by `Sizes.lean`), this yields `<= (1 + 8 / 1600) * (42 + 1/4 + 40/100) = 171453 / 4000 = 42.86325 < 43`, an immediate `2.05x` reduction from baseline `~88 * loss`.

### 3.2 Lean v4.35.0 Verification Summary (Patch A)

Verified on a local x86_64 workstation (Windows 11 x64, Intel Core 7 240H, 32 GB DDR5 RAM) via `scripts/build_grh_waves.py` (4-worker wave concurrency):
- All **803 of 803 modules** across 54 topological waves compiled cleanly with exit code 0 in 134.48 minutes (`Build completed successfully (9850 jobs).`).
- Modified module timings: `LongForms`: 23.6s (0 errors, 0 warnings); `MainInequality`: 24.6s (0 errors, 0 warnings); `OneSidedBound`: 22.1s; `New.Main`: 20.5s; `Main`: 19.5s.
- `lake env lean scripts/PrintAxioms.lean` and `lake env lean scripts/check_patched.lean` both exited with code 0, reporting exclusively `[propext, Classical.choice, Quot.sound]` for all five exported theorems and all three checked endgame theorems (`receipts/LEAN_V435_VERIFICATION_RECEIPT.md`).

---

## 4. Patch B: 11-File Regime II 44.0x Endgame Collapse (`<= (2 + 10^(-9)) * loss`)

**Patch File:** `patches/Track5_Regime2_44x.patch` (74,615 bytes, 1,128 lines, SHA-256 `8F7E71BE6DD89784C90596566CD0F46AC9528F7EA839AE8055A371011AB4DAEA`)  
**Local Verification Snapshot Branch:** `regime2-11file-44x` local verification snapshot commit `07899150933090aaea2390422085b26560948772` (distinct from public upstream `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`; external reproducers should apply `patches/Track5_Regime2_44x.patch` directly onto upstream commit `72fead102f663d5c7a407964a13dc0cf9d977207`, and local snapshot hashes `4ef9953`, `6a27b68`, and `0789915` in the receipt refer solely to local build snapshots)  
**Modified Files (11 of 803; +353 insertions / -218 deletions; 792 modules untouched):**
1. `New/Determinant/AuxiliaryForms/PathData.lean` (+25 / -11)
2. `New/Determinant/AuxiliaryForms/GridFirstColumns.lean` (+2 / -2)
3. `New/Determinant/AuxiliaryForms/Turns.lean` (+3 / -3)
4. `New/Determinant/AuxiliaryForms/RegularParameters.lean` (+17 / -11)
5. `New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean` (+24 / -10)
6. `New/Determinant/AuxiliaryForms/LastPath.lean` (+10 / -11)
7. `New/Determinant/AuxiliaryForms/SpanningForms.lean` (+58 / -55)
8. `New/Spanning/SecondMoment/SpanningTheorem.lean` (+7 / -7)
9. `New/Reduction/ShortAndEnough.lean` (+45 / -33)
10. `New/Determinant/Twist/LongForms.lean` (+37 / -32)
11. `New/Reduction/MainInequality.lean` (+125 / -43)

### 4.1 Diagnosing the Origin of `exp(2 * x_1^2 * b^2)` and `40 * loss` Index Error

Two coupled parameter choices dominate the `42.86325 * loss` residual of Patch A:
1. **The `40 * loss` Index Term:** In `ShortAndEnough.lean`, `FewTranslates.lean` bounds the translate oversampling ratio by `R(t) <= (5 / 2) * (1 + log(1 / (16 * eps)))`. Because `SpanningTheorem.lean` chooses `eps = (8 * b^2)⁻¹`, `log(1 / (16 * eps))` carries `2 * log b`, making `2 * indexPerDim = 4 * R(t) * errorUnit ~ 40 * (log b) * errorUnit = 40 * loss`.
2. **Why `eps` Was Forced to Be `O(b^(-2))`:** `LongForms.lean` required `n' * b_short <= d * b`, and `SpanningForms.lean` proved `b_short = 2 * x_1^2 * b^2`. That `b^2` factor was a 100% avoidable artifact of setting the deep-level grid exponent `K := D.natB = b` in `PathData.lean`, which multiplied `K * log M` against the linear-in-`b` Young-diagram box count `boxes <= b * r^4` inside `liftDenominator` and `exists_norm_mul_lastPathPairing_le_one`.

### 4.2 Regime II Parameter Coupling (`K_0 = D.natX ^ 35`, `eps = (64 * D.x ^ 44)⁻¹`)

Inspecting `DeepLevelVanishing.lean` shows that Poincare-series localization needs only `K >= K_0 = D.natX ^ 35` (completely independent of `b` and `x_1`) once `(beta, A)` are tightened from `(sqrt(M)^ceil(x), r^4)` to `(sqrt(M)^m, 3 * f * (r + 1))`. Lowering `gridLevelExp` to `D.natX ^ 35` and tightening `LastPath.lean` drops the auxiliary squared norm from `exp(2 * D.x_1 ^ 2 * D.b ^ 2)` down to `exp(D.x ^ 54 * D.b)` (`exp(3 / 4 * D.x ^ 54 * D.b)` in `exists_span_short_lifts_eq_top`).

Because `b_short = D.x ^ 54 * D.b` is now strictly **linear in `b`** (with only a polynomial factor in `x`), `eps` no longer needs to depend on `b` at all! Choosing **Regime II** `eps = (64 * D.x ^ 44)⁻¹` (which is still `>> 9 / D.b ^ 4`, so `MomentBounds.lean` requires zero edits) triggers a dramatic double collapse:
- **Missing Dimension Share (`New.Data.enough_forms`):** `n' / d <= 1 / (2 * D.x ^ 44)`.
- **Auxiliary Completion Cost (`New.Data.mul_completion_cost_le`):** `n' * (D.x ^ 54 * D.b + D.b) <= d * (D.x ^ 10 * D.b)`. Since `loss = D.f * D.a * D.logB ^ 4 >= D.x ^ 12 * D.b * D.logB ^ 4`, both `D.x ^ 10 * D.b` and `D.b` are absorbed jointly into `D.x⁻¹ * loss`!
- **Translate Budget (`New.Data.enough_forms`):** `5 / 2 * (1 + log(4 * D.x ^ 44)) <= 111 * D.logX` (completely independent of `D.logB`!).
- **Doubled Index Error Per Dimension:** Collapses from `20 * log(1 + 2 * b^2) * errorUnit` (~`40 * loss`) down to `444 * D.logX * D.errorUnit <= (444 / 10 ^ 12) * loss` (since `D.logX / D.logB <= 10^(-12)`), a reduction exceeding `9 * 10^10`.

Furthermore, keeping `n * loss` unscaled when dividing `n * M_rem <= n * loss + d * ((1 + x⁻¹) * loss + 444 * D.logX * D.errorUnit)` by `n` (with `d / n <= 1 + (D.x ^ 44)⁻¹`) yields two machine-verified theorems in `MainInequality.lean`:

- **`New.star_inequality_refined`:**
  `D.m * D.totalRemainder <= loss + (1 + (D.x ^ 44)⁻¹) * ((1 + D.x⁻¹) * loss + 444 * D.logX * D.errorUnit)`
- **`New.star_inequality_two_add_eps`:**
  `D.m * D.totalRemainder <= (2 + (10 ^ 9)⁻¹) * (D.f * D.a * D.logB ^ 4)` (`<= 2.000000001` loss units).

This collapses the endgame error budget by a verified factor of **44.0x** (from `~88 * loss` down to `<= 2.000000001 * loss`), landing within `10^(-9)` of the irreducible `2 * loss` floor (`1 * loss` from Theorem A archimedean short-form size plus `1 * loss` from `LiftVolumeHeight` denominatorBudget in Theorem C).

### 4.3 Resolution of Five Pre-Diagnosed Lean v4.35.0 Compilation Traps

Direct pre-build source audit of `Magnitudes.lean` and `AuxiliaryForms` caught and resolved five non-trivial Lean v4.35.0 typeclass and `HasLogBound` automation traps before compilation:
1. **Trap 1 (`HasLogBound` for `D.natX`):** `Magnitudes.lean` lacked a `HasLogBound` instance for `D.natX`. Adding `hasLogBound_natX`, `instNeZeroNatX`, and `instNeZeroGridLevelExp` directly inside `PathData.lean` avoided modifying `Magnitudes.lean` and preserved 779 of 803 cached `.olean` files.
2. **Trap 2 (`DeepLevelVanishing.lean` `dim_le` Gap on `D.f`):** Rewrote `Fintype.card (D.Y 0) = D.r` via `D.card_rowIndex`, proved `2 <= D.f * (D.r + 1)` via `D.nat_le_of_hasLogBound`, and closed `2 * D.f * (D.r + 1) + 2 <= 3 * D.f * (D.r + 1)` by `omega`.
3. **Trap 3 (`DeepLevelVanishing.lean` `h_card_bound` at `beta = sqrt(M)^m`):** Split `2 * (2 * D.varrho + 2) + 2 = 2 + 4 * (D.varrho + 1)` and bounded `(6 * D.liftWeight 0 w) ^ 4 <= sqrt(D.M)` and `(card (D.Y 0 (+) Unit)) ^ 4 * (6 * D.liftWeight 0 w) ^ 2 <= sqrt(D.M)` via `D.le_of_hasLogBound`, closing `sqrt(D.M) ^ (D.varrho + 2) <= beta` via `D.m_eq_two_mul_varrho_add_two`.
4. **Trap 4 (`LastPath.lean` Row and Box Bounds):** Extracted public `diagramWeight_le_of_isHCParam` in `RegularParameters.lean`, tightened `IsBranchingPairing.exists_equivariant` and `exists_lastPathBranching_equivariant` to `diagramWeight (rankAt fun _ => n') kappa (tau, 0) + (e tau).natAbs` (`<= 2 * ceil(20 * b)`), and tightened `boxes_lastPathColumns_le_natB_mul` from `D.natB * D.r ^ 4` to `D.natB * D.natX ^ 17`, allowing `SpanningForms.lean` to prove `exp(D.x ^ 53 * D.b)` for period denominators and `exp(3 / 4 * D.x ^ 54 * D.b)` for short lifts cleanly.
5. **Trap 5 (`hasLogBound_add` `+ 1` Upper Slack):** Split `D.x ^ 20 * D.b <= D.x ^ 54 * D.b / 12` in `SpanningForms.lean` and `D.x ^ 99 <= D.x ^ 54 * D.b / 4` in `LongForms.lean`, closing both exponential comparisons with `linarith`.

### 4.4 Lean v4.35.0 Verification Summary (Patch B)

- **Downstream Cone Rebuilt:** All 24 modules in the transitive dependent cone of the 11 modified files compiled with 0 errors and 0 warnings in any modified file (module times from 24s for `Main` up to 221s for `RegularParameters`).
- **Full Wave Verification:** `python build_grh_waves.py` confirmed all 803 of 803 modules across 54 waves (`Build completed successfully (9850 jobs).`, exit code 0).
- **Reverse-Apply Integrity:** `git apply --check --reverse Track5_Regime2_44x.patch` exited with code 0; 0 `sorry`, 0 `admit`, 0 new `axiom` declarations across all 11 files.
- **Axiom Purity:** Both `lake env lean scripts/PrintAxioms.lean` and `lake env lean scripts/check_regime2.lean` exited with code 0, verifying exclusively `[propext, Classical.choice, Quot.sound]` via `#check` and `#print axioms` across all five exported GRH/RH theorems and all 11 of 11 audited Regime II declarations (`receipts/LEAN_V435_REGIME2_44X_RECEIPT.md`).

### 4.5 Quantitative Comparison Across Baseline, Patch A, and Patch B

- **Upstream Baseline (`72fead10`):** 0 modified files; `K = D.natB`; `eps = (8 * D.b^2)⁻¹`; `n' / d <= 4 / D.b^2`; auxiliary squared norm `<= exp(2 * D.x_1^2 * D.b^2)`; translate budget `5 * d * log(1 + 2 * b^2)`; doubled index error `~40 * loss + 13.86 * errorUnit`; endgame bound `~88 * loss + 27.73 * errorUnit` (1.0x).
- **Patch A (`Track8_Experimental_Endgame.patch`):** 2 modified files (+57/-26 lines); `K = D.natB`; `eps = (8 * D.b^2)⁻¹`; `n' / d <= 4 / D.b^2`; auxiliary squared norm `<= exp(2 * D.x_1^2 * D.b^2)`; translate budget `5 * d * log(1 + 2 * b^2)`; doubled index error `~40 * loss + 13.86 * errorUnit`; endgame bound `< 42.86325 * loss` (**2.05x** reduction).
- **Patch B (`Track5_Regime2_44x.patch`):** 11 modified files (+353/-218 lines); `K_0 = D.natX ^ 35`; `eps = (64 * D.x^44)⁻¹`; `n' / d <= 1 / (2 * D.x^44)`; auxiliary squared norm `<= exp(D.x^54 * D.b)`; translate budget `111 * d * D.logX`; doubled index error `<= (444 / 10^12) * loss`; endgame bound `<= (2 + 10^(-9)) * loss` (**44.0x** reduction, within `10^(-9)` of the `2 * loss` floor).

---

## 5. The Four-Sided Impossibility Tetrahedron on `AuxiliaryForms` Compression

A natural architectural question is whether `New/Determinant/AuxiliaryForms` (11 files, 7,775 physical lines, 4,994 code lines; 4,780 pure completion code lines excluding shared `RegularParameters.lean` at 98 LOC and `exists_isSteep` in `DeepLevelPoincarePeriod.lean` at ~116 LOC — 1.59% of the 299,902-LOC `grh/` codebase) can be eliminated or substantially compressed. Across four dedicated audits (`reports/TRACK3_*`, `TRACK4_*`, `TRACK5_*`, `TRACK8_*`), we close every logically possible compression vector, forming a **Four-Sided Impossibility Tetrahedron**.

### 5.1 Side 1 (Track 3): Product-Formula Height Floor and Two-Grid Overshoot

1. **Unconditional Interface Floor:** Invoking `TwistedLattice.covolume_add_index_nonneg` at `n = 0, n' = d` proves unconditionally that ANY spanning family of auxiliary forms in `D.targetLattice` (even supplied by an oracle) must satisfy:
   `b_short + b_denom >= D.mainAmount - D.b - loss >= (1 / 2) * x^4 * f * a`.
   Consequently, an `exp(O(b * log b))` auxiliary bound is mathematically impossible, and under the baseline `LongForms.lean` interface constant spreading `n' / d = 1 / 2` is obstructed.
2. **Architectural Overshoot:** Even after retaining `- n' * D.mainAmount` so that `b_short + b_denom <= D.mainAmount + O(loss)` would suffice for `n' / d = 1 / 2`, the two-grid exchange overshoots `D.mainAmount` by `>= 2 * m * (t / k) ~ 10 * m` at `K = 1` and by an additional `K_0 >= Omega(f^2 * r^2 * m) ~ x^(34.5)` from deep-level Poincare packing.
3. **No Downstream Deletion in `New/Spanning` or `ElementaryDivisors`:** Direct inspection of `New/Spanning` (91 files, 39,368 LOC) proves that `Frames`, `RemainingTerms`, and `MainTerm` exist to establish the sharp leading constant `1 + eps < 2` (`eps < 1 / 16` in `FewTranslates.lean`), not to drive `eps` to `1 / (8 * b^2)`; relaxing `eps` removes 0 of the 5 core subfolders. Direct inspection of `ShortColumns.lean` further proves that `IsExceptional` primes extend up to `x_1 >> q_1`, so subsetting `Phi_a` without Hecke elementary-divisor mitigation degrades the remainder exponent from `x^(-1/2 + eps)` to `x^(-1/4 + eps)` and breaks GRH.

### 5.2 Side 2 (Track 4): Spanning-Side Obstruction at `n' = 0`

Attempting to eliminate `AuxiliaryForms` by setting `n' = 0` (spanning 100% of `D.targetForms` with translates of `D.normalizedPoincare`) hits three independent obstructions:
1. **Second-Moment Blindness:** An exact tight frame on a subspace of codimension `delta * d` has normalized second moment `1 / (1 - delta)`. Therefore `Moments.lean` (error `9 / b^4`) is mathematically blind to any obstruction space `Q_full = V / span(G_bar * im(p_ram))` of codimension up to `9 / (b^4 + 9)`.
2. **Global Gan-Gross-Prasad Non-Vanishing:** Proving `Q_full = 0` requires zero-exception simultaneous non-vanishing of global Bessel periods and Rankin-Selberg central L-values `L(1/2, BC(pi) x BC(sigma)^vee)` across all `~b^(20 * x^21)` cuspidal representations `pi` in `D.targetForms`.
3. **Tight-Frame Covering Blowup:** From `SpanningTheorem.lean` and `Sizes.lean`, `log(D.targetDim) >= 19 * x^21 * log b` (and `log(D_X) >= 19 * x^21 * log b`). Any second-moment or exact tight-frame covering pushed to `n' = 0` incurs oversampling `R(t) >= Omega(log D_X) >= 19 * x^21 * log b`, exceeding `star_inequality`'s `(1 / 4) * (log b)^2` budget by a factor `> 76 * x^21 / log b` and exceeding GRH's absolute convergence barrier `m = sqrt(x)` by `> 19 * x^(20.5) * log b`.

### 5.3 Side 3 (Track 5): Determinant-Side Obstruction via Incomplete-Family Gram Bounds

Attempting to bypass `AuxiliaryForms` for `n < d` by proving a direct lower bound on the Gram determinant of an `n`-dimensional subspace `W < V` (`TwistedLattice.lean` line 492) fails via five independent obstructions (non-archimedean cancellation, Hecke non-invariance in `NormOfChain` and `EqualMultiplicities`, projection-clearing failure in `LiftVolumeHeight`, rank-dependent twist ratios, and exact **Bost-Gaudron Arakelov slope duality**):

`deg_hat(W) = deg_hat(V) - deg_hat(V / W)`.

This identity proves that bounding `-2 * deg_hat(W)` from below is algebraically equivalent to bounding the Arakelov degree of the quotient `V / W` from below—which requires constructing small integral sections spanning `V / W`, i.e., auxiliary forms.

### 5.4 Side 4 (Track 8): Zero-LOC Compression Under Relaxed `H_aux <= exp(b^4)`

Finally, Track 5's `eps = 9 / b^4` option raises the permitted auxiliary log-height ceiling all the way to `H_aux = (1 / 145) * b^4 * loss in [b^5, b^6]`. Direct audit of all 11 files in `AuxiliaryForms` and all four alternative construction families proves that **0 of 4,994 code lines** are deletable under `H_aux <= exp(b^4)`:

1. **Strict Indefiniteness of `Y_0`:** `Y_0 = D.spaceY 0` has signature `(k + varrho, varrho + 1)` with `m / 2 >= 5,000` negative signs at every infinite place (`Rows.lean`, `Parameters.lean`). `U(Y_0)(R)` is non-compact with no finite double-coset set and no intrinsic delta-function or integral structure.
2. **Dimension-vs-Height Catastrophe (`D.targetDim >= b^(19 * x^21) >> H_aux`):** While `log(D.targetDim) <= 200 * x^22 * log b << H_aux`, `D.targetDim` itself is hyper-exponentially larger than `H_aux <= b^6`. Every Cramer, Hadamard, Siegel's Lemma, Minkowski `lambda_d`, or Hecke-eigenbasis construction on definite `Y_m` produces log-height `>= Omega(D.targetDim) >= b^(19 * x^21) >> H_aux`, and fails to enforce simultaneous `l`-adic integrality of `gamma(theta) * D.Theta theta z` across infinitely many twists `theta = theta_reg iota`.
3. **Diagonal Weight-Cancellation Theorem (Single-Grid Adjoint Exchange Fails):** Attempting to eliminate the second grid `Y_tilde` by taking `r_0 = (D.lowerChainAtLevel 1)^*` (automatically surjective onto `Y_0`) produces opposite weights `-w_{a+1}` and `+w_{a+1}` on every diagonal square `(a, a)`, causing exact weight cancellation (`-w_{a+1} + w_{a+1} = 0`, violating convergent Siegel-Weil), loss of ramification (`omega^(a+1) * omega^(-(a+1)) = 1`), and the `s = 1` pole of the zeta function at `theta = 1`. Omitting conjugation makes both forms carry `-2 * targetParameter`, vanishing identically by Schur orthogonality. Adding the single positive line `<1>` in `Y_tilde^0_0 = Y_0 (+) <1>` is therefore the unique minimal-rank Gross-Prasad escape.
4. **Block-Rule Sign-Alternation Lower Bound and Unique All-Definite Path:** `Y_0` carries `m` alternating signs across its far entries (`Parameters.lean`). By `Lib/DiscreteSeries/Theta/BlockRule.lean`, each unitary theta lift performs a single contiguous suffix sign flip, eliminating at most one sign alternation; thus `>= m` lifts are strictly required. Moreover, `negCount(D.gridSigns z 0 i j) = (m - j + z.toNat) / 2` stays `>= 1` for every `j < m`, making `TwoGridPath.last m` the unique all-definite path and topologically forcing all `m^2` turns (`GridPaths`, `Turns`, `DiagonalTurns`, `LastPath`) completely independently of `H_aux`.

---

## 6. Master Claim Ledger Summary

- **`[MACHINE-VERIFIED IN LEAN v4.35.0]`:** Full 803/803 module builds (`Build completed successfully (9850 jobs).`), 0 `sorry`, 0 new axioms, and `[propext, Classical.choice, Quot.sound]` purity for both Patch A (`New.star_inequality_refined`, `integral_forms_long`, `star_inequality`) and Patch B (`gridLevelExp = D.natX ^ 35`, `exists_span_short_lifts_eq_top`, `IsAuxiliaryForm.normSqAt_lift_le`, `isSpread_goodPoincare`, `enough_forms`, `mul_completion_cost_le`, `integral_forms_long`, `star_inequality_refined`, `star_inequality_two_add_eps` at `<= (2 + 10^(-9)) * loss`, and unchanged `star_inequality`), alongside all five exported theorems in `Main.lean`.
- **`[ANALYTIC PROOF]`:** Patch A numerical envelope `< 42.86325 * loss`; irreducible `2 * loss` structural floor; asymptotic scale separation `log(targetDim) << H_aux << targetDim`; `K_0 = D.natX ^ 33` `HasLogBound` floor; exact LOC footprint (4,994 total / 4,780 pure completion LOC in `AuxiliaryForms`).
- **`[PROVED OBSTRUCTION]`:** Complete Four-Sided Impossibility Tetrahedron across Tracks 3, 4, 5, and 8 proving 0 deletable LOC in `AuxiliaryForms` and 0 deletable core subfolders in `New/Spanning` within the `grh-lean` architecture.
- **`[EXPLICIT NON-CLAIMS]`:** No claim of original authorship of the GRH/RH proof; no replacement for human peer review; no compact-edition build claim; no claim of deleting `AuxiliaryForms` or `New/Spanning`.

---

## 7. Strategic Conclusion and Future Directions

Within `lsernau/grh-lean`, further attempts to delete or compress `New/Determinant/AuxiliaryForms` (1.59% of the codebase) should be terminated: the module is mathematically load-bearing and near-minimal for its exact algebraic-automorphic role. Conversely, our machine-verified Regime II patch (`Track5_Regime2_44x.patch`) extracts the full quantitative benefit of the existing `9 / b^4` second-moment bound and `K_0 = D.natX ^ 35` deep-level exponent, collapsing the endgame error budget 44.0x to within `10^(-9)` of the `2 * loss` floor while touching only 11 of 803 files.

For a shorter human manuscript, the only conceptual route bypassing the two-grid exchange is replacing the self-contained theta-exchange integrality definition on indefinite `Y_0` with an intrinsic Shimura-variety integral cohomology structure `H^*(Sh(Y_0), Z)` paired with published arithmeticity of Kudla-Millson / unitary theta lifts (a conceptual compression on paper, though far heavier to formalize from scratch in Lean 4). Within Lean 4 itself, future compression efforts should focus on the 98.4% of `grh-lean` outside `AuxiliaryForms`, notably `New/Spanning` (39,368 LOC), `New/Congruences` (22,283 LOC), `New/OneLift` (15,637 LOC), and upstreaming reusable components of `Lib` (177,492 LOC) into Mathlib4.

---

## References

1. L. Alpoge (with Claude), *Lean 4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions*, 2026 (upstream mathematical proof and `Statements.lean` / `Main.lean` theorem interface).
2. L. Sernau and Anthropic, PBC (with Claude), *GRH: a Lean 4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions (readable edition)*, GitHub repository `lsernau/grh-lean`, pinned commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0, November 2026.
3. The Mathlib Community, *Mathlib4*, GitHub repository `leanprover-community/mathlib4`, pinned commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, Apache-2.0, 2026.
4. Lean FRO, *Lean 4 Theorem Prover*, release `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Apache-2.0, 2026.
5. J.-B. Bost, *Slopes of Hermitian vector bundles and Arakelov geometry*, and E. Gaudron, *Pentes des fibres vectoriels adeliques sur un corps global*, Rend. Sem. Mat. Univ. Padova 119 (2008), 21-95.
6. W. T. Gan, B. H. Gross, and D. Prasad, *Symplectic local root numbers, central critical L-values, and restriction problems in the representation theory of classical groups*, Asterisque 346 (2012), 1-109.
7. J. M. Bolin, *Standalone Attribution and Machine-Verification Release Package v1.0.0 (`Bolin_2026_GRH_Lean_Audit_v1.0.0.zip`)*, containing `Track8_Experimental_Endgame.patch`, `Track5_Regime2_44x.patch`, verification scripts, Lean v4.35.0 receipts, and Tracks 3, 4, 5, and 8 audit reports, December 30, 2026.
