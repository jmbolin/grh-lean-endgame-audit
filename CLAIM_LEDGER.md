# Master Claim Ledger (Release v1.0.0)

- Release: Bolin 2026 GRH-Lean Audit and Endgame Refinement Package v1.0.0
- Author: Jason Matthew Bolin (ORCID: 0009-0003-6792-0370, JBOSI LLC, Independent Research Division)
- Date: December 30, 2026
- Pinned Upstream Base: `lsernau/grh-lean` readable edition (`grh/`), commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

Every substantive claim in this release is assigned exactly one primary evidentiary tier below.

## Tier 1: [MACHINE-VERIFIED IN LEAN v4.35.0]

Claims in this tier were compiled and type-checked end-to-end by the Lean v4.35.0 kernel across all 803 modules in 54 topological waves (`Build completed successfully (9850 jobs).`), with 0 `sorry`, 0 `admit`, 0 new `axiom` declarations, and verified standard axioms `[propext, Classical.choice, Quot.sound]` via both `scripts/PrintAxioms.lean` and direct declaration checks.

1. **Patch A Full Build and Axiom Purity (`patches/Track8_Experimental_Endgame.patch`)**:
   - Modifies exactly 2 files (`LongForms.lean`, `MainInequality.lean`; +57 / -26 lines), leaving `AuxiliaryForms`, `Spanning`, `OneSidedBound.lean`, `New/Main.lean`, `Main.lean`, `Statements.lean`, and all `Lib` modules untouched.
   - All 803 of 803 modules compiled with exit code 0 in 134.48 minutes (`receipts/LEAN_V435_VERIFICATION_RECEIPT.md`).
   - All five exported theorems (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Patch A Refined Endgame Theorems (`scripts/check_patched.lean`)**:
   - `New.Data.integral_forms_long`: `D.targetDim * (D.mainAmount - (1 + D.x⁻¹) * (D.f * D.a * D.logB ^ 4)) <= c + 2 * delta`.
   - `New.star_inequality_refined`: `D.m * D.totalRemainder <= (1 + 2 * (4 / D.b ^ 2)) * ((2 + D.x⁻¹) * (D.f * D.a * D.logB ^ 4) + 20 * Real.log (1 + 2 * D.b ^ 2) * D.errorUnit)`.
   - `New.star_inequality`: `D.m * D.totalRemainder <= D.f * D.a * D.logB ^ 5` (statement byte-for-byte unchanged).
3. **Patch B Full Build and Axiom Purity (`patches/Track5_Regime2_44x.patch`)**:
   - Modifies exactly 11 files across `AuxiliaryForms`, `SpanningTheorem.lean`, `ShortAndEnough.lean`, `LongForms.lean`, and `MainInequality.lean` (+353 / -218 lines; 792 of 803 modules untouched; SHA-256 `8F7E71BE6DD89784C90596566CD0F46AC9528F7EA839AE8055A371011AB4DAEA`).
   - All 24 modules in the transitive downstream cone rebuilt cleanly with 0 errors and 0 warnings in any modified file, and full wave-builder verification confirmed all 803 of 803 modules with exit code 0 (`receipts/LEAN_V435_REGIME2_44X_RECEIPT.md`).
   - All five exported theorems and all 11 of 11 audited Regime II declarations in `scripts/check_regime2.lean` (each verified directly via both `#check` and `#print axioms`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
4. **Patch B Regime II Deep-Level, Spreading, Auxiliary-Norm, and 44.0x Endgame Collapse Theorems (`scripts/check_regime2.lean`, 11/11 Declarations)**:
   - `New.Data.gridLevelExp`: deep-level exponent lowered from `D.natB` to `K_0 = D.natX ^ 35`.
   - `New.Data.exists_span_short_lifts_eq_top`: spans `D.principalForms (D.spaceY 0)` with integral twisted lifts satisfying `weylNormSq <= Real.exp (3 / 4 * D.x ^ 54 * D.b)`.
   - `New.Data.isSpread_goodPoincare`: `New.IsSpread D.goodPoincare (3 / 2 * (64 * D.x ^ 44)⁻¹)` (retaining the `O(D.b ^ (-4))` moment bound from `MomentBounds.lean` to enter Regime II).
   - `New.Data.enough_forms`: `#t * finrank C D.ramifiedSourceForms <= 111 * D.targetDim * D.logX` and `(1 - 1 / (2 * D.x ^ 44)) * D.targetDim <= finrank C (iSup s in t, (D.normalizedPoincare s).range)`.
   - `New.Data.IsAuxiliaryForm.normSqAt_lift_le`: `((D.Theta 1) y).normSqAt sigma <= Real.exp (D.x ^ 54 * D.b)` (eliminating both `D.x_1 ^ 2` and `D.b ^ 2` from baseline `Real.exp (2 * D.x_1 ^ 2 * D.b ^ 2)`).
   - `New.Data.exists_span_isAuxiliaryForm_eq_top`: spans `D.targetForms` by auxiliary forms satisfying the tightened `Real.exp (D.x ^ 54 * D.b)` norm-square ceiling and exact twist-scalar identity.
   - `New.Data.mul_completion_cost_le`: `n' * (D.x ^ 54 * D.b + D.b) <= D.targetDim * (D.x ^ 10 * D.b)`.
   - `New.Data.integral_forms_long`: `D.targetDim * (D.mainAmount - (1 + D.x⁻¹) * (D.f * D.a * D.logB ^ 4)) <= c + 2 * delta`.
   - `New.star_inequality_refined`: `D.m * D.totalRemainder <= loss + (1 + (D.x ^ 44)⁻¹) * ((1 + D.x⁻¹) * loss + 444 * D.logX * D.errorUnit)` where `loss = D.f * D.a * D.logB ^ 4`.
   - `New.star_inequality_two_add_eps`: `D.m * D.totalRemainder <= (2 + (10 ^ 9)⁻¹) * (D.f * D.a * D.logB ^ 4)` (`<= 2.000000001` loss units, a 44.0x reduction from baseline `~88 * loss` to within `10^(-9)` of the irreducible `2 * loss` floor).
   - `New.star_inequality`: `D.m * D.totalRemainder <= D.f * D.a * D.logB ^ 5` (statement byte-for-byte unchanged).

## Tier 2: [ANALYTIC PROOF]

Claims in this tier are rigorous mathematical derivations verified directly against the pinned Lean v4.35.0 source files, not formalized as separate Lean theorems.

1. **Patch A Numeric Envelope (`< 42.86325 * loss`)**:
   - From `New.star_inequality_refined` of Patch A, writing `L = f * a * (log b)^4`, `U = f * a * (log b)^3`, and using `log(1 + 2 * b^2) <= 2 * log b + log 3`, we obtain `M / L <= (1 + 8 / b^2) * (42 + 1 / x + 20 * log 3 / log b)`. Under the weak threshold assumptions `b >= 40`, `x >= 4`, `log b >= 100`, `log 3 < 2` (vastly exceeded by `Data.Sizes`), this yields `<= 171453 / 4000 = 42.86325 < 43`, compared to baseline `~88 * L + 27.7259 * U` (`reports/TRACK8_INDEPENDENT_SOURCE_AUDIT_REPORT.md`).
2. **Irreducible `2 * loss` Endgame Floor**:
   - Inside the existing Theorem A / Theorem C architecture, `1 * loss` arises from the archimedean short-form size budget in Theorem A (`ShortAndEnough.lean`) and `1 * loss` arises from the `LiftVolumeHeight` denominator budget in Theorem C (`LongForms.lean`). Patch B's `New.star_inequality_two_add_eps` reaches `2 + 10^(-9)` loss units, closing the gap to within `10^(-9)` of this structural `2 * loss` floor.
3. **Asymptotic Scale Separation (`log(targetDim)` vs `H_aux` vs `targetDim`)**:
   - From `Sizes.lean`, `SpanningTheorem.lean`, and `Estimates.lean`: `log(D.targetDim) in [19 * x^21 * log b, 200 * x^22 * log b]`, so `D.targetDim >= b^(19 * x^21)`, whereas even the maximally relaxed Track 5 auxiliary log-height ceiling `H_aux = (1 / 145) * b^4 * f * a * (log b)^4` lies in `[b^5, b^6]`. Thus `log(D.targetDim) << H_aux`, while `D.targetDim` itself exceeds `H_aux` by a hyper-exponential factor `>= b^(19 * x^21 - 6)`.
4. **Regime II Deep-Level Sharpness Note**:
   - Under `Magnitudes.lean`'s current `HasLogBound` instances, `DeepLevelVanishing.lean` requires `32.5 * logX + 0.4 * log logB + 2 * P.constantBound + 22 < K_0_exp * logX`, making `K_0 = D.natX ^ 33` the tightest integer power supported by the current `HasLogBound` automation (`K_0 = D.natX ^ 35` in Patch B retains a `2.5 * logX` safety margin).
5. **Exact Source Footprint Accounting**:
   - The readable edition `grh/` contains 803 Lean modules (~299,902 code lines). `New/Determinant/AuxiliaryForms` comprises 11 files, 7,775 physical lines, and 4,994 code lines, of which 4,780 code lines (1.59% of the codebase) are pure auxiliary-form completion code once shared `RegularParameters.lean` (98 code lines) and `exists_isSteep` in `DeepLevelPoincarePeriod.lean` (~116 code lines) are excluded.

## Tier 3: [PROVED OBSTRUCTION]

Claims in this tier form the **Four-Sided Impossibility Tetrahedron** on compressing or removing `New/Determinant/AuxiliaryForms` inside the `lsernau/grh-lean` architecture.

1. **Side 1 — Height Floor and Multi-Lift Overshoot (`reports/TRACK3_AUXILIARY_FORMS_COMPRESSION_AUDIT.md`)**:
   - Applying `TwistedLattice.covolume_add_index_nonneg` at `n = 0` proves unconditionally that any spanning set in `D.targetLattice` must satisfy `b_short + b_denom >= D.mainAmount - D.b - loss >= (1 / 2) * x^4 * f * a`. Under `LongForms.lean`'s interface, constant spreading `n' / targetDim = 1 / 2` is impossible without an auxiliary height near `D.mainAmount`, whereas the two-grid exchange overshoots `D.mainAmount` by `>= Omega(m * K_0) >= Omega(x^35)` due to `2 * m` lifts and deep-level Poincare packing.
   - Separately, direct inspection of `New/Spanning` refutes any claim that relaxing `eps` from `1 / (8 * b^2)` to `1 / x^44` or `1 / 64` deletes `Frames`, `RemainingTerms`, or `MainTerm` (0 of the 5 core subfolders are eliminated), and inspection of `ShortColumns.lean` proves `IsExceptional` cannot be bypassed by subsetting `Phi_a` without degrading the remainder exponent from `x^(-1/2 + eps)` to `x^(-1/4 + eps)`.
2. **Side 2 — Spanning-Side Obstruction at `n' = 0` (`reports/TRACK4_OPERATION_UNITY_SPANNING_AUDIT.md`)**:
   - Eliminating `AuxiliaryForms` by pushing `FewTranslates.lean` to `n' = 0` is blocked by three walls: (a) **Second-Moment Blindness**, because an exact tight frame on a subspace of codimension `delta` has normalized second moment `1 / (1 - delta)`, rendering `Moments.lean` (error `9 / b^4`) blind to any obstruction space `Q_full` of codimension up to `9 / (b^4 + 9)`; (b) **Global Gan-Gross-Prasad Non-Vanishing**, because `Q_full = 0` requires zero-exception simultaneous non-vanishing of global Bessel periods and Rankin-Selberg central L-values across all `~b^(20 * x^21)` cuspidal representations in `D.targetForms`; and (c) **Tight-Frame Covering Blowup**, because any second-moment or tight-frame covering to `n' = 0` incurs oversampling `R(t) >= Omega(log D_X) >= 19 * x^21 * log b`, exceeding `star_inequality`'s `(1 / 4) * (log b)^2` budget and GRH's `m = sqrt(x)` barrier.
3. **Side 3 — Determinant-Side Obstruction via Incomplete-Family Gram Bounds (`reports/TRACK5_OPTION_A_GRH_LEAN_OPTIMIZATION_AUDIT.md`)**:
   - Bypassing `AuxiliaryForms` for `n < targetDim` by proving an incomplete-family Gram determinant lower bound on an `n`-dimensional subspace `W < V` is blocked by five independent obstructions (non-archimedean cancellation, Hecke non-invariance in `NormOfChain` and `EqualMultiplicities`, projection-clearing failure in `LiftVolumeHeight`, rank-dependent twist ratios, and exact **Bost-Gaudron Arakelov slope duality** `deg_hat(W) = deg_hat(V) - deg_hat(V / W)`), proving that bounding `-2 * deg_hat(W)` from below is algebraically equivalent to bounding `deg_hat(V / W)` from below via small integral completion sections.
4. **Side 4 — Zero-LOC Compression Under Relaxed `H_aux <= exp(b^4)` (`reports/TRACK8_AUXILIARY_FORMS_B4_COMPRESSION_AUDIT.md`)**:
   - Even raising the auxiliary log squared-norm budget to `H_aux = (1 / 145) * b^4 * f * a * (log b)^4` yields **0 deletable code lines** out of 4,994 code lines in `AuxiliaryForms`. Every module is forced by four height-independent structural obstructions: (a) `Y_0` is strictly indefinite of signature `(k + varrho, varrho + 1)` with `m / 2 >= 5,000` negative signs and no intrinsic finite double-coset or integral structure; (b) `D.targetLattice` requires simultaneous `l`-adic integrality across infinitely many primes `l` and twists `theta`, while `D.targetDim >= b^(19 * x^21) >> H_aux` kills every Cramer, Hadamard, Siegel's Lemma, Minkowski `lambda_d`, and Hecke-eigenbasis construction on definite `Y_m`; (c) single-grid adjoint exchange via `(D.lowerChainAtLevel 1)^*` suffers exact diagonal weight cancellation (`-w_{a+1} + w_{a+1} = 0`), loss of ramification, and the `s = 1` zeta pole on every diagonal square `(a, a)`; and (d) the Block Rule forces `>= m` lifts to flip `m` alternating signs, making `TwoGridPath.last m` the unique all-definite path and topologically forcing all `m^2` turns.

## Tier 4: [EXPLICIT NON-CLAIMS]

1. **No Original Authorship Claim for GRH or RH**: This release does NOT claim original authorship of the underlying proof of the Generalized Riemann Hypothesis or the Riemann Hypothesis. Full authorship of the underlying proof and formalization belongs to Levent Alpoge (with Claude) and Luke Sernau with Anthropic colleagues (with Claude) in `lsernau/grh-lean`.
2. **No Substitution for Human Peer Review**: Machine compilation in Lean v4.35.0 verifies internal logical deduction from Mathlib's definitions (`Statements.lean`, `Main.lean`) under `[propext, Classical.choice, Quot.sound]`. It does not substitute for independent human mathematical refereeing of all definitions, hypotheses, and architecture.
3. **No Deletion of `AuxiliaryForms` or `New/Spanning`**: This release explicitly establishes and documents why neither `AuxiliaryForms` nor `New/Spanning` can be deleted within the existing architecture.
4. **No Compact-Edition Build Claim**: Both patches target the readable edition (`grh/`, 803 modules) of `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`. The compact edition (794 modules) was not patched or built.
5. **No Unaudited External Claims**: Ancillary Track 7R numerical-replay notes appearing inside `reports/TRACK8_INDEPENDENT_SOURCE_AUDIT_REPORT.md` Section 5 are retained verbatim solely as historical context of the cross-audit file and are NOT part of the machine-verified Lean v4.35.0 claims of this release.
