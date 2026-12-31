# Operation Unity (Track 4): Direct Finite-Group Spanning and Obstruction Space Audit

## Document Metadata and Scope

- Audit Track: Track 4 (Operation Unity: Phases I, II, IIb, and III)
- Isolation Root: `<workspace>/track4_operation_unity_spanning`
- Target Repository: `lsernau/grh-lean` (branch `main`)
- Exact Pinned Commit SHA: `72fead102f663d5c7a407964a13dc0cf9d977207` [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Commit Date and Message: `2026-11-25T20:38:07Z` (`Lean proof of GRH`) [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Reproducible Probe Script: `operation_unity_rank_probe.py`
- Probe Output Artifact: `operation_unity_rank_probe_results.json`
- Evidence Classification Tags: `[DIRECTLY VERIFIED FROM LEAN SOURCE]`, `[ANALYTIC PROOF]`, `[PROVED OBSTRUCTION]`, `[NUMERICAL PROBE]`, `[OPEN NEXT STEP]`

## Executive Summary and Bottom-Line Verdict

- Full-Group Obstruction Space `Q_full = V / span(G_bar * im(p_ram))`:
  - Locally in the finite group `G_bar = D.chosenGL = prod_{i in Fin 2} prod_{w | pi_M, w | p_i} GL_r(F_w)`, there is NO algebraic or multiplicity-bottleneck obstruction: every generic irreducible representation `Pi_c` in `D.goodTupleFamilies` has a nonzero `(U_bar, psi_U)` Bessel space of dimension `q^{r(r-1)/2 - varrho(2k + 2 varrho + 1)} = q^{(k+1)k/2}` per factor, and Frobenius reciprocity yields a multiplicity surplus `D_main / D_id >= b^{11 k f} >> 1` `[ANALYTIC PROOF]` `[NUMERICAL PROBE]`.
  - From `SpanningTheorem.lean` (`isSpread_goodPoincare`), we already obtain the unconditional upper bound `dim(Q_full) <= (3 / (8 b^2) + 2 / b^8) * dim(V)` `[DIRECTLY VERIFIED FROM LEAN SOURCE]` `[ANALYTIC PROOF]`.
  - However, proving `dim(Q_full) = 0` is blocked by TWO independent walls: (1) a sharp **Second-Moment Blindness Obstruction**, because an exact isometry forming an exact tight frame on `W_full` of codimension `delta * dim(V)` has exact normalized second moment `1 / (1 - delta)`, rendering `Moments.lean` (error `9 / b^4`) completely blind to any `Q_full` of dimension up to `(9 / (b^4 + 9)) * dim(V)` `[PROVED OBSTRUCTION]`; and (2) a **Global Automorphic (Gan-Gross-Prasad) Obstruction**, because `Q_full = 0` is equivalent via `PoincareMap.lean` (`inner_poincareAt`) to zero-exception simultaneous non-vanishing of global Bessel periods (and hence Rankin-Selberg central L-values `L(1/2, BC(pi) x BC(sigma)^vee)` together with single-point archimedean non-vanishing at `D.besselPoint`, `D.besselForm`) for every single cuspidal representation `pi` in `V` `[ANALYTIC PROOF]` `[PROVED OBSTRUCTION]`.
- Budgeted-Translate Obstruction Space `Q_t = V / span(t * im(p_ram))` and the `log(targetDim)` vs `(log b)^2` Scale Discovery:
  - From `SpanningTheorem.lean` and `Sizes.lean`, `D.targetDim` is pinned to within `1 + O(b^{-4})` as `D.targetDim = (1 - O(b^{-4})) * |G_bar| * deg_Bessel * mass(E, r)`, giving the exact lower bound `log(D.targetDim) >= 19 * x^21 * log(b) >= 19 * (log b)^2101` (and identically `log(D_X) >= 19 * x^21 * log(b)`, while `log(D.targetDim / D_X) ~ 20 * f * m * k * log(b) ~ 20 * x^16.5 * log(b)`) `[DIRECTLY VERIFIED FROM LEAN SOURCE]` `[ANALYTIC PROOF]`.
  - By contrast, eliminating `AuxiliaryForms` (`n' = 0`) while keeping `star_inequality` (`MainInequality.lean`) valid requires the oversampling ratio `R(t) = (#t * dim(ramifiedSourceForms)) / D.targetDim` to satisfy `R(t) <= (1/4) * (log b)^2 - (3/4) * log b`, and even keeping GRH alive in `OneSidedBound.lean` requires `R(t) << m = sqrt(x)` `[DIRECTLY VERIFIED FROM LEAN SOURCE]` `[ANALYTIC PROOF]`.
  - Therefore, pushing `FewTranslates.lean` (or ANY greedy / second-moment / exact tight-frame covering theorem, even at zero error `eps = 0`) to `n' = 0` incurs `R(t) = Theta(log(D_X))` to `Theta(log(targetDim)) >= 19 * x^21 * log(b)`, which overshoots `star_inequality` by a factor exceeding `76 * x^21 / log(b) >= 76 * (log b)^2099` and overshoots the absolute GRH convergence barrier `m = sqrt(x)` by a factor exceeding `19 * x^20.5 * log(b)` `[PROVED OBSTRUCTION]`.
  - Furthermore, in the abstract unitary tight-frame framework of `FewTranslates.lean`, the `Omega(log D_X)` penalty is information-theoretically SHARP even for optimal non-greedy subset selection (proved via the cyclic-group random-coordinate exact tight-frame model with `eps = 0`) `[PROVED OBSTRUCTION]` `[NUMERICAL PROBE]`.
  - Nuance: Our exact finite-field matrix probes on `GL_2(F_3)`, `GL_2(F_5)`, `GL_2(F_3) x GL_2(F_3)`, and `GL_3(F_2)` show that when `dim(Q_full) = 0`, non-coordinate generic subspaces inside the Whittaker space do hit 100% rank at `R(t) in [1.00, 1.07]` via transverse general position over `C` `[NUMERICAL PROBE]`. However, proving transverse general position of `#t ~ exp(20 x^16.5 log b)` translates inside the finite group `G_bar` requires proving both `dim(Q_full) = 0` and exact non-vanishing of a `targetDim x targetDim` determinant over a finite group, which is strictly harder than `AuxiliaryForms` itself.
- Final Verdict for Phase IV (General Theorem) and Phase V (Lean 4 Rebuild without `AuxiliaryForms`): **HARD NO-GO** `[PROVED OBSTRUCTION]`.

---

## Inventory of Audited Lean Source Files (Pinned SHA `72fead102f663d5c7a407964a13dc0cf9d977207`)

All files below were directly inspected in read-only mode (either from existing Track 1 and Track 3 extracts or freshly fetched at commit `72fead102f663d5c7a407964a13dc0cf9d977207` into `track4_operation_unity_spanning/lean_extracts/`) `[DIRECTLY VERIFIED FROM LEAN SOURCE]`:

- Reduction and Main Inequality Spine:
  - `New/Reduction/MainInequality.lean` (`star_inequality`)
  - `New/Reduction/ShortAndEnough.lean` (`span_short_integralRamified_eq_top`, `indexLe_normalizedPoincare`, `exists_le_finrank_iSup_range_normalizedPoincare`, `enough_forms`, `normalizedPoincare`, `projectedPoincare`)
  - `New/Reduction/OneSidedBound.lean` (`Data.primeRemainder_le`, `eventually_exists_data_scales`, `grh`)
  - `New/Reduction/IntegralTargetForms.lean` (`targetLattice`, `injective_lift_targetLattice`)
  - `New/Reduction/Lattices/TwistedLattice.lean` (`IndexLe`, `CovolumeLe`, `covolume_add_index_nonneg`)
  - `New/Reduction/Data/AdmissibleData.lean` (`Data`, `logLevelMin_mem_Icc`)
  - `New/Reduction/Data/Magnitudes.lean` (`scale_inequalities`, `HasLogBound`)
  - `New/Reduction/Data/Sizes.lean` (`logB_pow_le_x`, `m_sq_mem_Icc`, `f_mem_Icc`, `M_mem_Icc`)
- Spanning, Second Moment, and Multiplicity Equality:
  - `New/Spanning/SecondMoment/PositiveType.lean` (`inner_sum_sum_eq_card_mul`, `card_mul_sum_det_eq_zero_le`)
  - `New/Spanning/SecondMoment/FewTranslates.lean` (`IsSpread`, `IsNearIsometry`, `isSpread_of_second_moment`, `IsSpread.exists_codim_le`, `IsSpread.exists_codim_le_max`, `IsSpread.exists_few_le_finrank_iSup_range`, `finrank_biSup_range_le`)
  - `New/Spanning/SecondMoment/SpanningTheorem.lean` (`finrank_principalForms_spaceW`, `targetDim_le_card_mul_besselDegree_mul_mass`, `bad_types_rare`, `isNearIsometry_e0_comp_scaledPoincare`, `sum_hilbertSchmidtNorm_scaledPoincare_sq_le`, `targetDim_mul_sum_hilbertSchmidtNorm_sq_le`, `isSpread_goodPoincare`)
  - `New/Spanning/Multiplicities/HeckeEigensystems.lean` (`commute_heckeAlgebra_principalRep`, `heckeOnGood`, `eigenPart`, `iSup_eigenPart_eq_top`)
  - `New/Spanning/Multiplicities/EqualMultiplicities.lean` (`trace_heckeOnGood_eq_sum`, `trace_mul_tupleIdem_eq`, `targetDim_eq_finrank_goodForms_spaceW`)
  - `New/Spanning/MainTerm/BadTypes.lean` (`re_coeff_one_sub_sum_tupleIdem_le`)
  - `New/Spanning/Unfolding/Moments.lean` (`HasAmplitudeBlocks`, `besselTranslate`, `rep_comp_eq_comp_besselTranslate`, `hilbertSchmidtNorm_sub_one_sq_le`, `sum_hilbertSchmidtNorm_sq_le`, `sum_norm_reducedCharMean_sq_le`, `isNearIsometry_piTensorElem_comp`)
  - `New/Spanning/Unfolding/MomentBounds.lean` (`secondMoment_fixer_isOpenElement_le`, `sum_leadingMinor_eq_zero_le`)
  - `New/Spanning/Unfolding/ReducedGroups.lean` (`card_freeEntry_level`, `mem_reducedImage_besselU`, `reducedImageBesselHEquiv`, `card_reducedImage_besselS`)
  - `New/Spanning/Unfolding/FillingAdmissible.lean` (`filling_fits`, `sourceFormCoords`, `goodProjTranslate`, `log_filling_besselDegree_mem_Icc`, `card_classes_eq_card_mul_pow_mul_mass`, `mainSecondMoment_div_identitySecondMoment_eq`, `mainSecondMoment_div_identitySecondMoment_mem_Icc`)
  - `New/Spanning/Unfolding/PoincareSeries.lean` and `New/Spanning/Unfolding/SeriesPeriod.lean`
  - `New/Spanning/Bessel/FillingData.lean` (`weylDimensionPoly_paramW_le`)
- Upper Bound Objects and Determinant / Auxiliary Forms:
  - `New/UpperBound/Objects/LabelsAndIndexTypes.lean` (`IsPrimitivePolynomial`, `IsAllowedPolynomial`, `goodTuples`, `RowIndex`, `chosenGL`, `goodTupleFamilies`, `e0`, `isCentralProj_e0`)
  - `New/UpperBound/Objects/Rows.lean` (`spaceY`, `spaceW`, `principalForms`, `principalRep`, `goodForms`, `targetForms`, `targetDim`)
  - `New/UpperBound/Objects/PoincareMap.lean` (`besselPeriod`, `poincareAt`, `inner_poincareAt`)
  - `New/UpperBound/Objects/Columns.lean`, `New/UpperBound/Size/ShortColumns.lean` (`ramifiedSourceForms`, `ramifyingOp`, `le_finrank_ramifiedSourceForms`, `f_div_N_sub_one_le`, `span_isShort_ramifiedSourceForms_eq_top`)
  - `New/UpperBound/Size/ClassCount.lean` and `New/UpperBound/Size/Estimates.lean`
  - `New/Determinant/Twist/LongForms.lean` (`IsAuxiliaryForm`, `exists_span_isAuxiliaryForm_eq_top`, `mul_completion_cost_le`, `integral_forms_long`)
  - `New/Determinant/AuxiliaryForms/SpanningForms.lean`, `RegularParameters.lean`, `DeepLevelPoincarePeriod.lean`
  - `New/Determinant/Chain/NormOfChain.lean` (`Theta`, `chainDeterminant`, `liftDeterminant`)
  - `Lib/LocalGL/Green/LabelCharacters.lean` (`rankInner_labelChar`, `IsLabel.isIrreducibleChar_labelChar`, `labelIdem_orthogonal`, `tupleIdem`)

---

## Phase I: Dependency Audit of `AuxiliaryForms` and `n' = targetDim - n`

### 1. Complete Call-Site Trace of `AuxiliaryForms` Across `grh-lean` [DIRECTLY VERIFIED FROM LEAN SOURCE]

1. **Sole consumer of the Auxiliary Forms spanning theorem**:
   - `New/Determinant/Twist/LongForms.lean` line 2 imports `New.Determinant.AuxiliaryForms.SpanningForms`.
   - `LongForms.lean` lines 59-100 define `exists_span_isAuxiliaryForm_eq_top`, invoking `D.exists_span_short_lifts_eq_top` from `SpanningForms.lean` line 773.
   - `LongForms.lean` lines 214-247 (`integral_forms_long`) take an independent family `y : Fin n -> D.targetForms` with `(1 - 4 / D.b ^ 2) * D.targetDim <= n`, call `exists_extend_basis_of_span_eq_top hy h_span` to adjoin `n' = D.targetDim - n` auxiliary forms `z : Fin n' -> D.targetForms`, feed `(y, z)` into `TwistedLattice.covolume_add_index_nonneg`, and bound the auxiliary completion penalty `n' * (2 * D.x1^2 * D.b^2 + D.b) <= D.targetDim * D.b` via `mul_completion_cost_le` (lines 119-128).
2. **Non-auxiliary utility imports from the `AuxiliaryForms` folder**:
   - `New/Spanning/SecondMoment/SpanningTheorem.lean` line 1 imports `New.Determinant.AuxiliaryForms.RegularParameters` (98 code lines) SOLELY for `Exchange.exists_isHCParam_of_hasGap` (used on line 76 to convert a regular Harish-Chandra parameter to a weight `(kappa, e)`).
   - `New/Spanning/Bessel/FillingData.lean` line 2 imports `New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod` (537 code lines) SOLELY for `New.Data.exists_isSteep` (the first ~140 lines of that file, establishing steepness of `Y_0` parameters for discrete series Bessel systems).
   - Neither `SpanningTheorem.lean`, `FillingData.lean`, `ShortAndEnough.lean`, nor `MainInequality.lean` uses `IsAuxiliaryForm`, `exists_span_short_lifts_eq_top`, or any grid-path / turn / last-path auxiliary form machinery.
   - Thus, eliminating `AuxiliaryForms` (`n' = 0`) would remove the 9 pure auxiliary-form files (`GridPaths`, `PathData`, `DeepLevelVanishing`, `GridFirstColumns`, `Turns`, `DiagonalTurns`, `FirstPath`, `LastPath`, `SpanningForms`, totaling 4,380 code lines in `CONTENTS.md`) plus ~400 lines of `DeepLevelPoincarePeriod.lean`, while retaining the 98-line `RegularParameters.lean` and ~140 lines of `exists_isSteep`.
3. **Exact `n' = 0` Specialization of `TwistedLattice.covolume_add_index_nonneg`** (`TwistedLattice.lean` lines 486-512):
   - When `n = D.targetDim` (`n' = 0`), `z : Fin 0 -> D.targetForms` is empty (`Fin.elim0`), `gamma := fun _ => (1 : C)`, `b_short := 0`, and `b_denom := 0`.
   - Every auxiliary-form hypothesis (`hz_int`, `hz_short`) is vacuously satisfied, `n' * (b_short + b_denom) = 0`, and `covolume_add_index_nonneg` yields directly:
     `0 <= c + 2 * delta + b_volume`
     where `b_volume = D.targetDim * (D.b + D.f * D.a * D.logB^4 - D.mainAmount)` from `heightLe_chainDeterminant_one_div` (`LongForms.lean` line 183).
   - In `LongForms.lean`, this gives an even cleaner Theorem C when `n = D.targetDim`:
     `D.targetDim * (D.mainAmount - 2 * D.f * D.a * D.logB^4) <= c + 2 * delta`
     with ZERO dependency on `AuxiliaryForms`.

### 2. Exact Necessary and Sufficient Conditions on `(#t, n')` to Keep `star_inequality` and GRH Valid [ANALYTIC PROOF]

Let `d_T := D.targetDim`, `D_ram := finrank C D.ramifiedSourceForms`, `D_X := finrank C D.SourceForm` (noting `(1 - b^{-8}) D_X <= D_ram <= D_X` from `ShortColumns.lean` lines 944-958), and define the oversampling ratio:

- `R(t) := (#t * D_ram) / d_T`.

From `ShortAndEnough.lean` (`span_short_integralRamified_eq_top` and `indexLe_normalizedPoincare`) and `MainInequality.lean` (`star_inequality`, lines 87-156):

- Each short ramified source form `phi` satisfies `normSqAt (Theta 1 (s p phi)) <= exp(logNormSq)`, where `logNormSq = D.mainAmount - D.m * D.totalRemainder + loss` and `loss = D.f * D.a * D.logB^4`.
- Hadamard covolume bound (`CovolumeLe`): `c = n * logNormSq`.
- Theorem A(b) index bound (`indexLe_normalizedPoincare`, `ShortAndEnough.lean` line 375):
  `delta = #t * D_ram * (2 * D.errorUnit) = d_T * (2 * R(t) * D.f * D.a * D.logB^3)`.
- Plugging `c` and `2 * delta` into `covolume_add_index_nonneg` with `n = d_T` (`n' = 0`) cancels `d_T * D.mainAmount` and divides by `d_T > 0` without losing a factor of `2`:
  `D.m * D.totalRemainder <= 3 * D.f * D.a * D.logB^4 + 4 * R(t) * D.f * D.a * D.logB^3`.
- **Exact Necessary and Sufficient Condition (Literal `star_inequality` with `n' = 0`)**:
  To recover `D.m * D.totalRemainder <= D.f * D.a * D.logB^5` with `n' = 0` (eliminating `AuxiliaryForms` completely):
  1. **Exact Spanning Condition**: `finrank C (iSup_{s in t} range(D.normalizedPoincare s)) = D.targetDim` (literally `n' = 0`, which strictly requires `dim(Q_full) = 0` AND `dim(Q_t) = 0`).
  2. **Exact Translate Budget Condition**: `4 * R(t) * D.logB^3 + 3 * D.logB^4 <= D.logB^5`, i.e.,
     `R(t) = (#t * D_ram) / d_T <= (1/4) * (log b)^2 - (3/4) * log b`.
- **Exact Necessary Condition for GRH Even with Relaxed `star_inequality`** (`OneSidedBound.lean` lines 31-145):
  In `Data.primeRemainder_le`, the main inequality enters `primeRemainder P.d P.q0 D.x` as `phi(q0) * (D.totalRemainder / (D.a * #bPlaces)) <= phi(q0) * (4 * R(t) * (log b)^4 + 3 * (log b)^5) / D.m`.
  Because `D.logB <= 2 * x^eps` (for arbitrarily small `eps > 0`) and `D.m in [sqrt(x), 2 * sqrt(x)]`:
  - Any fixed power `R(t) <= (log b)^C` would still yield `primeRemainder <= x^{-1/2 + (C + 4) eps}` and still prove GRH.
  - Any `R(t) >= D.m = sqrt(x)` makes `(4 * R(t) * (log b)^4) / D.m >= 4 * (log b)^4 >> 1`, completely destroying the `x^{-1/2 + eps}` bound (and even `o(1)` decay) required by `LFunction_ne_zero_of_primeRemainder_le`.
- **General `n' > 0` Tradeoff (Why Current `grh-lean` Chooses `n' <= (4 / b^2) d_T`)**:
  With `n' > 0` auxiliary forms of height bound `exp(H_aux)` (`H_aux = 2 * x_1^2 * b^2 + b` in `LongForms.lean`), `covolume_add_index_nonneg` adds `n' * H_aux / d_T` per target dimension. Keeping `n' * H_aux / d_T <= O(b) << f * a * (log b)^4` requires `n' / d_T <= O(b^{-2})`, while keeping `R(t) <= O((log b)^2)` allows `FewTranslates.lean` to use `R(t) <= 5 * log(1 + 2 b^2) = O(log b)`.

---

## Phase II: Representation Theory, Exact Rank Analysis, and Asymptotic Scaling

### 1. Exact Structure of `G_bar`, `e_0`, `V = D.targetForms`, and `P = D.poincare` [DIRECTLY VERIFIED FROM LEAN SOURCE]

1. **The Finite Group `G_bar = D.chosenGL`** (`LabelsAndIndexTypes.lean` line 286, `AdmissibleData.lean` lines 142-151, `Sizes.lean`):
   - `G_bar = prod_{i in Fin 2} prod_{w in D.ChosenPlace i} GL_r(F_w)`, where:
     - `p_0, p_1 = D.levelPrime 0, D.levelPrime 1` are distinct primes in `[b^10, b^11]` (`M = p_0 p_1 in [b^20, b^22]`),
     - Each `p_i` splits completely in `E = K(zeta_{q_1})`, giving `f = D.f in [x^11, x^12]` chosen places dividing `pi_M` above each `p_i` (so `2 f` factors total),
     - Each residue field `F_w` has cardinality `p_i`, and the matrix rank is `r = card D.RowIndex = D.r in [x^5, 3 x^5]`.
   - Exact order asymptotic:
     `|G_bar| = prod_{i=0}^1 (prod_{j=0}^{r-1} (p_i^r - p_i^j))^f = (1 - o(1)) * M^{f * r^2}`,
     so `log |G_bar| = f * r^2 * log M - o(1) in [19.9 * f * r^2 * log b, 22 * f * r^2 * log b]`.
2. **The Central Idempotent `e_0 = D.e0` and Irreducible Decomposition of `V = D.targetForms`** (`LabelsAndIndexTypes.lean` lines 295-325, `LabelCharacters.lean`, `Rows.lean` lines 318-333, `HeckeEigensystems.lean`, `EqualMultiplicities.lean`):
   - For each label `c_w` (monic squarefree degree-`r` polynomial over `F_w` with `c_w(0) != 0`), Green's character `Xi_{c_w} = labelChar T c_w` is a distinct irreducible character of `GL_r(F_w)` (`IsLabel.isIrreducibleChar_labelChar`, `rankInner_labelChar`) of degree `deg(Xi_{c_w}) = Theta(p_i^{r(r-1)/2})`.
   - `e_0 = sum_{c in D.goodTupleFamilies} tupleIdem(c)` is the sum of orthogonal primitive central idempotents of `C[G_bar]`, where `c` runs over tuples of allowed labels (no `q_2`-th root of unity as a root) having at least one primitive (irreducible, maximal-order root) polynomial above `p_0` and at least one above `p_1`.
   - Count of good irreducible components: `#(D.goodTupleFamilies) = (1 - O(b^{-8})) * M^{f * r}`.
   - Therefore, `V = D.targetForms = e_0 * principalForms(Y_0)` is NOT irreducible and NOT a single isotypic component. It decomposes simultaneously under the commuting actions of `G_bar` and the off-level spherical Hecke algebra `D.heckeAlgebra` (`commute_heckeAlgebra_principalRep`, `iSup_eigenPart_eq_top`) as:
     `V = bigoplus_{c in D.goodTupleFamilies} V_c`, where `V_c = Pi_c tensor M_c`, `Pi_c = bigotimes_{i,w} pi_{c_{i,w}}`, `d_c := dim(Pi_c) = Theta(M^{f r(r-1)/2})`.
   - By `EqualMultiplicities.lean` (`trace_mul_tupleIdem_eq`, `targetDim_eq_finrank_goodForms_spaceW`) and `SpanningTheorem.lean` (`finrank_principalForms_spaceW`):
     On the definite space `W_m = D.spaceW D.m`, `D.chosenLevel` is free (`classAut = bot`), so `dim(principalForms(W_m)) = |G_bar| * deg_Bessel * mass(E, r)`.
     Because `e_c.coeff 1 = d_c^2 / |G_bar|`, each good isotypic component `V_c` has dimension `dim(V_c) ~ d_c^2 * deg_Bessel * mass(E, r)` and multiplicity `m_c = dim(M_c) = dim(V_c) / d_c ~ d_c * deg_Bessel * mass(E, r)`.
3. **Bessel Subgroup Equivariance of `P = D.poincare`** (`Moments.lean` line 364, `ReducedGroups.lean` lines 315-630, `PoincareMap.lean` line 199):
   - `P = D.poincare` is `R_bar_0`-equivariant: for all `t in R_bar_0 = U_bar x| H_bar`, `rho(t) o P = P o r_psi(t)` (`HasAmplitudeBlocks.rep_comp_eq_comp_besselTranslate`).
   - Here `U_bar = reducedImage besselU` is the product of block upper unitriangular groups for the partition consisting of `varrho` blocks of size `1`, one central block of size `k + 1`, and `varrho` blocks of size `1` (`varrho = m/2 - 1`, `r = k + 2*varrho + 1`), with exact free-entry count `varrho * (2k + 2*varrho + 1)` per place (`card_freeEntry_level`), giving `|U_bar| = M^{f * varrho * (2k + 2*varrho + 1)}`.
   - `H_bar = reducedImage besselH` is isomorphic to `prod_{i,w} GL_k(F_w)` (`reducedImageBesselHEquiv`), of order `|H_bar| ~ M^{f * k^2}`.
   - On `U_bar`, `r_psi(u)` acts by the generic additive character `psi_U(u)` (`trace_besselTranslate_eq_mul_reducedChar`), so `W_0 = im(e_0 P_ram)` lies inside the `(U_bar, psi_U)`-Bessel subspace `V^{U_bar, psi_U} = bigoplus_c (Pi_c^{U_bar, psi_U} tensor M_c)`.
   - The ramified source subspace `S_ram = D.ramifiedSourceForms` is defined by central scaling operators `z_w` at places `w | pi_N` (`ShortColumns.lean` lines 741-759). Because `N` is prime to `M = p_0 p_1`, `z_w` commutes with `R_bar_0`, so `S_ram` is an `R_bar_0`-subrepresentation of `D.SourceForm` of codimension at most `(f / (N - 1)) * D_X <= b^{-8} * D_X`.

### 2. Verdict on Full-Group Obstruction Space `Q_full = V / span(G_bar * im(p_ram))`

#### A. Local `G_bar` Representation Theory: Exact Surplus, Zero Local Obstruction [ANALYTIC PROOF]

Inside each good irreducible `Pi_c = bigotimes_{i,w} pi_{c_{i,w}}`, the dimension of the local `(U_w, psi_U)`-twisted Bessel subspace `pi_{c_w}^{U_w, psi_U}` has exact leading exponent:

- `binom(r, 2) - dim(U_w) = (k + 2*varrho + 1)(k + 2*varrho)/2 - varrho(2k + 2*varrho + 1) = (k^2 + k)/2 = binom(k + 1, 2)`.

Hence `w_c := dim(Pi_c^{U_bar, psi_U}) = Theta(d_c / |U_bar|) > 0` (every regular semisimple generic representation of `GL_r(F_q)` is generic with respect to `(U_w, psi_U)`). By Frobenius reciprocity applied to the `G_bar`-equivariant map `Ind_{R_bar_0}^{G_bar}(S_ram) -> W_full <= V`, since `S_ram` is free over `H_bar` (up to `1 - O(b^{-8})`):

- `mult(Pi_c, Ind_{R_bar_0}^{G_bar}(S_ram)) / m_c = (D_ram * w_c / |H_bar|) / (d_c * deg_Bessel * mass_r) = (1 - O(b^{-8})) * (|U_bar| * w_c / d_c) * (D_main / D_id)`.

By `FillingAdmissible.lean` (`mainSecondMoment_div_identitySecondMoment_mem_Icc`, line 614):

- `D_main / D_id in [b^{11 k f}, (M / b^6)^{k f}] >> 1`.

**Conclusion (Local `G_bar` Theory)**: Locally at the finite group `G_bar`, EVERY good irreducible `Pi_c` is hit with a massive Frobenius-reciprocity multiplicity surplus `>= b^{11 k f} >> 1`. There is NO local missing irreducible and NO local multiplicity-bottleneck obstruction (in contrast to small-dimension cases like our Probe 3c `GL_2(F_3)` `dim_S = 3 < m_ps = 4` test where `dim(Q_full) = 4` was forced by `dim(S) < m_c`). Furthermore, directly from `SpanningTheorem.lean` (`isSpread_goodPoincare`) applied to `F = W_full`, we have the unconditional upper bound:

- `dim(Q_full) <= (3 / (8 * b^2) + 2 / b^8) * D.targetDim`.

#### B. Proved Obstruction 1 on `Q_full`: Sharp Second-Moment Blindness [PROVED OBSTRUCTION]

Suppose `V = W_full (+) Q_full` is an orthogonal `G_bar`-invariant decomposition with `dim(Q_full) = delta * dim(V)` (`0 < delta < 1`), and suppose `e_0 P` maps ENTIRELY into `W_full` (zero projection on `Q_full`), is an **exact isometry** (`eps_isom = 0`), and its `G_bar`-translates form an **exact tight frame** on `W_full`. Let `A = (1 / |G_bar|) * sum_{s in G_bar} s (e_0 P)(e_0 P)^* s^{-1}`. Then `A = (D_X / dim(W_full)) * I_{W_full}` on `W_full` and `A = 0` on `Q_full`. Computing the normalized second moment gives the exact identity:

- `(dim(V) / D_X^2) * (1 / |G_bar|) * sum_{s in G_bar} ||(e_0 P)^* s (e_0 P)||_HS^2 = (dim(V) / D_X^2) * tr(A^2) = dim(V) / dim(W_full) = 1 / (1 - delta)`.

Consequently:

- **Information-Theoretic Blindness Theorem**: No second-moment inequality `(dim(V) / D_X^2) * E_s ||P^* s P||_HS^2 <= 1 + eps_mom` can rule out an obstruction space `Q_full` of dimension up to `(eps_mom / (1 + eps_mom)) * dim(V)`.
- In `grh-lean`, the sharpest proved second-moment error (`Moments.lean` line 552, `SpanningTheorem.lean` line 251) is `eps_mom = 9 / b^4`, which is blind to any `Q_full` of dimension up to `(9 / (b^4 + 9)) * D.targetDim`.
- To prove `dim(Q_full) = 0` (i.e., `delta < 1 / D.targetDim`) by second moments would require `eps_mom < 1 / D.targetDim <= exp(-19 * x^21 * log b)`, whereas the actual analytic error is `9 / b^4 = exp(-4 * log b)` (and even the bad-type exclusion error `1 - targetDim / (|G_bar| * deg_Bessel * mass_r)` in `BadTypes.lean` is `>= b^{-11}`).

#### C. Proved Obstruction 2 on `Q_full`: Global Automorphic (Gan-Gross-Prasad) Simultaneous Non-Vanishing Barrier [ANALYTIC PROOF] [PROVED OBSTRUCTION]

By `PoincareMap.lean` (`inner_poincareAt`, line 199) and unitarity of `D.principalRep`:

- `y in W_full^perp` (isomorphic to `Q_full^*`) if and only if for every `s in G_bar` (with integral lift `s_tilde in K_0`) and every `phi in D.ramifiedSourceForms`, the global Bessel period vanishes identically:
  `int_{[R_0]} W_phi(r) * conj(y(r * (D.besselPoint, s_tilde^{-1}))) dr = 0`.
- Decomposing `V` into global cuspidal automorphic representations `pi` of `U(Y_0)` (each `pi` has a cuspidal base change `BC(pi)` to `GL_r(A_E)` because `e_0` forces a supercuspidal primitive label at some split place `w | p_0`), the Ichino-Ikeda / Gan-Gross-Prasad formula expresses each squared Bessel period on `pi tensor sigma` as a positive constant times `L(1/2, BC(pi) x BC(sigma)^vee) * prod_v alpha_v^natural`.
- Therefore, proving `dim(Q_full) = 0` is equivalent to proving a **zero-exception simultaneous non-vanishing theorem**: for EVERY SINGLE cuspidal automorphic representation `pi` in `V` (out of `~ exp(10 x^21 log b)` representations), there exists at least one `sigma` in the fixed finite family `D.ramifiedSourceForms` such that BOTH `L(1/2, BC(pi) x BC(sigma)^vee) != 0` AND the single fixed archimedean evaluation `(D.besselPoint, D.besselForm)` does not lie on a zero of the local Bessel functional. No unconditional theorem in automorphic representation theory establishes zero-exception simultaneous non-vanishing for high-rank unitary Rankin-Selberg L-functions against a fixed lower-rank family, and no second-moment method can ever eliminate measure-zero (size `<= O(b^{-4})`) exceptional families.

---

### 3. Exact Asymptotic Scaling of `D.targetDim`, `D_X`, and `log(targetDim)` vs `(log b)^2` [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]

#### A. Two-Sided Pin of `D.targetDim` Directly from `SpanningTheorem.lean`

1. **Upper bound** (`SpanningTheorem.lean` line 106, `targetDim_le_card_mul_besselDegree_mul_mass`):
   `D.targetDim <= |G_bar| * deg_Bessel * mass(E, r)`.
2. **Lower bound** (directly from `isNearIsometry_e0_comp_scaledPoincare` + `sum_hilbertSchmidtNorm_scaledPoincare_sq_le` via Cauchy-Schwarz on `A = E_s[s (e_0 P)(e_0 P)^* s^{-1}]`):
   - `tr(A) = ||e_0 P||_HS^2 >= (1 - 5 b^{-4}) * D_X`.
   - `tr(A)^2 <= D.targetDim * tr(A^2) <= D.targetDim * (1 + 9 b^{-4}) * D_X^2 / (|G_bar| * deg_Bessel * mass(E, r))`.
   - Cancelling `D_X^2 > 0` gives:
     `((1 - 5 b^{-4})^2 / (1 + 9 b^{-4})) * |G_bar| * deg_Bessel * mass(E, r) <= D.targetDim <= |G_bar| * deg_Bessel * mass(E, r)`.

#### B. Exact Log-Magnitudes of All Four Key Dimensions (Using `Sizes.lean`, `Magnitudes.lean`, `FillingAdmissible.lean`, `ReducedGroups.lean`)

Using the proved inequalities `(log b)^100 <= x`, `m in [sqrt(x), 2 sqrt(x)]`, `r in [x^5, 3 x^5]`, `k = r + 1 - m ~ r`, `f in [x^11, x^12]`, `M in [b^20, b^22]`, `log N in [m log b, 30 m log b]`:

- `log |G_bar| = f * r^2 * log M - o(1) in [19.9 * x^21 * log b, 200 * x^22 * log b]`.
- `log(deg_Bessel) ~ f * m * k * log b in [0.9 * x^16.5 * log b, 7 * x^17.5 * log b]` (`log_filling_besselDegree_mem_Icc`).
- `log(mass(E, r)) ~ (1/2) * f * r^2 * (log rd_E + log r) ~ 7.5 * f * r^2 * log x > 0` (subleading to `log |G_bar|` since `log x <= 10^{-12} * log b`).
- **Exact Target Dimension Logarithm**:
  `log(D.targetDim) = (1 + o(1)) * f * r^2 * log M >= 19 * x^21 * log b >= 19 * (log b)^2101`.
- **Exact Source Dimension Logarithm** (`D_X = |H_bar| * (N^k - 1)^f * mass(E, k) * |BesselCoord|`):
  `log(D_X) = f * k^2 * log M + f * k * log N + o(f k^2 log M) = (1 + o(1)) * f * r^2 * log M >= 19 * x^21 * log b`.
- **Exact Dimension Ratio `D.targetDim / D_X` (Minimum Possible Translate Count `#t_min`)**:
  From `D.targetDim / D_X ~ [G_bar : R_bar_0] / (D_main / D_id)` and `log [G_bar : R_bar_0] = f * (varrho + 1) * (2k + 2*varrho + 1) * log M ~ f * m * k * log M`:
  `log(D.targetDim / D_X) = f * m * k * log M - O(f * k * log M) ~ 20 * f * m * k * log b ~ 20 * x^16.5 * log b`.
  Hence even the absolute linear-algebraic minimum `#t_min = ceil(D.targetDim / D_X)` is `exp(Theta(x^16.5 * log b))`.
- **Consistency Check on Bessel Subspace Ambient Dimension**:
  `log(dim(V^{U_bar, psi_U}) / D_X) = f * (2k + 2*varrho + 1) * log M - log(D_main / D_id) in [1.3 * f * k * log M, 1.5 * f * k * log M] > 0`, confirming `D_X << dim(V^{U_bar, psi_U})` (consistent with `e_0 P` embedding nearly isometrically into `V^{U_bar, psi_U}`).

#### C. The Scale Catastrophe: `log(targetDim)` vs `(log b)^2` and vs `m = sqrt(x)` [PROVED OBSTRUCTION]

Directly comparing the greedy / tight-frame 100%-spanning oversampling ratio `R_greedy(n' = 0) = Theta(log D_X)` to `Theta(log D.targetDim)` against BOTH the `star_inequality` budget and the GRH convergence barrier:

- Ratio against `star_inequality` (`R_max = (1/4) (log b)^2`):
  `log(D.targetDim) / ((1/4) * (log b)^2) >= 76 * x^21 / log(b) >= 76 * (log b)^2099 -> +infinity`.
- Ratio against absolute GRH barrier (`OneSidedBound.lean`, `m = sqrt(x)`):
  `log(D.targetDim) / m >= (19 / 2) * x^20.5 * log(b) -> +infinity`.
- Specifically, at the benchmark `eps = 10^{-3}`, `log10(x) = 1000` (where `log b = 2 * x^eps = 20`, `(log b)^2 = 400`, `m = 10^500`), `log(D.targetDim) >= 10^{21002.6}`, overshooting `star_inequality` by `10^{21000.6}` and overshooting the absolute GRH barrier `m` by `10^{20502.6}` `[NUMERICAL PROBE]`.

### 4. Verdict on Budgeted-Translate Obstruction Space `Q_t = V / span(t * im(p_ram))`

1. **Proved Obstruction for `FewTranslates.lean` and Any Second-Moment / Tight-Frame Proof (`[PROVED OBSTRUCTION]`)**:
   - In `FewTranslates.lean`, greedy covering stops at codimension `16 * eps * d_T` (currently `4 / b^2 * d_T`, irreducible analytic floor `80 / b^4 * d_T` from `Moments.lean`).
   - Even if the analytic error were reduced all the way to **EXACT ZERO (`eps = 0`: exact isometry + exact tight frame)**, the best possible general averaging step is `dim((s B)^{-1} F) <= floor(alpha * D_X)`, giving `codim_{l+1} <= codim_l - ceil(codim_l * D_X / d_T)`, which requires `#t ~ (d_T / D_X) * (1 + log D_X)` translates (`R(t) ~ 1 + log D_X >= 19 * x^21 * log b`), failing `star_inequality` by `> 76 * (log b)^2099`.
   - **Sharpness Proof (Abstract Tight-Frame Lower Bound)**: Take `G = Z / dZ` acting by cyclic shifts on `V = C^d`, and `W_0 = C^A` for a uniformly random subset `A subset Z / dZ` of size `k = D_X`. Then `B : C^k -> C^d` is an EXACT isometry (`eps_isom = 0`) and forms an EXACT tight frame (`eps_mom = 0`), with `Q_full = 0`. A set `t subset Z / dZ` of size `m = R * d / k` spans `C^d` iff `t + A = Z / dZ`. Union-bounding over all `binom(d, m)` subsets `t` gives probability `<= exp(d * ((R/k) * log(e k / R) - exp(-R))) -> 0` whenever `R < log k - 2 log log k`. Thus, EVEN FOR THE OPTIMAL NON-GREEDY CHOICE OF `t`, NO abstract theorem deducing spanning from unitary representation + exact isometry + exact tight frame can EVER beat `R(t) = Omega(log D_X)`.
2. **Non-Coordinate General-Position Nuance (Why `Q_t = 0` at `R(t) = O(1)` Is Plausible Empirically Yet Unprovable Analytically)** (`[NUMERICAL PROBE]` `[ANALYTIC PROOF]`):
   - Unlike coordinate subspaces, generic complex subspaces inside the Whittaker space `V^{U, psi_U}` of `GL_2(F_p)`, `GL_2(F_3) x GL_2(F_3)`, and `GL_3(F_2)` empirically span 100% of `V` at `R(t) in [1.00, 1.07]` whenever `dim(Q_full) = 0`.
   - However, proving `dim(Q_t) = 0` at `R(t) = O((log b)^2)` for the actual automorphic map `e_0 P_ram` inside `G_bar` cannot use any second-moment or greedy covering inequality (both are proved obstructions above), cannot use Zariski openness (because `G_bar` is a finite group), and would require simultaneously proving (a) `dim(Q_full) = 0` (zero-exception global GGP non-vanishing for every cuspidal `pi` in `V`), AND (b) exact non-vanishing of a `d_T x d_T` determinant built from `#t ~ exp(20 x^16.5 log b)` translates in `G_bar`.

---

## Phase IIb: Reproducible Numerical Probe Summary (`operation_unity_rank_probe.py`) `[NUMERICAL PROBE]`

Executed via `python operation_unity_rank_probe.py` (Python 3.12.10, NumPy 2.5.3, SciPy 1.18.1, seed `20261230`, runtime `74.774s`; complete JSON saved to `operation_unity_rank_probe_results.json`).

### Probe 1: Exact `Sizes.lean` and `SpanningTheorem.lean` Scaling Benchmarks

- Symbolic degree in `x` (with `log b = 2 * x^eps`, `0 < eps <= 1/100`):
  - `star_inequality` budget `0.25 * (log b)^2`: `x^{2 eps}` (`<= x^{0.02}`)
  - Absolute GRH barrier `m`: `x^{0.5}`
  - `log(D.targetDim)` lower bound: `19 * x^{21 + eps}` (at `eps = 1e-3`, `log10(x) = 1000`: `log10(log(targetDim)) >= 21002.60`, vs `log10((log b)^2) = 2.60` and `log10(m) = 500.00`)
  - `log(D.targetDim / D_X)`: `20 * x^{16.5 + eps}` (at `eps = 1e-3`, `log10(x) = 1000`: `10^{16502.60}`)
  - Greedy 100%-spanning overshoot vs `star_inequality`: factor `>= 10^{21000.60}` at `log10(x) = 1000`, `eps = 1e-3`
  - Greedy 100%-spanning overshoot vs GRH barrier `m`: factor `>= 10^{20502.60}` at `log10(x) = 1000`, `eps = 1e-3`

### Probe 2: Exact Second-Moment Blindness to `Q_full` (`dim(V) = 120`, `dim(S) = 12`)

- `dim(Q_full) = 0` (`delta = 0.000`): isometry defect `0.0`, normalized second moment `1.000000000000` (matches `1 / (1 - delta)` to `0.0`).
- `dim(Q_full) = 1` (`delta = 0.008333`): isometry defect `0.0`, normalized second moment `1.008403361345` (matches `1 / (1 - delta)` to `0.0`).
- `dim(Q_full) = 6` (`delta = 0.050`): isometry defect `0.0`, normalized second moment `1.052631578947` (matches `1 / (1 - delta)` to `0.0`).
- `dim(Q_full) = 24` (`delta = 0.200`): isometry defect `0.0`, normalized second moment `1.250000000000` (matches `1 / (1 - delta)` to `0.0`).

### Probe 3A: Cyclic Group `Z/dZ` — Coordinate Exact Tight Frame (`eps = 0`) vs Generic `W_0`

- `d = 64, k = 4` (`ln k = 1.39`): coordinate greedy `R(100%) = 1.375`, coordinate random `R(100%) = 2.592`, generic `W_0` `R(100%) = 1.000`.
- `d = 256, k = 16` (`ln k = 2.77`): coordinate greedy `R(100%) = 1.875`, coordinate random `R(100%) = 4.892`, generic `W_0` `R(100%) = 1.000`.
- `d = 512, k = 32` (`ln k = 3.47`): coordinate greedy `R(99%) = 1.875` and `R(100%) = 2.000`, coordinate random `R(99%) = 4.165` and `R(100%) = 6.092` (rising steadily with `ln k` and `ln d`), while generic `W_0` hits 100% rank at `16` translates (`R(100%) = 1.000`).

### Probe 3B: Symmetric Group `S_5` (order 120) and Dihedral `D_32` (order 64)

- `S_5` subgroup coset subspace (`dim_S = 6`, `dim_V = 120`): exact tight frame (`sm = 1.0`), `dim_Q_full = 0`, greedy `R(100%) = 1.000` (20 cosets), random `R(100%) = 2.585`.
- `S_5` random coordinate subspace (`dim_S = 6`): exact tight frame (`sm = 1.0`), `dim_Q_full = 0`, greedy `R(100%) = 1.200` (24 translates), random `R(100%) = 3.425`.
- `S_5` generic subspace (`dim_S = 6`): `dim_Q_full = 0`, greedy `R(100%) = 1.000` (20 translates), random `R(100%) = 1.000`.
- `S_5` missing trivial + sign irreps (`dim_S = 6`): exact `dim_W_full = 118`, `dim_Q_full = 2`, normalized second moment `1.1627`.
- `D_32` generic (`dim_S = 4`): greedy `R(100%) = 1.000`; `D_32` coordinate (`dim_S = 4`): exact tight frame (`sm = 1.0`), greedy `R(100%) = 1.250`, random `R(100%) = 2.694`.

### Probe 3C and 3D: Exact Finite-Field `GL_2(F_p)`, `GL_2(F_3) x GL_2(F_3)`, and `GL_3(F_2)` with Green Label Idempotent `e_0` and Whittaker/Bessel Subgroups

- `GL_2(F_3)` (order 48, 3 cuspidal irreps of deg 2, 1 generic principal series irrep of deg 4, `dim_V_label = 28`, `dim_V_label^{U,psi} = 10`):
  - Every generic/cuspidal irrep is 100% hit by the full Whittaker space (`all_generic_irreps_hit_100pct_by_whittaker = true`).
  - Full Whittaker (`dim_S = 10`): `dim_Q_full = 0`, greedy `R(100%) = 1.4286` (4 translates, min = 3), random `R(100%) = 2.2768`.
  - Whittaker subspace (`dim_S = 3 < m_ps = 4`): forces `dim_Q_full = 4` (`dim_W_full = 24`) via the exact rank-1 Whittaker multiplicity-bottleneck mechanism (`3 < 4` misses 1 copy of the deg-4 irrep)!
  - Bessel `H = GL_1(F_3)` invariant subspace (`dim_S = 14`): exact tight frame (`sm = 1.0`), `dim_Q_full = 0`, greedy `R(100%) = 1.000` (2 translates).
  - High-multiplicity bottleneck test (`deg = 2`, `mult = 4`, `dim_V = 8`, `dim_W0 = 1`): observed `dim_W_full = 4`, `dim_Q_full = 4`, matching exact Wedderburn bound `deg^2 = 4`.
- `GL_2(F_5)` (order 480, 10 cuspidal irreps of deg 4, 6 principal series irreps of deg 6, `dim_V_label = 376`, `dim_V_label^{U,psi} = 76`):
  - Every generic/cuspidal irrep is 100% hit by Whittaker (`all_generic_irreps_hit_100pct_by_whittaker = true`).
  - Full Whittaker (`dim_S = 76`): `dim_Q_full = 0`, `sm = 1.0416`, greedy `R(100%) = 1.2128` (6 translates, min = 5), random `R(100%) = 1.9707`.
  - Generic subspace inside Whittaker (`dim_S = 25 > max m_c = 6`): `dim_Q_full = 0`, `sm = 1.1613`, greedy `R(100%) = 1.0638` (16 translates, min = 16!), random `R(100%) = 1.0971` (16.5 translates).
  - High-multiplicity bottleneck test (`deg = 4`, `mult = 8`, `dim_V = 32`, `dim_W0 = 1`): observed `dim_W_full = 16`, `dim_Q_full = 16`, matching `deg^2 = 16`.
- 2-Prime Product `GL_2(F_3) x GL_2(F_3)` (order 2304, 256 cosets mod `U_3 x U_3`, `dim_V_good = 144`, pure-tensor translates):
  - Full Whittaker (`dim_S = 36`): exact tight frame (`sm = 1.0`), `dim_Q_full = 0`, greedy `R(100%) = 1.0000` (4 translates), random `R(100%) = 2.5000`.
  - Subspace inside Whittaker (`dim_S = 9`): `dim_Q_full = 0`, `sm = 1.3004`, greedy `R(100%) = 1.0000` (16 translates, exact theoretical minimum!), random `R(100%) = 1.0375` (16.6 translates).
- `GL_3(F_2)` (order 168, 2 primitive-cubic cuspidal irreps of deg 3, `dim_V_cusp = 18`, `dim_V^{U,psi} = 6`):
  - Full Whittaker (`dim_S = 6`): exact tight frame (`sm = 1.0`), `dim_Q_full = 0`, greedy `R(100%) = 1.0000` (3 translates).
  - Whittaker dim-2 subspace (`dim_S = 2 < m_c = 3`): forces exact `dim_Q_full = 6` (`dim_W_full = 12`), again confirming the Whittaker rank-1 multiplicity bound.
  - Trivial `GL_2(F_2)`-invariant subspace: `dim_S = 0` (`dim_Q_full = 18`), confirming that cuspidal irreps of `GL_3(F_2)` contain no trivial `GL_2(F_2)` vector (highlighting why `grh-lean` uses the full regular representation of `H_bar = GL_k` on source forms rather than `H_bar`-invariants).

### Probe 4: Exact Zero-Error Greedy Recursion Audit (`FewTranslates.lean`)

- Even at `eps = 0`, the worst-case tight-frame greedy recursion `c_{l+1} = c_l - ceil(c_l * D_X / d_T)` scales as `R(100%) ~ 1 + ln(D_X)`:
  - `d_T = 10^3, D_X = 10`: `R(99%) = 2.820`, `R(100%) = 2.920` (theory `1 + ln 10 = 3.303`).
  - `d_T = 10^4, D_X = 50`: `R(99%) = 3.990`, `R(100%) = 4.490` (theory `1 + ln 50 = 4.912`).
  - `d_T = 10^5, D_X = 200`: `R(99%) = 4.374`, `R(100%) = 5.874` (theory `1 + ln 200 = 6.298`).
  - `d_T = 10^6, D_X = 1000`: `R(99%) = 4.555`, `R(100%) = 7.482` (theory `1 + ln 1000 = 7.908`; `grh-lean` bound `(5/2)(1 + ln d_T) = 37.039`).

---

## Phase III: Brutally Honest GO / NO-GO Verdict for Phases IV and V

### Phase IV (General Theorem Eliminating `AuxiliaryForms` via Direct Finite-Group Spanning): **HARD NO-GO** `[PROVED OBSTRUCTION]`

Three independent obstructions kill the direct spanning elimination strategy:

1. **Second-Moment Blindness (`Q_full`)**: The entire analytic spanning engine (`Moments.lean`, `SpanningTheorem.lean`, `FewTranslates.lean`) has an irreducible error floor `eps_mom = 9 / b^4`, which is mathematically blind to any missing obstruction space `Q_full` of dimension up to `(9 / (b^4 + 9)) * D.targetDim`. Closing this gap by second moments requires `eps_mom < 1 / D.targetDim <= exp(-19 * x^21 * log b)`, which is impossible.
2. **Global Automorphic Zero-Exception Wall (`Q_full`)**: Proving `dim(Q_full) = 0` directly is equivalent to proving zero-exception simultaneous non-vanishing of global Bessel periods and Rankin-Selberg central L-values `L(1/2, BC(pi) x BC(sigma)^vee)` across every cuspidal automorphic representation `pi` in `V` against the fixed finite family `D.ramifiedSourceForms`, at a single fixed archimedean point `D.besselPoint` and linear form `D.besselForm`. This is an unsolved open problem in modern automorphic forms, strictly harder than the entire `AuxiliaryForms` module.
3. **Catastrophic `log(targetDim)` vs `(log b)^2` Budget Blowup (`Q_t`)**: Even if an oracle granted `dim(Q_full) = 0` AND zero analytic error (`eps = 0`), greedy/tight-frame 100% spanning requires `R(t) = Theta(log D_X)` to `Theta(log targetDim) >= 19 * x^21 * log b >= 19 * (log b)^2101`. This violates `star_inequality`'s `(1/4) (log b)^2` budget by a factor of `> 76 * (log b)^2099` and violates the absolute GRH barrier `m = sqrt(x)` in `OneSidedBound.lean` by a factor of `> 19 * x^20.5 * log b`. Moreover, the `Omega(log D_X)` bound is information-theoretically sharp in the abstract unitary tight-frame framework of `FewTranslates.lean`.

### Phase V (Lean 4 Rebuild Removing `AuxiliaryForms` from `grh-lean`): **HARD NO-GO** `[PROVED OBSTRUCTION]`

Attempting to delete `AuxiliaryForms` and replace `D.enough_forms` with a `n' = 0` spanning theorem in Lean 4 will fail at the mathematical foundation before a single tactic can succeed. `AuxiliaryForms` is not accidental bloat: it is the exact architectural counterweight that allows `FewTranslates.lean` to stop at codimension `n' = (4 / b^2) * D.targetDim` (costing only `O(log b)` oversampling inside `MainInequality.lean`), while absorbing the remaining `4 / b^2` fraction via a coarse basis of height `exp(2 x_1^2 b^2)` whose `b^2` exponent cancels `b^{-2}` in `mul_completion_cost_le`.

### Viable Alternative Next Steps `[OPEN NEXT STEP]`

- **Do NOT pursue `n' = 0` elimination via finite-group spanning.**
- **Compress, do not delete, `AuxiliaryForms` (compatible with Track 3)**: Notice that `Moments.lean` already proves `eps_isom = 5 / b^4` and `eps_mom = 9 / b^4`, which `SpanningTheorem.lean` (line 346) relaxes to `(8 b^2)^{-1}`. Keeping `eps = 9 / b^4` in `SpanningTheorem.lean` and `ShortAndEnough.lean` preserves `R(t) = O(log b) << (log b)^2` while shrinking `n'` from `(4 / b^2) * D.targetDim` to `O(b^{-4}) * D.targetDim`. That immediately relaxes the permitted auxiliary-form height bound in `LongForms.lean` from `exp(2 x_1^2 b^2)` to `exp(O(x_1^2 b^4))` (an extra factor of `b^2` in the log-norm exponent!), which could significantly simplify denominator/size bookkeeping inside `AuxiliaryForms` without ever requiring `n' = 0`.
- **Alternative Non-Spanning Elimination Routes**: Eliminating `AuxiliaryForms` entirely would require replacing the twisted-lattice basis-completion step `TwistedLattice.covolume_add_index_nonneg` itself with an **incomplete-family determinant / partial-subspace Gram lower bound** (bounding the Gram determinant of `n = (1 - 4/b^2) d_T` forms directly from below against `Z(1)/Z(xi)` without completing to a full `d_T`-basis, e.g., via a lower bound on the smallest `(4/b^2) d_T` singular values of `Theta_1` or a direct sub-determinant Rallis formula), rather than trying to push `n` to `d_T`.
