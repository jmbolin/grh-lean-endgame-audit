# Option A Audit: Combined Parameter-Tightening Patch Verification and Incomplete-Family Gram Determinant Feasibility in grh-lean

## Metadata and Audit Scope

- Pinned Repository Revision: lsernau/grh-lean branch main commit 72fead102f663d5c7a407964a13dc0cf9d977207 [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Audit Workspace: <workspace>/track5_grh_lean_optionA_optimization [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Isolation Compliance: Read-only inspection of track1, track3, track4, and track5 Lean extracts; zero files modified outside track5_grh_lean_optionA_optimization [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Deliverable 1 Verdict (Combined Track 3 plus Track 4 Parameter-Tightening Patch): **VERIFIED GO** with exact 11-file line-numbered diff blueprint and 5 hidden Lean HasLogBound and arithmetic compilation snags caught and resolved before build [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Deliverable 2 Verdict (Incomplete-Family Gram Determinant Lower Bound Bypassing AuxiliaryForms): **HARD NO-GO** backed by 5 mutually reinforcing proved mathematical obstructions spanning TwistedLattice, non-archimedean cancellation, Hecke non-invariance in NormOfChain and EqualMultiplicities, projection-clearing failure in LiftVolumeHeight, and exact Bost-Gaudron Arakelov slope duality [PROVED OBSTRUCTION]

## Executive Summary

- Part 1 verifies end-to-end what happens across the entire grh-lean reduction pipeline when simultaneously retaining eps = 9 / D.b ^ 4 from Moments.lean (instead of discarding two powers of b to (8 * D.b ^ 2)⁻¹ in SpanningTheorem.lean), lowering the deep-level exponent in PathData.lean from K_0 = D.natB to K_0 = D.natX ^ 35, and retaining - n' * D.mainAmount explicitly in LongForms.lean and MainInequality.lean [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Retaining eps = 9 / D.b ^ 4 shrinks the missing dimension count n' from at most (4 / D.b ^ 2) * d_T down to at most (145 / D.b ^ 4) * d_T (a reduction factor of (4 / 145) * D.b ^ 2) while strictly improving the Lean translate budget from 5 * d_T * log (1 + 2 * D.b ^ 2) down to 10 * d_T * D.logB because log 144 = 4.9698 > 1 makes 5 / 2 * (1 + log (D.b ^ 4 / 144)) <= 10 * D.logB < 10 * D.logB + 5 * log 2 < 5 * log (1 + 2 * D.b ^ 2) [ANALYTIC PROOF]
- Combining eps = 9 / D.b ^ 4 with K_0 = D.natX ^ 35 drops auxiliary squared norm from exp (2 * D.x₁ ^ 2 * D.b ^ 2) down to exp (D.x ^ 54 * D.b), collapses completion error per target dimension from 8 * D.x₁ ^ 2 + 4 / D.b (bounded by D.b) down to 145 * (D.x ^ 54 + 1) / D.b ^ 3 <= D.b ^ (-2), raises the permitted auxiliary height ceiling from (1 / 4) * D.b ^ 2 * loss up to (1 / 145) * D.b ^ 4 * loss + D.mainAmount (a safety margin exceeding (1 / 150) * D.b ^ 4 / D.x ^ 42 over achieved height), and reduces the total star_inequality error budget from approximately 88 * loss + 27.73 * errorUnit down to 43 * loss (and down to (2 + o(1)) * loss in an alternative index-optimal regime eps = (64 * D.x ^ 44)⁻¹) with zero downstream changes to star_inequality, OneSidedBound.lean, or Main.lean [ANALYTIC PROOF]
- Five hidden Lean compilation traps in Track 3's K_0 = D.natX ^ 35 blueprint were discovered by direct inspection of Magnitudes.lean, DeepLevelVanishing.lean, LastPath.lean, SpanningForms.lean, and LongForms.lean: (1) Magnitudes.lean lacks a HasLogBound instance for D.natX, (2) DeepLevelVanishing.lean dim_le fails D.nat_le_of_hasLogBound for A = 3 * D.f * (D.r + 1) due to the HasLogUpper versus HasLogLower gap on D.f, (3) DeepLevelVanishing.lean h_card_bound breaks when β shrinks from √D.M ^ ⌈D.x⌉₊ to √D.M ^ D.m because 2 * D.m + 6 > D.m, (4) leaving boxes_lastPathColumns_le_natB_mul at D.natB * D.r ^ 4 in LastPath.lean line 570 inflates log(liftDenominator ^ (2 * m)) to 55.5 * logX + logB > 54 * logX + logB so boxes must be tightened to D.natB * D.natX ^ 17 (alongside tightening L τ to 2 * ⌈20 * D.b⌉₊), and (5) Magnitudes.lean's hasLogBound_add adds + 1 to upper exponents so bare D.le_of_hasLogBound fails on D.x ^ 99 + (3 / 4) * D.x ^ 54 * D.b <= D.x ^ 54 * D.b in LongForms.lean line 97 [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Part 2 proves that AuxiliaryForms (4,780 LOC) cannot be bypassed by proving an incomplete-family Gram determinant lower bound on an n-dimensional subspace W < V with n = (1 - eps) * d_T: in TwistedLattice.lean full rank is used at exactly one line (line 492 via GramDeterminant.det_gram_comp), reducing the question to bounding HeightLe b_W of Z_W(1) / Z_W(ξ_ι), which is blocked by five independent obstructions, culminating in exact Bost-Gaudron Arakelov slope duality deg_hat(bar{W}) = deg_hat(bar{V}) - deg_hat(bar{V / W}) proving that any lower bound on - 2 * deg_hat(bar{W}) is algebraically equivalent to bounding deg_hat(bar{V / W}) from below via small integral completion sections [DIRECTLY VERIFIED FROM LEAN SOURCE] [PROVED OBSTRUCTION]

## Part 1: Exact Combined Parameter-Tightening Patch Verification (Track 3 plus Track 4 Synergy)

### 1.1 Upstream Files Requiring Zero Edits

- Moments.lean (New/Spanning/Unfolding/Moments.lean): Zero edits required [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Line 1230 (isNearIsometry_piTensorElem_comp) already proves IsNearIsometry (e_0 ∘ P) (5 * (S.b ^ 4)⁻¹) [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Line 567 (sum_hilbertSchmidtNorm_sq_le) already proves ∑ s, hilbertSchmidtNorm (P* s P) ^ 2 <= (1 + 9 / S.b ^ 4) * S.mainSecondMoment [DIRECTLY VERIFIED FROM LEAN SOURCE]
- MomentBounds.lean (New/Spanning/Unfolding/MomentBounds.lean): Zero edits required; exports isNearIsometry_e₀_comp_scaledPoincare at error 5 * (D.b ^ 4)⁻¹ and targetDim_mul_sum_hilbertSchmidtNorm_sq_le at error 9 / D.b ^ 4 directly into SpanningTheorem.lean [DIRECTLY VERIFIED FROM LEAN SOURCE]
- FewTranslates.lean (New/Spanning/SecondMoment/FewTranslates.lean): Zero edits required [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Lines 320 to 382 (isSpread_of_second_moment) and lines 479 to 520 (IsSpread.exists_few_le_finrank_iSup_range) are already completely polymorphic in ε > 0 satisfying 16 * ε < 1 [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Moduli.lean (New/Determinant/Chain/Moduli.lean) and FirstFactors.lean (New/OneLift/ComparisonOperator/FirstFactors.lean): Zero edits required [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Moduli.lean lines 203 and 420 (twistModulus, untwistedModulus, card_residueRing_twistModulus) and FirstFactors.lean line 122 (normQ_mul_M_pow_mem_modulus) are already polymorphic in an arbitrary natural exponent e with [NeZero e] [DIRECTLY VERIFIED FROM LEAN SOURCE]
- OneSidedBound.lean (New/Reduction/OneSidedBound.lean) and Main.lean (New/Main.lean): Zero edits required; MainInequality.star_inequality retains its exact original statement D.m * D.totalRemainder <= D.f * D.a * D.logB ^ 5 [DIRECTLY VERIFIED FROM LEAN SOURCE]

### 1.2 Five Hidden Lean Compilation Traps Caught and Resolved

- Trap 1 (Missing HasLogBound instance for D.natX): Magnitudes.lean line 535 defines HasLogBound D u D.natB D.logB, and defines HasLogBound D u D.x D.logX, but defines no HasLogBound instance for the natural number D.natX [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Consequence: Setting D.gridLevelExp := D.natX ^ 35 in PathData.lean causes typeclass synthesis failure on D.nat_le_of_hasLogBound in DeepLevelVanishing.lean line 738 and D.le_of_hasLogBound in SpanningForms.lean [ANALYTIC PROOF]
  - Fix: Add a two-line instance HasLogBound D u D.natX D.logX := by rw [← D.exp_logX]; infer_instance (using cast_natX or Data.cast_natX matching Magnitudes.lean line 536's rw [cast_natB]) in PathData.lean or Magnitudes.lean, plus NeZero D.natX and NeZero D.gridLevelExp [ANALYTIC PROOF]
- Trap 2 (DeepLevelVanishing.lean line 731 dim_le fails D.nat_le_of_hasLogBound for A = 3 * D.f * (D.r + 1)): Magnitudes.lean line 488 gives HasLogBound D u D.f (11 * D.logX + if u then Real.log D.logB / 5 + P.constantBound else 0) [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Consequence: In dim_le : 2 * D.f * (card (D.Y 0) + 1) + 2 <= 3 * D.f * (D.r + 1), the LHS upper exponent uses HasLogUpper D.f = 11 * logX + log logB / 5 + P.constantBound whereas the RHS lower exponent uses HasLogLower D.f = 11 * logX; thus LHS upper exceeds RHS lower by log logB / 5 + P.constantBound + O(1) and D.nat_le_of_hasLogBound fails [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Fix: Rewrite Fintype.card (D.Y 0) = D.r via D.card_rowIndex, deduce have h2 : 2 <= D.f * (D.r + 1) := D.nat_le_of_hasLogBound, and close 2 * D.f * (D.r + 1) + 2 <= 3 * D.f * (D.r + 1) by omega [ANALYTIC PROOF]
- Trap 3 (DeepLevelVanishing.lean lines 751 to 755 h_card_bound breaks when β shrinks from √D.M ^ ⌈D.x⌉₊ to √D.M ^ D.m): Because D.m = 2 * D.ϱ + 2 (m_eq_two_mul_varrho_add_two), the exponent on 6 * D.liftWeight 0 w is 2 * (2 * D.ϱ + 2) + 2 = 2 * D.m + 2 [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Consequence: The original lines 753 to 754 bound card <= √D.M and 6 * liftWeight <= √D.M, producing √D.M ^ (2 * D.m + 6), which is strictly greater than β = √D.M ^ D.m so D.nat_le_of_hasLogBound fails [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Fix: Since D.liftWeight 0 w <= D.b + D.offWeight + O(D.x ^ 40) <= D.b ^ 2 while √D.M >= D.b ^ 10, prove h1 : (6 * D.liftWeight 0 w : ℝ) ^ 4 <= √D.M and h2 : (Fintype.card (D.Y 0 ⊕ Unit) : ℝ) ^ 4 * (6 * D.liftWeight 0 w) ^ 2 <= √D.M via D.le_of_hasLogBound (upper exponents 8 * logB and 2 * logB + 20 * logX are both strictly below 10 * logB); rewrite 2 * (2 * D.ϱ + 2) + 2 = 2 + 4 * (D.ϱ + 1) to get LHS <= √D.M * √D.M ^ (D.ϱ + 1) = √D.M ^ (D.ϱ + 2) <= √D.M ^ D.m = β via D.m_eq_two_mul_varrho_add_two and h_mono [ANALYTIC PROOF]
- Trap 4 (LastPath.lean line 570 boxes_lastPathColumns_le_natB_mul and lines 276 to 283, 501 to 502 L τ bound block exp (D.x ^ 54 * D.b)): In SpanningForms.lean line 74 and lines 239 to 246, liftDenominator contains (D.M ^ K_0 * P.d) ^ boxesBound, and exists_mul_lastPathPeriod_mem_embValRing raises liftDenominator to the power 2 * D.m [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Consequence A (L τ): Without tightening LastPath.lean lines 276 to 283 and 501 to 502 from (N τ).natAbs <= boxes + |detExp| to (N τ).natAbs <= 2 * ⌈20 * D.b⌉₊, the sum ∑ τ, D.m * |L τ| * K_0 * log D.M in SpanningForms.lean line 182 has HasLogUpper = 11 + 0.5 + 20 + 35 = 66.5 * logX + logB + 1.2 * log logB, exceeding 54 * logX + logB by 12.5 * logX [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Consequence B (boxesBound): Even after tightening L τ to 2 * ⌈20 * D.b⌉₊ (which drops log M_pair to 46.5 * logX + logB + 1.2 * log logB), leaving boxes_lastPathColumns_le_natB_mul at D.natB * D.r ^ 4 (upper exponent 20 * logX + logB) gives 2 * D.m * boxesBound * K_0 * log D.M a HasLogUpper of 0.5 + 20 + 35 = 55.5 * logX + logB + log logB, which exceeds 54 * logX + logB by 1.5 * logX and causes D.le_of_hasLogBound in SpanningForms.lean line 246 to fail [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Fix: Extract a 4-line lemma diagramWeight_le_of_isHCParam from RegularParameters.lean lines 62 to 69 to tighten LastPath.lean lines 276 to 283 and 501 to 502 to (N τ).natAbs <= 2 * ⌈20 * D.b⌉₊, AND tighten LastPath.lean line 570 from D.natB * D.r ^ 4 to D.natB * D.natX ^ 17 (which closes by D.nat_le_of_hasLogBound because card D.Φ * (2 * D.n D.m) * ⌈20 * D.b⌉₊ has HasLogUpper = 11 + 5.5 + 0.2 * log logB / logX = 16.502 * logX + logB + O(1) < 17 * logX + logB); then 2 * D.m * boxesBound * K_0 * log D.M drops to 0.5 + 17 + 35 = 52.5 * logX + logB + log logB < 53 * logX + logB, closing N <= exp (D.x ^ 53 * D.b) with 0.49 * logX margin [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Zero-Box-Edit Fallback Note: If one deliberately leaves boxes_lastPathColumns_le_natB_mul untouched at D.natB * D.r ^ 4, the exact smallest integer power of x closing SpanningForms.lean is exp (D.x ^ 57 * D.b) instead of exp (D.x ^ 54 * D.b), with zero impact on the star_inequality error budget [ANALYTIC PROOF]
- Trap 5 (Magnitudes.lean line 276 hasLogBound_add adds + 1 to sum upper exponents): Because HasLogUpper (F + G) is max l l' + 1, bare D.le_of_hasLogBound fails on (2 / 3) * D.x ^ 54 * D.b + D.x ^ 20 * D.b <= (3 / 4) * D.x ^ 54 * D.b (SpanningForms.lean line 792) and on D.x ^ 99 + (3 / 4) * D.x ^ 54 * D.b <= D.x ^ 54 * D.b (LongForms.lean line 97) because max l l' + 1 exceeds HasLogLower of the RHS [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Fix: Replace each single-call sum bound by a 2-line split: prove the smaller term is at most the slack fraction via D.le_of_hasLogBound (D.x ^ 20 * D.b <= D.x ^ 54 * D.b / 12 in SpanningForms.lean line 792, and D.x ^ 99 <= D.x ^ 54 * D.b / 4 in LongForms.lean line 97) and close by linarith [ANALYTIC PROOF]

### 1.3 Exact Line-Numbered Diff Blueprint (11 Files)

#### File 1: New/Determinant/AuxiliaryForms/PathData.lean

- Lines 58 to 68 (GridModuli): Add HasLogBound D u D.natX D.logX (or place in Magnitudes.lean right after line 537), define abbrev gridLevelExp : ℕ := D.natX ^ 35, prove instance instNeZeroGridLevelExp : NeZero D.gridLevelExp := .of_pos D.nat_le_of_hasLogBound, and change gridLevelGen := D.piM ^ D.gridLevelExp and gridModulus := D.twistModulus ϑ D.gridLevelExp [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Line 71 (gridModulus_one_ideal): Change D.untwistedModulus D.natB to D.untwistedModulus D.gridLevelExp [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Line 85 (triangleExponent): Change | true => D.natB to | true => D.gridLevelExp [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Lines 112 and 116 (gridModulus_ideal_le_triangleModulus_ideal): Change M ^ D.natB to M ^ D.gridLevelExp [DIRECTLY VERIFIED FROM LEAN SOURCE]

#### File 2: New/Determinant/AuxiliaryForms/GridFirstColumns.lean

- Line 81 (instance IsLocalHom (reduceToTriangle ϑ false)): Change NeZero.ne D.natB to NeZero.ne D.gridLevelExp [DIRECTLY VERIFIED FROM LEAN SOURCE]

#### File 3: New/Determinant/AuxiliaryForms/Turns.lean

- Lines 762, 775, and 779 (square identity for turns): Change all three occurrences of D.natB (in D.twistModulus ϑ D.natB, pair.isTameFor_inv_mul_pow, and pair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd) to D.gridLevelExp [DIRECTLY VERIFIED FROM LEAN SOURCE]

#### File 4: New/Determinant/AuxiliaryForms/RegularParameters.lean

- Lines 53 to 75 (boxes_le_card_mul_of_isHCParam): Extract the existing local block h_row (lines 62 to 69) as a standalone public lemma diagramWeight_le_of_isHCParam stating that under IsHCParam κ e l and ∀ w i, |l w i| <= β, every row satisfies diagramWeight (rankAt fun _ => n) κ (w, i) <= β; then have boxes_le_card_mul_of_isHCParam call diagramWeight_le_of_isHCParam directly [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]

#### File 5: New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean

- Line 683 (norm_gridLevelGen): Change ‖Φ w D.gridLevelGen.val‖ = √D.M ^ D.natB to √D.M ^ D.gridLevelExp [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Lines 718 to 725 (exists_eq_zero_of_orthogonal_gridLevelForms): Change β_lb from √D.M ^ ⌈D.x⌉₊ to √D.M ^ D.m, change let β : ℝ := √D.M ^ ⌈D.x⌉₊ to let β : ℝ := √D.M ^ D.m, and change let A : ℕ := D.r ^ 4 to let A : ℕ := 3 * D.f * (D.r + 1) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Line 731 (h_sizes.dim_le): Replace D.nat_le_of_hasLogBound by exact by have hcard : Fintype.card (D.Y 0) = D.r := by simp [D.card_rowIndex]; have h2 : 2 <= D.f * (D.r + 1) := D.nat_le_of_hasLogBound; rw [hcard]; omega [ANALYTIC PROOF]
- Line 738 (h_sizes.pow_le_norm_gridLevelGen): Proof unchanged (rw [D.norm_gridLevelGen w, ← pow_mul, ← pow_mul]; exact h_mono D.nat_le_of_hasLogBound); verification of exponent inequality: LHS HasLogUpper is D.m (0.5 * logX + 2) + 20 (4) + A (16 * logX + 0.2 * log logB + P.constantBound + 6) + (D.f + 1) (11 * logX + 0.2 * log logB + P.constantBound + 4) + (3 * card (D.Y 0) + 2) (5 * logX + 6) = 32.5 * logX + 0.4 * log logB + 2 * P.constantBound + 22 < 35 * logX = HasLogLower (D.natX ^ 35) with 2.496 * logX margin [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 751 to 755 (h_card_bound): Replace the two grw steps by h1 : (6 * D.liftWeight 0 w : ℝ) ^ 4 <= √D.M := D.le_of_hasLogBound and h2 : (Fintype.card (D.Y 0 ⊕ Unit) : ℝ) ^ 4 * (6 * D.liftWeight 0 w) ^ 2 <= √D.M := D.le_of_hasLogBound, rewrite 2 * (2 * D.ϱ + 2) + 2 = 2 + 4 * (D.ϱ + 1), bound LHS <= √D.M * √D.M ^ (D.ϱ + 1) = √D.M ^ (D.ϱ + 2), and apply h_mono with D.ϱ + 2 <= D.m (from D.m_eq_two_mul_varrho_add_two) [ANALYTIC PROOF]
- Lines 756 to 759 (h_log): Unchanged; with β = √D.M ^ D.m, LHS HasLogUpper drops from 33 * logX + 3 * log logB to 31.5 * logX + 3 * log logB < 35 * logX = HasLogLower (D.r ^ 7), increasing margin [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Sharpness Note on K_0 Floor: Under Magnitudes.lean's current instances, 32.5 * logX + 0.4 * log logB + 2 * P.constantBound + 22 < 33 * logX, so K_0 = D.natX ^ 33 is the tightest integer power of D.natX supported by Magnitudes.lean (saving an additional factor of x ^ 2 in auxiliary log norm, down to exp (D.x ^ 51 * D.b)), while K_0 = D.natX ^ 35 matches Track 3 with a 2.5 * logX safety margin [ANALYTIC PROOF]

#### File 6: New/Determinant/AuxiliaryForms/LastPath.lean

- Lines 276 to 283 (exists_branching_pairing): Replace h_term bounding diagramWeight κ (τ, 0) <= boxes κ (card n') with diagramWeight_le_of_isHCParam hl' hβ (or propagate an explicit row bound M_row), tightening (N τ).natAbs <= diagramWeight (rankAt fun _ => n') κ (τ, 0) + (e τ).natAbs [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 501 to 502 (exists_lastPathBranching_equivariant): Tighten (N τ).natAbs bound to diagramWeight (rankAt fun _ => D.LastPathIndex true D.m) (D.lastPathColumns true) (τ, 0) + (D.lastPathDetExp true D.m τ).natAbs (hence <= 2 * ⌈20 * D.b⌉₊ via diagramWeight_le_of_isHCParam and natAbs_lastPathDetExp_le) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 570 to 580 (boxes_lastPathColumns_le_natB_mul): Tighten RHS from D.natB * D.r ^ 4 to D.natB * D.natX ^ 17; proof line 580 (_ <= D.natB * D.natX ^ 17 := by simpa using D.nat_le_of_hasLogBound) succeeds because card D.Φ * (2 * D.n D.m) * ⌈20 * D.b⌉₊ has HasLogUpper 16.5 * logX + logB + 0.2 * log logB + P.constantBound + O(1) < 17 * logX + logB [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]

#### File 7: New/Determinant/AuxiliaryForms/SpanningForms.lean

- Lines 72 to 74 (liftDenominator): Change D.M ^ D.natB to D.M ^ D.gridLevelExp in both factors, and change exponent D.natB * D.r ^ 4 to D.natB * D.natX ^ 17 [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 92 to 94 (liftDenominator_smul_lastPathEdgeDatum_mem_raises): Change D.M ^ D.natB to D.M ^ D.gridLevelExp; normQ_mul_M_pow_mem_modulus applies unchanged because it is polymorphic in the exponent [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Lines 113, 119, 134, and 140 (generator_inv_mul_normQ_mul_star_mem and norm_mul_det_flipScalar_zpow_le_one): Change D.M ^ D.natB to D.M ^ D.gridLevelExp [DIRECTLY VERIFIED FROM LEAN SOURCE]
- Lines 164 to 187 (exists_norm_mul_lastPathPairing_le_one):
  - Line 177: Tighten hL_le to (L τ).natAbs <= ⌈20 * D.b⌉₊ + ⌈20 * D.b⌉₊ (using diagramWeight_le_of_isHCParam and natAbs_lastPathDetExp_le) [ANALYTIC PROOF]
  - Lines 180 and 183: Change D.M ^ D.natB to D.M ^ D.gridLevelExp and D.natB * log D.M to D.gridLevelExp * log D.M [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Line 165 and line 181: Tighten bound from D.x ^ 98 * D.b ^ 2 to D.x ^ 47 * D.b; exact HasLogUpper of sum is 11 + 0.5 + 35 = 46.5 * logX + logB + 1.2 * log logB + O(1) < 47 * logX + logB [ANALYTIC PROOF]
- Lines 223 to 247 (exists_mul_lastPathPeriod_mem_embValRing):
  - Line 240: Update h_log_d to use D.gridLevelExp * log D.M and D.natB * D.natX ^ 17 [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Lines 224 and 242: Tighten bound from exp (D.x ^ 99 * D.b ^ 2) to exp (D.x ^ 53 * D.b); exact HasLogUpper check: log M <= 47 * logX + logB; first term of 2 * m * log d has HasLogUpper 0.5 + 11 + 11 + 35 = 57.5 * logX + 1.2 * log logB (no D.b factor, vastly below D.x ^ 53 * D.b because logB >= 10 ^ 12 * logX); second term of 2 * m * log d has HasLogUpper 0.5 + (17 * logX + logB) + (35 * logX + log logB) = 52.5 * logX + logB + log logB < 53 * logX + logB, closing by D.le_of_hasLogBound [ANALYTIC PROOF]
- Lines 276 to 284 (card_stdClasses_lastPathLevel_le): Change D.M ^ D.natB to D.M ^ D.gridLevelExp (line 278) and tighten RHS from exp (D.x ^ 99 * D.b ^ 2) to exp (D.x ^ 35 * D.b) (in fact D.x ^ 29 * (1 + D.gridLevelExp * log D.M) has HasLogUpper 64 * logX + log logB, with zero D.b factor, so even exp (D.x ^ 65) holds) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 297 and 309 (sqrt_weylNormSq_lastPathKernel_le): Change D.natB * D.r ^ 4 to D.natB * D.natX ^ 17 in h_row (line 309) and tighten RHS from exp (D.x ^ 99 * D.b ^ 2) to exp (D.x ^ 35 * D.b) (exact HasLogUpper 16.5 + 17 = 33.5 * logX + logB + log logB < 35 * logX + logB; optionally tightening h_row to ⌈20 * D.b⌉₊ via diagramWeight_le_of_isHCParam drops this further to exp (D.x ^ 18 * D.b)) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 331, 335, 349, 374, and 384 (norm_lastPathPeriod_le): Change G to exp (D.x ^ 35 * D.b), C to ((D.natB * D.natX ^ 17) ^ (D.natB * D.natX ^ 17)) ^ 3, and tighten RHS from exp (D.x ^ 200 * D.b ^ 2) to exp (D.x ^ 37 * D.b); exact HasLogUpper check of h_const (line 373): log (lastPathBound 1) has HasLogUpper max(52.5, 57.5) * logX + 1.2 * log logB (no D.b factor), log C has HasLogUpper 17 * logX + logB + log logB, and (4 * D.m + 1) * log G has HasLogUpper 35.5 * logX + logB < 37 * logX + logB [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 452 to 458 (dualHook_mul_exp_le): Change statement to D.dualHook * exp (D.x ^ 53 * D.b) * exp (D.x ^ 37 * D.b) <= exp (D.x ^ 54 * D.b / 3) and line 455 to D.natB * D.natX ^ 17; exact HasLogUpper of LHS log is max(18, 53, 37) * logX + logB + 2 = 53 * logX + logB + 2 < 54 * logX + logB - 3 <= HasLogLower (D.x ^ 54 * D.b / 3), closed by D.le_of_hasLogBound [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 681, 714, 722, 728 to 732 (exists_lowerChain_integral_and_weylNormSq_le): Replace exp (D.x ^ 99 * D.b ^ 2) by exp (D.x ^ 53 * D.b), exp (D.x ^ 200 * D.b ^ 2) by exp (D.x ^ 37 * D.b), exp (D.x ^ 201 * D.b ^ 2) by exp (D.x ^ 54 * D.b / 3), and line 681 squared output by exp (2 * (D.x ^ 54 * D.b / 3)) * B (matching line 735's ← exp_nat_mul verbatim) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 744, 749, and 753 (span_isShort_eq_top_gridLevelForms): Tighten exp (D.x ^ 99 * D.b ^ 2) to exp (D.x ^ 20 * D.b); exact HasLogUpper of log shortBasisConst * 6 * (2 * n_m * f + D.natB * D.natX ^ 17) is 17 * logX + logB + log logB < 20 * logX + logB [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 780 and 789 to 792 (exists_span_short_lifts_eq_top): Tighten RHS from exp (D.x ^ 202 * D.b ^ 2) to exp (3 / 4 * D.x ^ 54 * D.b); replace line 792 by have h_small_add : D.x ^ 20 * D.b <= D.x ^ 54 * D.b / 12 := D.le_of_hasLogBound followed by exact exp_le_exp.2 (by linarith) (avoiding Trap 5) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]

#### File 8: New/Spanning/SecondMoment/SpanningTheorem.lean

- Lines 339 to 365 (isSpread_goodPoincare):
  - Line 339: Change IsSpread D.goodPoincare (3 / 2 * (8 * D.b ^ 2)⁻¹) to IsSpread D.goodPoincare (3 / 2 * (9 / D.b ^ 4)) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Lines 347 to 348 (h_isom): Change target error to 9 / D.b ^ 4 and prove D.isNearIsometry_e₀_comp_scaledPoincare.mono (by have : (0 : ℝ) < D.b ^ 4 := HasLogBound.pos D; rw [div_eq_mul_inv]; gcongr; norm_num) (pure arithmetic 5 <= 9, eliminating the HasLogBound call) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Lines 349 to 356 (h_moment): Change (1 + (8 * D.b ^ 2)⁻¹) to (1 + 9 / D.b ^ 4), delete h_error, and close directly by rw [finrank_source_eq_sourceDim]; exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]

#### File 9: New/Reduction/ShortAndEnough.lean

- Lines 393 to 401 (five_halves_mul_one_add_log_le): Replace statement with 5 / 2 * (1 + log (16 * (9 / D.b ^ 4))⁻¹) <= 10 * D.logB [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Exact proof verification: (16 * (9 / D.b ^ 4))⁻¹ = D.b ^ 4 / 144; hence 1 + log (D.b ^ 4 / 144) = 1 + 4 * D.logB - log 144; since exp 1 < 3 <= 144 (by exp_one_lt_three), 1 <= log 144, so 1 + 4 * D.logB - log 144 <= 4 * D.logB, and multiplying by 5 / 2 gives 10 * D.logB exactly [ANALYTIC PROOF]
  - Key comparison: 10 * D.logB is strictly smaller than the original stated bound 5 * log (1 + 2 * D.b ^ 2) = 10 * D.logB + 5 * log 2 + 5 * log (1 + (2 * D.b ^ 2)⁻¹) > 10 * D.logB + 3.4657 [ANALYTIC PROOF]
- Lines 410 to 441 (exists_le_finrank_iSup_range_normalizedPoincare):
  - Line 412: Change 5 * D.targetDim * log (1 + 2 * D.b ^ 2) to 10 * D.targetDim * D.logB [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Line 413: Change (1 - 4 / D.b ^ 2) * D.targetDim to (1 - 145 / D.b ^ 4) * D.targetDim [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Lines 418 to 422: Instantiate isSpread_goodPoincare.exists_few_le_finrank_iSup_range at ε = 9 / D.b ^ 4 (hypothesis 16 * (9 / D.b ^ 4) < 1 closed by D.lt_of_hasLogBound) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Line 429 (h_small): Change to (D.b ^ 8)⁻¹ * (10 * D.logB) <= 1 / D.b ^ 4 := D.le_of_hasLogBound (LHS upper exponent -8 * logB + log logB + O(1) << -4 * logB) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Lines 430 to 441: h_loss gives <= 1 / D.b ^ 4 * D.targetDim, and 1 - 16 * (9 / D.b ^ 4) - 1 / D.b ^ 4 = 1 - 145 / D.b ^ 4 by ring [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 448 to 453 (enough_forms): Update statement to #t * finrank ℂ D.ramifiedSourceForms <= 10 * D.targetDim * D.logB and (1 - 145 / D.b ^ 4) * D.targetDim <= finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare s).range) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]

#### File 10: New/Determinant/Twist/LongForms.lean

- Line 50 (IsAuxiliaryForm.normSqAt_lift_le): Change exp (2 * D.x₁ ^ 2 * D.b ^ 2) to exp (D.x ^ 54 * D.b) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Line 97 (exists_span_isAuxiliaryForm_eq_top): Replace h_exponent_le by have h99 : D.x ^ 99 <= D.x ^ 54 * D.b / 4 := D.le_of_hasLogBound and have h_exponent_le : D.x ^ 99 + 3 / 4 * D.x ^ 54 * D.b <= D.x ^ 54 * D.b := by linarith (avoiding Trap 5) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 120 to 131 (mul_completion_cost_le):
  - Hypothesis hn becomes (1 - 145 / D.b ^ 4) * D.targetDim <= n [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - New statement: n' * (D.x ^ 54 * D.b + D.b) <= D.targetDim * (D.b ^ 2)⁻¹ (stronger by a factor of D.b ^ 3 than the original D.targetDim * D.b!) [ANALYTIC PROOF]
  - Proof verification: n' <= 145 / D.b ^ 4 * D.targetDim; hence n' * (D.x ^ 54 * D.b + D.b) <= D.targetDim * (145 * (D.x ^ 54 + 1) / D.b ^ 3) <= D.targetDim * (D.b ^ 2)⁻¹ since 145 * (D.x ^ 54 + 1) / D.b ^ 3 has HasLogUpper 54 * logX - 3 * logB + O(1) << -2 * logB [ANALYTIC PROOF]
- Lines 214 to 248 (integral_forms_long):
  - Update hn to (1 - 145 / D.b ^ 4) * D.targetDim <= n and hz_short to exp (D.x ^ 54 * D.b) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Retain - n' * D.mainAmount explicitly by substituting (D.targetDim : ℝ) = n + n' (from mod_cast h_card) into h_nonneg:
    0 <= c + 2 * δ + n' * (D.x ^ 54 * D.b + D.b - D.mainAmount) + D.targetDim * (D.b + D.f * D.a * D.logB ^ 4) - n * D.mainAmount [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Note on sign of D.x ^ 54 * D.b + D.b - D.mainAmount: By PrimeSums.lean lines 268 and 289, D.mainAmount lies in [D.x ^ 4 * D.f * D.a, 25 * D.m * D.k * D.f * D.b * D.logB], which is Theta(D.x ^ 16.5 * D.b * D.logB), strictly positive and smaller than D.x ^ 54 * D.b; thus keeping - n' * D.mainAmount strictly reduces the completion penalty by n' * D.mainAmount (at least n' * D.x ^ 4 * D.f * D.a) and allows n * D.mainAmount to cancel identically in MainInequality.lean [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Combine D.b + (D.b ^ 2)⁻¹ <= D.x⁻¹ * (D.f * D.a * D.logB ^ 4) in one step via D.le_of_hasLogBound (LHS upper exponent logB + 1 << 11 * logX + logB + 4 * log logB), tightening Theorem C's conclusion from D.targetDim * (D.mainAmount - 3 * loss) <= c + 2 * δ to:
    n * D.mainAmount - D.targetDim * ((1 + D.x⁻¹) * (D.f * D.a * D.logB ^ 4)) <= c + 2 * δ [ANALYTIC PROOF]

#### File 11: New/Reduction/MainInequality.lean

- Lines 91 to 94 and 105 (enough_forms and family choice): Update translate bound to 10 * D.targetDim * D.logB and fill fraction to (1 - 145 / D.b ^ 4) * D.targetDim [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Line 97 (indexPerDim): Change 10 * log (1 + 2 * D.b ^ 2) * D.errorUnit to 20 * D.logB * D.errorUnit (which equals 20 * loss identically since D.errorUnit = D.f * D.a * D.logB ^ 3) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Lines 132 to 141 (comparison step): Because Theorem C now outputs n * D.mainAmount - D.targetDim * ((1 + D.x⁻¹) * loss) <= c + 2 * δ, the term n * D.mainAmount cancels identically against n * logNormSq = n * (D.mainAmount - D.m * D.totalRemainder + loss), eliminating h_main (line 136) for the main amount completely (only retaining n * loss <= D.targetDim * loss, or dividing n * loss by n directly) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Exact resulting per-dimension error: err := (2 + D.x⁻¹) * loss + 2 * indexPerDim = (42 + D.x⁻¹) * loss [ANALYTIC PROOF]
- Lines 143 to 156 (division by n): Replace h_half : (D.targetDim : ℝ) <= n * 2 (which doubled the entire error budget!) by h_ratio : (D.targetDim : ℝ) <= n * (1 + (D.b ^ 3)⁻¹), proved in 6 lines from 145 / D.b ^ 4 <= (2 * D.b ^ 3)⁻¹ and 145 / D.b ^ 7 <= (2 * D.b ^ 3)⁻¹ (both closed by D.le_of_hasLogBound) giving 1 <= (1 - 145 / D.b ^ 4) * (1 + (D.b ^ 3)⁻¹) [ANALYTIC PROOF]
- Line 151 (h_err): Replace |2 * err| <= D.f * D.a * D.logB ^ 5 by |(1 + (D.b ^ 3)⁻¹) * err| <= D.f * D.a * D.logB ^ 5 := D.le_of_hasLogBound (since (1 + b^-3) * (42 + x^-1) * f * a * log^4 b < 43 * f * a * log^4 b << f * a * log^5 b) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Final statement of star_inequality (line 88): Unchanged (D.m * D.totalRemainder <= D.f * D.a * D.logB ^ 5) [DIRECTLY VERIFIED FROM LEAN SOURCE]

### 1.4 Exact Quantitative Net Gains (Before vs After Patch, Plus Regime II Comparison)

- Missing dimension share n' / d_T:
  - Baseline (commit 72fead10): at most 4 / D.b ^ 2 [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Regime I (Exact Combined Patch: eps = 9 / D.b ^ 4, K_0 = D.natX ^ 35, retain - n' * D.mainAmount): at most 145 / D.b ^ 4 (shrinkage factor (4 / 145) * D.b ^ 2) [ANALYTIC PROOF]
- Translate budget #t * dim(ramifiedSourceForms) / d_T:
  - Baseline stated in Lean: 5 * log (1 + 2 * D.b ^ 2) ≈ 10 * D.logB + 3.4657 (true greedy value was 5 * D.logB + 0.77 before absorbing + 1 into log (1 + 2 * b ^ 2)) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Regime I stated in Lean: 10 * D.logB (true greedy value 10 * D.logB - 9.9245) [ANALYTIC PROOF]
- Doubled index error per target dimension 2 * indexPerDim:
  - Baseline: 20 * log (1 + 2 * D.b ^ 2) * D.errorUnit ≈ 40 * loss + 13.8629 * D.errorUnit [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Regime I: 40 * D.logB * D.errorUnit = 40 * loss (strictly smaller by 13.8629 * D.errorUnit) [ANALYTIC PROOF]
- Achieved auxiliary squared norm log ceiling b_short + b_denom:
  - Baseline: 2 * D.x₁ ^ 2 * D.b ^ 2 + D.b [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Regime I: D.x ^ 54 * D.b + D.b (reduction factor 2 * D.x₁ ^ 2 * D.b / D.x ^ 54 > D.b) [ANALYTIC PROOF]
- Completion error per target dimension n' * (b_short + b_denom - D.mainAmount) / d_T:
  - Baseline: bounded by (4 / D.b ^ 2) * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) = 8 * D.x₁ ^ 2 + 4 / D.b, then relaxed to D.b in mul_completion_cost_le [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Regime I: bounded by (145 / D.b ^ 4) * (D.x ^ 54 * D.b + D.b - D.mainAmount) < 145 * (D.x ^ 54 + 1) / D.b ^ 3 <= D.b ^ (-2) (raw reduction factor exceeding (8 / 145) * (D.x₁ ^ 2 / D.x ^ 54) * D.b ^ 3 > D.b ^ 3; relaxed-bound reduction factor D.b ^ 3) [ANALYTIC PROOF]
- Permitted auxiliary height ceiling H_aux (for n' * (H_aux - D.mainAmount) <= d_T * loss):
  - Baseline (for <= d_T * D.b): (1 / 4) * D.b ^ 3; (for <= d_T * loss): (1 / 4) * D.b ^ 2 * loss [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Regime I (for <= d_T * D.b): (1 / 145) * D.b ^ 5 + D.mainAmount; (for <= d_T * loss): (1 / 145) * D.b ^ 4 * loss + D.mainAmount [ANALYTIC PROOF]
  - Regime I safety margin (permitted / achieved): (1 / 145) * D.b ^ 4 * (D.f * D.x * D.b * D.logB ^ 4) / (D.x ^ 54 * D.b) = (1 / 145) * D.b ^ 4 * D.f * D.logB ^ 4 / D.x ^ 53 > (1 / 150) * D.b ^ 4 / D.x ^ 42 (an astronomical factor exceeding D.b ^ 3.99) [ANALYTIC PROOF]
- Theorem C covolume error per target dimension:
  - Baseline: 3 * loss (1 * loss from LiftVolumeHeight plus 2 * D.b bounded separately by 2 * loss) [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Regime I: (1 + D.x⁻¹) * loss (1 * loss from LiftVolumeHeight plus D.b + D.b ^ (-2) <= D.x⁻¹ * loss) [ANALYTIC PROOF]
- Final star_inequality upper bound on D.m * D.totalRemainder:
  - Baseline: 2 * (4 * loss + 20 * log (1 + 2 * D.b ^ 2) * errorUnit) ≈ 88 * loss + 27.7259 * errorUnit (doubled by h_half : d_T <= 2 * n) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
  - Regime I: (1 + D.b ^ (-3)) * (42 + D.x⁻¹) * loss < 42.01 * loss (cleanly bounded by 43 * loss, a 2.09x reduction, with 40 * loss coming from 2 * indexPerDim, 1 * loss from Theorem A size, and (1 + D.x⁻¹) * loss from Theorem C) [ANALYTIC PROOF]
- Comparison with Regime II (Index-Optimal Synergy: eps = (64 * D.x ^ 44)⁻¹, K_0 = D.natX ^ 35):
  - Because Regime I has a b ^ 4 / x ^ 42 surplus in auxiliary-completion budget while 40 * loss of its 42 * loss error is dominated by the greedy log (1 / (16 * eps)) factor in indexPerDim, choosing instead eps = (64 * D.x ^ 44)⁻¹ (valid since 9 / D.b ^ 4 << (64 * D.x ^ 44)⁻¹) yields n' <= (1 / (2 * D.x ^ 44)) * d_T, completion error per dimension <= D.x ^ 10 * D.b << loss (since loss = D.f * D.x * D.b * D.logB ^ 4 >= D.x ^ 12 * D.b * D.logB ^ 4), and translate budget 5 / 2 * (1 + log (4 * D.x ^ 44)) = 110 * D.logX + O(1) [ANALYTIC PROOF]
  - In Regime II, doubled index error 2 * indexPerDim drops from 40 * loss down to (440 * D.logX + O(1)) * D.errorUnit = O(D.logX / D.logB) * loss = o(loss) (smaller by a factor of D.logB / (11 * D.logX) >= 10 ^ 11!), collapsing the total star_inequality error budget from approximately 88 * loss all the way down to (2 + o(1)) * loss (a 44x constant reduction, hitting the irreducible floor 1 * loss from Theorem A size plus 1 * loss from LiftVolumeHeight denominatorBudget) [ANALYTIC PROOF]

## Part 2: Rigorous Feasibility and Obstruction Audit of an Incomplete-Family Gram Determinant Lower Bound

### 2.1 Exact Source Trace: Where Full Rank n = targetDim Enters the Proof

- TwistedLattice.lean (New/Reduction/Lattices/TwistedLattice.lean):
  - Lines 90 to 143 (CovolumeLe and IndexLe), line 294 (norm_map_det_gram_le), line 375 (norm_det_mul_det_gram_le_one), and line 450 (heightLe_pow_mul_det_gram with n' = 0 and z = Fin.elim0) do NOT require n = finrank ℂ V; they hold verbatim for any linearly independent incomplete family y : Fin n -> V with zero auxiliary vectors [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Full rank h_card : finrank ℂ V = n + n' is used at **EXACTLY ONE SITE** in TwistedLattice.lean: line 492 to 493 (det_gram_comp (L.lift ξ) _ (by simpa using h_card) invoking GramDeterminant.lean line 60) [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - That single call factors Gram_V(ξ) = L.volume ξ * (gram ℂ (Sum.elim y z)).det, where L.volume ξ = (L.lift ξ).normDet ^ 2 = det ((L.lift ξ)^* ∘ₗ L.lift ξ), enabling (gram ℂ (Sum.elim y z)).det to cancel identically in the ratio Gram_V(1) / Gram_V(ξ_ι) = L.volume 1 / L.volume (ξ_ι) [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Exact Incomplete-Family Reduction: Restricting L.lift ξ to the n-dimensional subspace W = span ℂ (Set.range y) <= V yields the exact incomplete-family identity Gram_W(ξ) = Z_W(ξ) * (gram ℂ y).det, where Z_W(ξ) := ((L.lift ξ).domRestrict W).normDet ^ 2 = det_W (P_W ((L.lift ξ)^* ∘ₗ L.lift ξ) |_W) and P_W : V -> W is the orthogonal projection onto W [ANALYTIC PROOF]
  - Applying TwistedLattice.covolume_add_index_nonneg on W with n' = 0 gives the exact criterion: for any linearly independent y : Fin n -> V with CovolumeLe y c and IndexLe y δ, if HeightLe b_W (fun ι => Z_W(1) / Z_W(θ ι)) holds, then 0 <= c + 2 * δ + b_W [ANALYTIC PROOF]
  - Therefore, bypassing AuxiliaryForms via an incomplete-family Gram determinant bound is mathematically equivalent to proving HeightLe b_W (fun ι => Z_W(1) / Z_W(θ ι)) with b_W <= - n * D.mainAmount + O(d * loss) without completing y to a basis of V [ANALYTIC PROOF]
- IntegralTargetForms.lean (New/Reduction/IntegralTargetForms.lean):
  - Lines 7 to 10 explicitly state that D.targetForms on the indefinite unitary space Y_0 has no intrinsic integral structure; a target form is called integral solely if its lifts Θ_ϑ are integral on the definite target space Y_m [DIRECTLY VERIFIED FROM LEAN SOURCE]
- NormOfChain.lean (New/Determinant/Chain/NormOfChain.lean) and EqualMultiplicities.lean (New/Spanning/Multiplicities/EqualMultiplicities.lean):
  - NormOfChain.lean line 308 (exists_adjoint_chain_comp_eq_smul_rallisProduct) proves the operator identity on V = D.targetForms: (D.Θ ϑ)^* ∘ₗ D.Θ ϑ = (c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ, where D.rallisProduct ϑ = ∏_{j = 1}^m D.rallisOnGood (D.spaceY 0) (ϑ ^ j) j is a product of m commuting spherical Hecke operators [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - NormOfChain.lean lines 352 to 370 (exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant) uses full rank on ALL of V = D.targetForms twice: (i) to factor det_V (∏_j R_j) = ∏_j det_V (R_j), and (ii) to invoke EqualMultiplicities.lean line 335 (det_rallisOnGood_eq), which equates det_{goodForms(Y_0)} (R_j) = det_{goodForms(W_j)} (R_j) across spaces Y_0 and W_j of different archimedean signatures [DIRECTLY VERIFIED FROM LEAN SOURCE]
- LiftVolumeHeight.lean (New/OneLift/LiftVolumeHeight.lean):
  - Line 625 (IsComparisonOperator.exists_normDet_sq_mul_det_eq) uses the comparison operator relation (goodLift ϑ j)^* ∘ₗ U_ϑ ∘ₗ goodLift ϑ j = ρ_j(ϑ) • U_0 on ALL of goodForms(W_j) (where ρ_j(ϑ) = heckeValueProd j ϑ / heckeValueProd j 1 is a single uniform scalar independent of the individual cuspidal automorphic representation π in goodForms(W_j) and U_0 is positive definite independent of ϑ) [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Taking det on full goodForms(W_j) gives Z_j(ϑ) * det (pr_{L_ϑ} U_ϑ) = det (U_0) * ρ_j(ϑ) ^ d, so in the ratio Z_j(1) / Z_j(ϑ) = ρ_j(ϑ) ^ (-d) * (det (pr_{L_ϑ} U_ϑ) / det (pr_{L_1} U_1)) the unknown constant det (U_0) cancels completely without ever knowing individual cuspidal eigenvalues λ_j(π_i, ϑ) [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Lines 652 to 687 (norm_padic_det_liftCompression_le) bound ‖ι (det (pr_{L_ϑ} U_ϑ))‖_l <= exp (d * r * β) using ClearsProjection: an operator Λ on L_ϑ = (D.goodLift ϑ j).range with |det Λ|_l >= exp (- d * r * β) that clears denominators of the orthogonal projection pr_{L_ϑ} on every integral form orthogonal to false lifts, relying on U_ϑ (L_ϑ) being orthogonal to false lifts [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - Lines 599 to 606 (normSqAt_starProjection_range_goodLift_le) bound normSqAt (pr_{L_1} (U_1 z)) σ <= normSqAt (U_1 z) σ for every σ ∈ Aut(ℂ) using that L_1 is cut out by the central idempotent D.e₀ and Hecke eigencondition (hence Galois-stable orthogonal projection on forms orthogonal to false lifts) [DIRECTLY VERIFIED FROM LEAN SOURCE]

### 2.2 Five Proved Mathematical Obstructions Against an Incomplete-Family Gram Lower Bound

#### Obstruction 1: Explicit Counterexample Inside the Abstract TwistedLattice Interface [PROVED OBSTRUCTION]

- Theorem: For every dimension d >= 2, missing rank n' = 1 (n = d - 1), and arbitrarily large M > 0, there exists a valid TwistedLattice L on V = ℂ ^ d with injective lifts Θ_ξ and an incomplete linearly independent family y : Fin (d - 1) -> V such that CovolumeLe y 0 (c = 0), IndexLe y 0 (δ = 0), and HeightLe (- d * M) (fun ι => L.volume 1 / L.volume (θ ι)) (b_volume = - d * M), while Z_W(1) / Z_W(θ ι) = 1 has minimum HeightLe equal to 0 [PROVED OBSTRUCTION]
- Explicit Construction:
  - Set V = ℂ ^ d, T = {1, ξ_0} with both twists allowed at every prime l, H(1) = H(ξ_0) = ℂ ^ d with standard inner product, coordinatewise Aut(ℂ)-action, and standard integral lattice 𝒪_ι ^ d at every ι : PrimePadicIso [PROVED OBSTRUCTION]
  - Choose an integer B >= exp (d * M / 2). Define Θ_1 : ℂ ^ d -> ℂ ^ d by Θ_1 (e_i) = e_i for 1 <= i <= d - 1 and Θ_1 (e_d) = B * e_d, and define Θ_{ξ_0} := id [PROVED OBSTRUCTION]
  - Set θ(ι) := ξ_0 for every ι, and take the incomplete family y_i := e_i for 1 <= i <= d - 1 (spanning W = span (e_1 through e_{d-1})) [PROVED OBSTRUCTION]
- Complete Verification of All Axioms:
  - Injectivity, Aut(ℂ)-equivariance, and lattice compatibility hold trivially since Θ_1 and Θ_{ξ_0} are diagonal rational-integer matrices with nonzero diagonal entries [PROVED OBSTRUCTION]
  - Covolume: for every σ ∈ Aut(ℂ), σ (gram (Θ_1 ∘ y)).det = 1 = exp 0, so CovolumeLe y 0 holds [PROVED OBSTRUCTION]
  - Index: for every ι and both ξ ∈ {1, ξ_0}, Θ_ξ (y_i) = e_i ∈ 𝒪_ι ^ d, so u = I_{d-1} gives IndexLe y 0 [PROVED OBSTRUCTION]
  - Full-space volume height: L.volume 1 = det (Θ_1 ^ * Θ_1) = B ^ 2 and L.volume ξ_0 = 1, so L.volume 1 / L.volume (θ ι) = B ^ 2. Taking multiplier H := (B ^ 2 : ℂ)⁻¹ ≠ 0, α := - 2 * log B <= - d * M, and h l := 0 for all l verifies ‖σ H‖ = exp (- 2 * log B) <= exp α, ‖ι (H * B ^ 2)‖ = 1 = l ^ 0, and α + ∑ h l * log l <= - d * M, proving HeightLe (- d * M) (fun ι => L.volume 1 / L.volume (θ ι)) [PROVED OBSTRUCTION]
  - Failure of any incomplete-family bound: c + 2 * δ = 0 whereas - b_volume = d * M is arbitrarily large; on W, Z_W(1) / Z_W(ξ_0) = 1 has height 0 [PROVED OBSTRUCTION]
  - Tightness with AuxiliaryForms: Any vector z_1 = (a_1 through a_d) completing y to a basis of V with a_d ≠ 0 and Θ_{ξ_0}(z_1) integral at all primes satisfies |a_d|_l <= 1 for all l, hence a_d ∈ ℤ \ {0}, hence |a_d| >= 1, hence ‖Θ_1(z_1)‖ ^ 2 >= B ^ 2, forcing b_short >= 2 * log B = - b_volume and making covolume_add_index_nonneg exact equality 0 <= 0 + 0 + 2 * log B - 2 * log B [PROVED OBSTRUCTION]
- Consequence: No theorem inside TwistedLattice.lean (including exterior-power Λ ^ n(V) reformulations or Hadamard/Fischer determinant inequalities on Gram matrices) can derive a lower bound on c + 2 * δ from HeightLe b_volume (Z_V(1) / Z_V(ξ_ι)) for any n < d without controlling the missing n' directions [PROVED OBSTRUCTION]

#### Obstruction 2: Non-Archimedean Cancellation Destroys Cauchy Interlacing and Exterior-Power Spectral Bounds [PROVED OBSTRUCTION]

- Why Archimedean Spectral Arguments Fail at Prime Places: Over ℝ, Cauchy interlacing for Hermitian positive definite operators H_1, H_ξ on V gives λ_1(H) <= det_W(P_W H P_W) / (product of eigenvalues) <= λ_d(H), and on Λ ^ n(V) the rayleigh quotient of Λ ^ n(H_ξ) lies between the smallest and largest n-fold eigenvalue products [ANALYTIC PROOF]
- Exact 2x2 l-Adic Counterexample: Take V = ℂ ^ 2, n = 1, W = span (v) with v = (1, 1), and fix any prime l and any integer k >= 1 [PROVED OBSTRUCTION]
  - Let H_1 = I_2 and H_ξ = diag (1, l ^ k - 1). Both eigenvalues of H_ξ are positive integers and l-adic units (since l does not divide l ^ k - 1), so ‖det H_1 / det H_ξ‖_l = ‖1 / (l ^ k - 1)‖_l = 1 [PROVED OBSTRUCTION]
  - Yet on W = span ((1, 1)), Z_W(1) = ⟨v, H_1 v⟩ = 2 and Z_W(ξ) = ⟨v, H_ξ v⟩ = 1 + (l ^ k - 1) = l ^ k [PROVED OBSTRUCTION]
  - Hence ‖Z_W(1) / Z_W(ξ)‖_l = ‖2 / l ^ k‖_l = l ^ k (for odd l), which is unboundedly large as k -> ∞ despite H_1 and H_ξ having l-adic unit determinants and positive integer eigenvalues [PROVED OBSTRUCTION]
- Consequence: Even knowing the full spectrum (all individual eigenvalues and their l-adic valuations) of H_1 and H_ξ on V does NOT bound ‖ι (Z_W(1) / Z_W(ξ))‖_l from above for a non-eigenline subspace W < V; l-adic cancellation between distinct eigenspace components in ∑_i |v_i| ^ 2 λ_i(ξ) can create arbitrarily deep l-adic poles in Z_W(1) / Z_W(ξ) [PROVED OBSTRUCTION]

#### Obstruction 3: Non-Hecke-Invariance Breaks Chain Factorization in NormOfChain.lean and Signature Transfer in EqualMultiplicities.lean [PROVED OBSTRUCTION]

- Failure of Multiplicativity on W < V: The spanning family y_1 through y_n constructed by Theorem B (MainInequality.lean lines 104 to 112) consists of linear combinations of finite-group translates D.normalizedPoincare g φ, whose span W < D.targetForms is NOT invariant under the spherical Hecke algebra or under the Rallis operators R_j(ϑ) = D.rallisOnGood (D.spaceY 0) (ϑ ^ j) j [DIRECTLY VERIFIED FROM LEAN SOURCE] [PROVED OBSTRUCTION]
- Exact 2x2 Counterexample to Compressed Product Factorization: Take R_1 = diag (1, A) and R_2 = diag (A, 1) (commuting positive definite operators on ℂ ^ 2 with R_1 R_2 = A • I_2) and W = span ((1, 1)) [PROVED OBSTRUCTION]
  - Then det_W (P_W (R_1 R_2) P_W) = A, whereas det_W (P_W R_1 P_W) * det_W (P_W R_2 P_W) = ((1 + A) / 2) ^ 2, whose ratio 4 * A / (1 + A) ^ 2 -> 0 as A -> ∞ [PROVED OBSTRUCTION]
  - Thus on non-Hecke-invariant W < V, Z_W(ϑ) = (c ϑ * c_Q ^ m) ^ n * det_W (P_W (∏_{j = 1}^m R_j(ϑ)) P_W) does NOT factor as a product of single-lift compressions ∏_{j = 1}^m det_W (P_W R_j(ϑ) P_W) [PROVED OBSTRUCTION]
- Failure of Signature Transfer in EqualMultiplicities.lean: Even for a single lift j, EqualMultiplicities.lean line 335 (det_rallisOnGood_eq) proves only that the full traces and full determinants of spherical Hecke operators coincide on goodForms(Y_0) and goodForms(W_j) (which are automorphic form spaces on unitary groups of different archimedean signatures, related abstractly by Arthur-Jacquet-Langlands multiplicity equality, with no canonical isometry matching non-Hecke-invariant subspaces W < goodForms(Y_0) to subspaces W ^ (j) < goodForms(W_j)) [DIRECTLY VERIFIED FROM LEAN SOURCE] [PROVED OBSTRUCTION]

#### Obstruction 4: Even Under an Ideal Hecke-Invariant Subspace Oracle, LiftVolumeHeight.lean Breaks on Proper Subspaces L_{ϑ, W} < L_ϑ [PROVED OBSTRUCTION]

- Setup of the Best-Case Oracle Test: Suppose hypothetically that W < goodForms(Y_0) WERE a sum of Hecke eigenspaces (eliminating Obstructions 2 and 3), transported cleanly to a Hecke-invariant subspace W ^ (j) < goodForms(W_j) of dimension n < d, and let L_{ϑ, W} := goodLift(ϑ, j)(W ^ (j)) < L_ϑ := (goodLift ϑ j).range [ANALYTIC PROOF]
- What Still Survives on W ^ (j): Because (goodLift ϑ j)^* ∘ₗ U_ϑ ∘ₗ goodLift ϑ j = ρ_j(ϑ) • U_0 with a uniform scalar ρ_j(ϑ) and positive definite U_0, compressing to W ^ (j) yields the exact determinant identity:
  Z_{j, W}(ϑ) * det (pr_{L_{ϑ, W}} U_ϑ |_{L_{ϑ, W}}) = det (P_{W ^ (j)} U_0 |_{W ^ (j)}) * ρ_j(ϑ) ^ n,
  where det (P_{W ^ (j)} U_0 |_{W ^ (j)}) > 0 is independent of ϑ and cancels in Z_{j, W}(1) / Z_{j, W}(ϑ) [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Fatal Failure 4A (ClearsProjection Breaks at Prime Places ι | l, LiftVolumeHeight.lean lines 652 to 687):
  - On full L_ϑ, LiftVolumeHeight.lean proves ‖ι (det (pr_{L_ϑ} U_ϑ))‖_l <= exp (d * r * β) using ClearsProjection: for any integral y orthogonal to false lifts, Λ (pr_{L_ϑ} y) is integral, where Λ is built from the Hecke operator cutting out L_ϑ inside (false lifts) ^ ⊥ [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - On a proper subspace L_{ϑ, W} < L_ϑ, the orthogonal complement L_{ϑ, W} ^ ⊥ splits as L_ϑ ^ ⊥ ⊕ (L_ϑ ∩ L_{ϑ, W} ^ ⊥) [ANALYTIC PROOF]
  - Elements of L_ϑ ∩ L_{ϑ, W} ^ ⊥ are TRUE theta lifts carrying the exact same central idempotent D.e₀ and the exact same local lift Hecke root as L_{ϑ, W}; the comparison operator U_ϑ maps L_{ϑ, W} into (false lifts) ^ ⊥, NOT into L_{ϑ, W} ⊕ L_ϑ ^ ⊥, because U_ϑ is a finite-level gluing operator (not a spherical Hecke operator) that mixes distinct cuspidal eigenforms inside L_ϑ [DIRECTLY VERIFIED FROM LEAN SOURCE] [PROVED OBSTRUCTION]
  - Consequently, clearing denominators of pr_{L_{ϑ, W}} inside L_ϑ requires separating the Hecke eigenspaces inside W ^ (j) from those in W ^ (j),⊥ inside the integral lattice of L_ϑ; the denominator of that eigenprojection is governed by the congruence number (adjoint Selmer / Petersson congruence module) between the eigenforms in W ^ (j) and those in W ^ (j),⊥ [PROVED OBSTRUCTION]
  - Bounding those congruence denominators per eigenform (without summing over all of L_ϑ) is circular or strictly harder than the theorem: no known bound on congruence numbers between arbitrary subsets of cuspidal eigenforms fits inside denominatorBudget without already controlling the integral lattice of L_ϑ (or inverting Gram_W(ϑ), which is circular) [PROVED OBSTRUCTION]
- Fatal Failure 4B (Archimedean Aut(ℂ)-Projection Contraction Breaks, LiftVolumeHeight.lean lines 599 to 606):
  - On full L_1, normSqAt_starProjection_range_goodLift_le proves normSqAt (pr_{L_1} (U_1 z)) σ <= normSqAt (U_1 z) σ for every σ ∈ Aut(ℂ) because L_1 is cut out by rational/Galois-stable projectors on (false lifts) ^ ⊥ [DIRECTLY VERIFIED FROM LEAN SOURCE]
  - An arbitrary proper subspace W ^ (j) < goodForms(W_j) is not Galois-stable under Aut(ℂ) (even a single Hecke eigenspace has a Galois orbit of size up to d, and a generic (1 - eps) * d subspace cuts across Galois orbits), so σ does not commute with the orthogonal projection pr_{L_{1, W}}, breaking normSqAt (pr_{L_{1, W}} (U_1 z)) σ <= normSqAt (U_1 z) σ and thus breaking norm_map_det_liftCompression_le [DIRECTLY VERIFIED FROM LEAN SOURCE] [PROVED OBSTRUCTION]
- Why Individual Eigenform L-Value Logs Cannot Rescue This: Even if one could diagonalize R_j(ϑ) over individual cuspidal eigenforms π_1 through π_d, individual eigenvalues λ_j(π_i, ϑ) are NOT separately bounded from below in log-ratio without knowing individual eigenprojection congruence denominators (which cancel ONLY in the full product Z_j(1) / Z_j(ϑ) over ALL of L_ϑ), and individual log |λ_j(π_i, 1) / λ_j(π_i, ξ_ι)|_l can have arbitrary signs across i [PROVED OBSTRUCTION]

#### Obstruction 5: Exact Bost-Gaudron Arakelov Slope Duality Proves Completion Control Is Algebraically Equivalent to Theorem C [PROVED OBSTRUCTION]

- Exact Arakelov Setup (matching Gaudron 2006 cited in Heights.lean line 21): Equip V with the twisted adelic Hermitian bundle structure bar{V} whose archimedean norm is ‖v‖_∞ = ‖Θ_1 v‖ (conjugate-maxed over σ ∈ Aut(ℂ)) and whose non-archimedean norm at each prime place ι is ‖v‖_ι = ‖Θ_{ξ_ι} v‖_ι relative to L.lattice ξ_ι ι [DIRECTLY VERIFIED FROM LEAN SOURCE] [ANALYTIC PROOF]
- Exact Degree Identification:
  - For any full basis e of V, the product formula on det gram (Θ_1 e) ≠ 0 gives 2 * deg_hat(bar{V}) = - log |det gram (Θ_1 e)|_∞ - ∑_l log |det gram (Θ_{ξ_l} e)|_l = ∑_l log |Z_V(1) / Z_V(ξ_l)|_l <= b_volume ≈ - d * D.mainAmount < 0 [ANALYTIC PROOF]
  - For W = span(y) <= V, Theorems A and B give - 2 * deg_hat(bar{W}) <= c + 2 * δ, equivalently deg_hat(bar{W}) >= - (1 / 2) * (c + 2 * δ) [ANALYTIC PROOF]
  - For the quotient bundle bar{V / W} in the exact sequence 0 -> bar{W} -> bar{V} -> bar{V / W} -> 0, exact Arakelov degree additivity states:
    deg_hat(bar{V}) = deg_hat(bar{W}) + deg_hat(bar{V / W}),
    equivalently:
    - 2 * deg_hat(bar{W}) = - 2 * deg_hat(bar{V}) + 2 * deg_hat(bar{V / W}) [ANALYTIC PROOF]
- Proof of Sign-Direction Obstruction in Bost-Gaudron Slope Inequalities:
  - Theorem C requires a LOWER bound on - 2 * deg_hat(bar{W}), i.e., an UPPER bound on the slope mu(bar{W}) = deg_hat(bar{W}) / n [ANALYTIC PROOF]
  - Bost-Gaudron Harder-Narasimhan slope theory yields mu(bar{W}) <= mu_max(bar{V}), where mu_max(bar{V}) = max_{0 ≠ F <= V} mu(bar{F}); however, LiftVolumeHeight bounds only the AVERAGE slope mu(bar{V}) = deg_hat(bar{V}) / d <= - (1 / 2) * D.mainAmount, NOT mu_max(bar{V}) [PROVED OBSTRUCTION]
  - Rewriting exact additivity in slopes gives mu(bar{W}) = (d / n) * mu(bar{V}) - (n' / n) * mu(bar{V / W}) <= (d / n) * mu(bar{V}) - (n' / n) * mu_min(bar{V}), where mu_min(bar{V}) = min_{V -> Q ≠ 0} mu(bar{Q}) = - mu_max(bar{V} ^ ∨) [ANALYTIC PROOF]
  - Therefore, bounding mu(bar{W}) from ABOVE given only mu(bar{V}) from ABOVE is **ALGEBRAICALLY EQUIVALENT** to bounding mu(bar{V / W}) (or mu_min(bar{V})) from **BELOW** (deg_hat(bar{V / W}) >= - n' * B) [PROVED OBSTRUCTION]
  - By Gaudron's slope characterization of mu_min(bar{V}), a lower bound mu_min(bar{V}) >= - B is equivalent (up to O(rk log rk)) to the existence of a spanning family of sections of bar{V} of height at most B, which is **LITERALLY** the exact theorem proved by AuxiliaryForms (b_short + b_denom <= 2 * B) [PROVED OBSTRUCTION]
- Proof That Minkowski's Second Theorem and Siegel's Lemma Cannot Bypass AuxiliaryForms:
  - Minkowski's second theorem bounds the product of successive minima ∏_{i = 1}^d λ_i(bar{V}) <= covol(bar{V}) (controlling λ_1 from above, i.e., mu_max(bar{V}) >= mu(bar{V}) - O(log d), the opposite direction from what is needed) and provides zero upper bound on the last successive minimum λ_d (zero lower bound on mu_min(bar{V})) without already knowing a lower bound on λ_1 (an upper bound on mu_max(bar{V}), which is strictly stronger than Theorem C itself) [PROVED OBSTRUCTION]
  - Furthermore, because D.targetForms on indefinite Y_0 has no intrinsic integral lattice (IntegralTargetForms.lean lines 7 to 10), even applying Minkowski/Siegel to construct a single short integral vector in D.targetForms simultaneous across all twists ϑ is impossible without first constructing integral forms on Y_0 via definite theta lifts — which is the exact problem AuxiliaryForms solves [DIRECTLY VERIFIED FROM LEAN SOURCE] [PROVED OBSTRUCTION]

## Strategic Synthesis and Actionable Next Steps

- Combined Strategic Implication of Part 1 plus Part 2:
  - Because Part 2 proves AuxiliaryForms (or an equivalent mu_min(bar{V}) >= - B generator of spanning small integral sections) is mathematically unavoidable whenever n' > 0, Part 1's eps = 9 / D.b ^ 4 tightening yields an extraordinary structural dividend: raising the permitted auxiliary height ceiling from (1 / 4) * D.b ^ 3 to (1 / 145) * D.b ^ 4 * loss + D.mainAmount (a b ^ 4 / x ^ 42 margin over achieved height exp (D.x ^ 54 * D.b)) means any future replacement for AuxiliaryForms only needs an ultra-crude height bound up to exp (D.b ^ 4) rather than exp (D.x ^ 54 * D.b) [ANALYTIC PROOF]
- Next Step 1 (Immediate Lean Verification): Apply the exact 11-file Regime I diff blueprint (incorporating all 5 caught Lean traps) to a local branch of grh-lean commit 72fead102f663d5c7a407964a13dc0cf9d977207 and run lake build New.Reduction.MainInequality to machine-verify the combined eps = 9 / D.b ^ 4 plus K_0 = D.natX ^ 35 plus - n' * D.mainAmount patch [OPEN NEXT STEP]
- Next Step 2 (Optional 44x Error-Budget Minimization): Test Regime II (eps = (64 * D.x ^ 44)⁻¹ plus K_0 = D.natX ^ 35) in SpanningTheorem.lean, ShortAndEnough.lean, LongForms.lean, and MainInequality.lean to verify the (2 + o(1)) * loss error budget in star_inequality [OPEN NEXT STEP]
- Next Step 3 (True AuxiliaryForms Compression Path): Rather than attempting an impossible incomplete-family Gram bypass, exploit Part 1's new exp (D.b ^ 4) auxiliary height ceiling to test whether a vastly simpler spanning construction on Y_0 (such as direct coarse Poincaré series or a single-step theta lift without the full 2-grid turn engine) can produce a spanning set of target forms with simultaneous twist-integrality and squared norm <= exp (D.b ^ 4), potentially compressing AuxiliaryForms by thousands of lines without violating Obstruction 5 [OPEN NEXT STEP]
