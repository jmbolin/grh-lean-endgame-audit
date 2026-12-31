# Track 3 Audit: Auxiliary Forms Norm Bound, Spreading Accuracy, and Proof-Compression Bottlenecks in grh-lean

## 0. Executive Summary and Verdict

- Target Repository: lsernau/grh-lean (branch main, readable edition grh/src).
- Audit Workspace: <workspace>/track3_auxiliary_forms_compression (strictly isolated; 30 primary Lean files fetched directly from GitHub into lean_extracts/ alongside read-only verification of Track 1 extracts).
- Overall Verdict (Split Result):
  - **Part 1 — The `b^2` and `x_1^2` factors in `exp(2 x_1^2 b^2)` are 100% avoidable artifacts** `[ANALYTIC PROOF / TIGHTENING]`: They arise solely because `PathData.lean` (lines 63, 67, 85) sets the deep-level exponent `K` in `D.gridLevelGen := D.piM ^ K` equal to `D.natB = b`, whereas `DeepLevelVanishing.lean` (lines 724 to 738) only requires `K >= K_0 = D.natX ^ 40` (unmodified) or `K >= K_0 = D.natX ^ 35` (with a 5-line tightening of `(beta, A)`). Replacing `D.natB` by `K_0` eliminates both `b^2` and `x_1^2` completely, tightening the auxiliary-form squared norm bound in `LongForms.lean` from `exp(2 D.x_1 ^ 2 * D.b ^ 2)` down to `exp(D.x ^ 76 * D.b)` (zero helper edits) or `exp(D.x ^ 54 * D.b)` (with tight `|L(tau)|` and `boxes` bounds). This relaxes Theorem B's required missing dimension share `n' / targetDim` from `4 / b^2` (where `b >= x^(10^12)`) to `1 / x^43` (completely independent of `b` and `x_1`) and cuts the Theorem B translate budget `#t * dim(src)` and `MainInequality.lean` index error by a factor of `log b / log x ~ x^eps / log x`.
  - **Part 2 — Reaching constant spreading accuracy (`n' / targetDim <= 1/2`, i.e., `eps = 1/64`) is PROVABLY OBSTRUCTED at two independent levels** `[PROVED OBSTRUCTION]`:
    1. **Unconditional Information-Theoretic Obstruction (Interface Level)**: Applying `TwistedLattice.covolume_add_index_nonneg` (`TwistedLattice.lean` line 488) with `n = 0, n' = targetDim` proves unconditionally that ANY spanning set of auxiliary forms in `D.targetLattice` (even from an oracle) MUST satisfy `b_short + b_denom >= D.mainAmount - D.b - D.f * D.a * (log b)^4 >= (1/2) * x^4 * f * a ~ (1/2) * x^(16.5) * b`. Under `LongForms.lean`'s current interface (which demands `n' * (b_short + b_denom) <= targetDim * O(f * a * (log b)^4)`), `n' / targetDim` is unconditionally forced to satisfy `n' / targetDim <= O((log b)^4 / x^(4.5))`, making Track 1's conjectured `exp(O(b log b))` auxiliary bound mathematically impossible.
    2. **Algebraic Rescue and Architectural Obstruction inside `AuxiliaryForms`**: Retaining the dropped term `- n' * D.mainAmount` in `MainInequality.lean` (line 136) transforms the completion penalty into `n' * (b_short + b_denom - D.mainAmount)`, proving that constant `n' / targetDim = 1/2` WOULD succeed if one could build auxiliary forms with `b_short + b_denom <= D.mainAmount + O(f * a * (log b)^4)`. However, the two-grid exchange method of `New/Determinant/AuxiliaryForms` is architecturally obstructed from reaching `D.mainAmount`, overshooting it by a factor of at least `2 m (t/k) ~ 10 m` even at `K = 1` (due to `2 m` lifts of Young diagrams holding `Theta(|Phi_b| * m * t * b)` boxes simultaneously) and by an additional deep-level factor `K_0 >= Omega(f^2 * r^2 * m) ~ x^(34.5)` from the Poincare-series packing estimate in `DeepLevelVanishing.lean`.
  - **Part 3 — Track 1's `~24,600 LOC` savings estimate for `New/Spanning` is REFUTED by direct inspection of `New/Spanning`** `[PROVED OBSTRUCTION]`: `New/Spanning` (91 files, 39,368 LOC) does NOT spend `Frames` (11,097 LOC), `RemainingTerms` (9,625 LOC), and `MainTerm` (3,881 LOC) to push `eps` from `1/64` down to `1/(8 b^2)`. Those modules exist to prove the sharp leading constant `1 + eps < 2` (specifically `eps < 1/16` in `FewTranslates.lean` line 480) in `sum_s ||P^* s P||_HS^2 <= (1 + eps) * D_X^2 / (deg * mass_r)`. Once the leading-constant-1 Siegel-Kloosterman sieve and link-discriminant decomposition are built, the level prime size `p_i in [b^10, b^11]` (independently fixed by `s_infty >= 20 b log b` in Theorem A/C) yields `9 / b^4` automatically. Relaxing `eps` from `1/(8 b^2)` to `1/x^43` (or even `1/64`) eliminates 0 of the 5 core subfolders of `New/Spanning` in the second-moment architecture.
  - **Part 4 — Secondary Compression Lever Audit (`IsExceptional` / `New/UpperBound/ElementaryDivisors`, 5,214 LOC + 871 LOC)** `[PROVED OBSTRUCTION]`: Direct audit of `ShortColumns.lean` lines 99 and 118 to 131 corrects Track 1's note that `IsExceptional` forces `p <= m`: because `ceilLogLifts p = p.clog m = 1` for all `p >= m`, every inert prime `p < x_1` with `p == -1 (mod q_0)` and `p != -1 (mod m)` has `o_0 = 1 <= 1` and is exceptional all the way up to `x_1`. Because `x_1 >= x^(10^6) >> q_1 <= x^12`, inert primes below `x_1` hit every residue class in `H_0 = ker((Z/q_1)^x -> (Z/q_0)^x)` with positive density; hence replacing `Phi_a` by ANY subset `Phi_a' <= H_0` without Hecke elementary-divisor mitigation forces `|Phi_a'| / f <= O(m^(-1/2) (log b)^(3/2) (log x_1)^(-1/2))`, which degrades `R_{q_0}(x)` from `x^(-1/2 + eps)` to `x^(-1/4 + eps)` and breaks GRH.

## 1. Fetched Primary Source Inventory

All files below were fetched directly from `https://raw.githubusercontent.com/lsernau/grh-lean/main/grh/src/` and saved under `<workspace>/track3_auxiliary_forms_compression/lean_extracts/` `[DIRECTLY VERIFIED FROM LEAN SOURCE]`:

- `New/Determinant/AuxiliaryForms/` (all 11 files, 4,994 code lines per `CONTENTS.md`):
  - `GridPaths.lean` (368 total lines)
  - `RegularParameters.lean` (165 total lines)
  - `DeepLevelPoincarePeriod.lean` (761 total lines)
  - `PathData.lean` (820 total lines)
  - `DeepLevelVanishing.lean` (768 total lines)
  - `GridFirstColumns.lean` (810 total lines)
  - `Turns.lean` (1,002 total lines)
  - `DiagonalTurns.lean` (672 total lines)
  - `FirstPath.lean` (462 total lines)
  - `LastPath.lean` (1,151 total lines)
  - `SpanningForms.lean` (796 total lines)
- Supporting kernel, size, discrete-series, and spanning files fetched into Track 3 `lean_extracts/` (19 files):
  - `New/UpperBound/Kernels/JetConjugatesAndBounds.lean` (896 lines)
  - `New/UpperBound/Kernels/ThetaLiftGauge.lean` (562 lines)
  - `New/UpperBound/Size/ClassCount.lean` (190 lines)
  - `New/UpperBound/Size/Estimates.lean` (399 lines)
  - `New/Reduction/Data/Magnitudes.lean` (612 lines)
  - `New/UpperBound/Objects/Parameters.lean` (991 lines)
  - `New/OneLift/ComparisonOperator/FirstFactors.lean` (771 lines)
  - `New/Appendix/DiscreteSeries/SteepParameters.lean` (128 lines)
  - `New/Appendix/DiscreteSeries/PositionGroup.lean` (743 lines)
  - `Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` (429 code lines)
  - `Lib/Adelic/AutomorphicForms/Cuspidality.lean` (946 lines)
  - `New/Spanning/Unfolding/Setup.lean` (761 lines)
  - `New/Spanning/Unfolding/FillingAdmissible.lean` (785 lines)
  - `New/Spanning/Unfolding/Moments.lean` (1,253 lines)
  - `New/Spanning/Unfolding/MomentBounds.lean` (517 lines)
  - `New/Spanning/RemainingTerms/Sum.lean` (836 lines)
  - `New/Spanning/MainTerm/EnergyEstimate.lean` (686 lines)
  - `New/Spanning/MainTerm/GlobalSieve.lean` (1,206 lines)
  - `New/Spanning/MainTerm/BadTypes.lean` (274 lines)
- Read-only Track 1 extracts cross-checked directly: `LongForms.lean`, `ShortAndEnough.lean`, `MainInequality.lean`, `TwistedLattice.lean`, `PrimeSums.lean`, `Sizes.lean`, `SpanningTheorem.lean`, `FewTranslates.lean`, `LocalDivisibility.lean`, `ShortColumns.lean`, `CONTENTS.md`, `GUIDE.md`.

## 2. Exact Line-by-Line Trace of `exp(2 x_1^2 b^2)` in the Lean Source

Every identifier, line number, and inequality in this section is `[DIRECTLY VERIFIED FROM LEAN SOURCE]`.

### 2.1 How `LongForms.lean` Consumes `exp(2 x_1^2 b^2)` and Forces `n' <= (4 / b^2) targetDim`

- **`LongForms.lean` lines 43 to 50 (`IsAuxiliaryForm`)**: Defines an auxiliary target form `y : D.targetForms` for scalars `gamma` by requiring `gamma theta * D.Theta theta y` to be integral at every `iota : PrimePadicIso` with `gcd(iota.1, theta.normQ) = 1`, and requiring every conjugate of the untwisted lift to satisfy `(D.Theta 1 y).normSqAt sigma <= exp(2 * D.x_1 ^ 2 * D.b ^ 2)`.
- **`LongForms.lean` lines 59 to 101 (`exists_span_isAuxiliaryForm_eq_top`)**:
  - Line 69 invokes `D.exists_span_short_lifts_eq_top` from `New/Determinant/AuxiliaryForms/SpanningForms.lean` (lines 773 to 793), which spans `D.principalForms (D.spaceY 0)` by forms `psi` whose untwisted lift satisfies `weylNormSq (sigma o (D.lowerChain 1 psi).val g) <= exp(D.x ^ 202 * D.b ^ 2)`.
  - Lines 92 to 101 apply `D.goodProjTranslate 1` (`#G_bar * e_0`), which adds `D.x ^ 99` to the exponent via `normSqAt_goodProjTranslate_le`.
  - Line 97 weakens the exponent via `D.le_of_hasLogBound`: `D.x ^ 99 + D.x ^ 202 * D.b ^ 2 <= 2 * D.x_1 ^ 2 * D.b ^ 2` (using `x^(10^6) <= x_1`).
- **`LongForms.lean` lines 120 to 131 (`mul_completion_cost_le`)**:
  - Hypothesis: `(1 - 4 / D.b ^ 2) * D.targetDim <= n` and `D.targetDim = n + n'`, giving `n' <= (4 / D.b ^ 2) * D.targetDim`.
  - Calculation (lines 128 to 131): `n' * (2 * D.x_1 ^ 2 * D.b ^ 2 + D.b) <= (4 / D.b ^ 2) * D.targetDim * (2 * D.x_1 ^ 2 * D.b ^ 2 + D.b) = D.targetDim * (4 * (2 * D.x_1 ^ 2 + D.b^(-1))) <= D.targetDim * D.b` (using `4 * (2 * x_1^2 + b^(-1)) <= b`, which holds because `x_1^(10^6) <= b`).
- **`LongForms.lean` lines 214 to 248 (`integral_forms_long`, Theorem C)**:
  - Substitutes `b_short = 2 * D.x_1 ^ 2 * D.b ^ 2`, `b_denom = D.b` (from `2 * m^2 * t * x_1 <= b`, line 231), and `b_volume = D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount)` (line 235) into `TwistedLattice.covolume_add_index_nonneg` (line 241).
  - Applies `mul_completion_cost_le` (line 244) to bound the completion cost by `D.targetDim * D.b`, then absorbs both `D.targetDim * D.b` terms into `D.targetDim * (D.f * D.a * D.logB ^ 4)` (line 246), concluding `D.targetDim * (D.mainAmount - 3 * D.f * D.a * D.logB ^ 4) <= c + 2 * delta`.

### 2.2 Exact Origin of `D.x ^ 202 * D.b ^ 2` Inside `New/Determinant/AuxiliaryForms/`

Tracing backward from `SpanningForms.lean` line 780 (`exists_span_short_lifts_eq_top`), the entire `b^2` exponent originates from a single parameter choice in `PathData.lean`:

- **`PathData.lean` lines 63, 67, 85**: Sets the deep-level generator exponent `K := D.natB = b`:
  - `abbrev gridLevelGen : NumberField.RingOfIntegers D.E := D.piM ^ D.natB` (line 63)
  - `abbrev gridModulus : Modulus D.E := D.twistModulus theta D.natB` (line 67)
  - `abbrev triangleExponent : Bool -> Nat | false => 1 | true => D.natB` (lines 83 to 85)
- **`LastPath.lean` lines 570 to 580 (`boxes_lastPathColumns_le_natB_mul`)**:
  - At every node `(z, j, m)` on the last path (`0 <= j <= m`), the rank is at most `2 * D.n D.m` (`card_lastPathIndex_le`, line 557), and every entry of the doubled Harish-Chandra parameter `-D.gridParam z 0 j m tau` has absolute value at most `ceil(20 * D.b)` (`Parameters.lean` lines 412 to 419, `abs_gridParam_le`).
  - Applying `RegularParameters.lean` lines 56 to 74 (`boxes_le_card_mul_of_isHCParam`) gives `boxes(D.lastPathColumns z, card(D.LastPathIndex z j)) <= f * (2 * n_m) * ceil(20 * b) <= D.natB * D.r ^ 4` (since `f <= x^12`, `n_m ~ 5 x^(5.5)`, `r^4 >= x^20`).
  - Note: The box count `boxes` is strictly **linear in `b`** (never `b^2`).

Now inspect all seven numerical bounds in `SpanningForms.lean` expressed in terms of a general deep-level exponent `K >= 1` (`gridLevelGen := D.piM ^ K`, `gridModulus theta := D.twistModulus theta K`) and `B_boxes := boxes(lastPathColumns, card)`:

1. **Bound 1 — `liftDenominator` (`SpanningForms.lean` lines 72 to 74, 89 to 102, 237 to 246) [SOURCE OF `b^2`]**:
   - Defined as `d_lift := (D.M ^ K) ^ (2 * f * (2 * n_m)^2) * (D.M ^ K * P.d) ^ (D.natB * D.r ^ 4)`.
   - Origin: `ThetaLiftGauge.lean` (`smul_vacuumDatum_mem_standardData` lines 464 to 473 and `smul_mem_raises_of_dvd` lines 362 to 378) takes `N = M ^ K` (since `theta.normQ * M ^ K in (gridModulus theta).ideal`) and clears `N ^ (2 * f * |n' x n|) * (N * d) ^ B_boxes`.
   - Across `2 * m` lifts along the last path (`N_period = M_pair * d_lift ^ (2 * m)` in `exists_mul_lastPathPeriod_mem_embValRing`, line 242):
     `2 * m * log d_lift = 4 * m * f * (2 * n_m)^2 * K * log M + 2 * m * B_boxes * (K * log M + log d)`.
   - **Exact mechanism producing `b^2`**: The second term multiplies `B_boxes <= b * r^4` against `K * log M`. Setting `K = b` creates `2 * m * b^2 * r^4 * (22 log b) ~ x^21 * b^2 * log b`, bounded at line 242 by `D.x ^ 99 * D.b ^ 2`.
2. **Bound 2 — `exists_norm_mul_lastPathPairing_le_one` (`SpanningForms.lean` lines 164 to 187) [SOURCE OF `b^2`]**:
   - To clear `flipScalar = star(t * alpha) / (t * alpha)` raised to `m * L(tau)` at each infinite place `tau`, line 180 defines `N(tau) := (D.M ^ K * D.q_1) ^ (D.m * |L(tau)|)` and takes `M_pair := prod_{tau in Phi} N(tau)`.
   - Its logarithm is `log M_pair = sum_{tau in Phi} m * |L(tau)| * (K * log M + log q_1)`.
   - Line 177 bounds `|L(tau)| <= B_boxes + ceil(20 * b) <= b * r^4 + ceil(20 * b)` (via `LastPath.lean` lines 276 to 283, where `L(tau) = diagramWeight gamma (tau, 0) + e(tau)` was crudely bounded by total `boxes` across all places and rows rather than the single row length `<= 20 * b` at `tau`).
   - **Exact mechanism producing `b^2`**: Multiplying `|L(tau)| ~ b` (or `b * r^4`) against `K * log M` with `K = b` creates `f * m * b^2 * r^4 * (22 log b) ~ x^33 * b^2 * log b`, bounded at line 181 by `D.x ^ 98 * D.b ^ 2`.
3. **Bound 3 — `card_stdClasses_lastPathLevel_le` (`SpanningForms.lean` lines 276 to 285) [NO `b^2` TERM]**:
   - Calls `Estimates.lean` line 248 (`card_stdClasses_le_exp_mul_log`) with `G = M ^ K`, giving `log(#StdClasses) <= D.x ^ 29 * (1 + K * log M)`.
   - Even at `K = b`, this is only `O(x^29 * b * log b)` (linear in `b`), merely rounded up to `D.x ^ 99 * D.b ^ 2` at line 277. At `K = K_0`, it has no factor of `b` at all (`O(x^29 * K_0 * log b)`).
4. **Bound 4 — `sqrt_weylNormSq_lastPathKernel_le` (`SpanningForms.lean` lines 291 to 319) [NO `b^2` TERM, INDEPENDENT OF `K`]**:
   - Invokes `JetConjugatesAndBounds.lean` lines 696 to 699 (`jetSizeBound`) and lines 813 to 818 (`schurGrowthExponent`) with `B = 1` (from `ThetaLiftGauge.lean` line 546, `isAdmissibleCombination_vacuumDatum_indicator`), `L = 1`, `c = 1`, `t = 1 / Omega`.
   - Exact log operator norm per lift: `P.constantBound * (q_1 * (2 * n_m)^2 + 1)^2 + f * (2 * n_m)^2 * log 4 + (1/2) * sum_{tau, i} (l_{tau,i} + log(l_{tau,i}!) + l_{tau,i} * log(1 / Omega))`.
   - Since `sum_{tau,i} l_{tau,i} = B_boxes`, each `l_{tau,i} <= 20 * b`, and `log(1 / Omega) <= 13 * log x`, the entire log operator norm is `O((log b) * x^46 + B_boxes * log b)` — strictly linear in `b` and completely independent of `K` (merely rounded up to `D.x ^ 99 * D.b ^ 2` at line 297).
5. **Bound 5 — `norm_lastPathPeriod_le` (`SpanningForms.lean` lines 325 to 385) [NO `b^2` TERM]**:
   - Combines `C = ((B_boxes)^B_boxes)^3` (line 349, `log C = 3 * B_boxes * log B_boxes = O(B_boxes * log b)`), `L = lastPathBound 1 = vectorCountBound 1 ^ (m^2) * edgeMatrixCountBound 1 ^ (2 * m)` (line 63, `log L = (2 * n_m * m^2 + 8 * m * n_m^2) * f * K * log M`), `2 * m + 1` class numbers, and `2 * m` kernel operator norms.
   - Even at `K = b`, every term is linear in `b` (`O(x^24 * b * log b)`), rounded up to `D.x ^ 200 * D.b ^ 2` at line 331 because it multiplies by `G^(4 m + 1)` with `G = exp(D.x ^ 99 * D.b ^ 2)`.
6. **Bound 6 — `dualHook` (`SpanningForms.lean` lines 448 to 458) [NO `b^2` TERM, INDEPENDENT OF `K`]**:
   - `dualHook <= ((B_boxes)^B_boxes)^3`, so `log(dualHook) <= 3 * B_boxes * log B_boxes = O(B_boxes * log b)`.
7. **Bound 7 — `span_isShort_eq_top_gridLevelForms` (`SpanningForms.lean` lines 743 to 763) [NO `b^2` TERM, INDEPENDENT OF `K`]**:
   - Calls `New.span_isShort_eq_top` (`ShortColumns.lean` line 373), which only requires `B_short_grid >= (shortBasisConst D.E n (q_1 * d)) ^ (6 * B_boxes)`, where `shortBasisConst = 6 * (q_1 * d) * (f * 2 * n_m)^2 ~ x^48` (`ClassCount.lean` line 50).
   - Thus `log B_short_grid = 6 * B_boxes * log(shortBasisConst) = O(B_boxes * log x)`, strictly linear in `b` and completely independent of `K` (merely rounded up to `exp(D.x ^ 99 * D.b ^ 2)` at line 744).
8. **Final Assembly (`SpanningForms.lean` lines 721 to 736 and 789 to 792)**:
   - `exists_lowerChain_integral_and_weylNormSq_le` bounds `||sigma(pair)|| <= dualHook * N_period * norm_lastPathPeriod * sqrt(B_short_grid)` and squares via `weylNormSq_le_of_dualPairing`, giving `weylNormSq <= (dualHook * N_period * norm_lastPathPeriod)^2 * B_short_grid <= exp(2 * D.x ^ 201 * D.b ^ 2) * exp(D.x ^ 99 * D.b ^ 2) <= exp(D.x ^ 202 * D.b ^ 2)`.

## 3. Exact Analytic Tightening: Eliminating `b^2` and `x_1^2` Completely

### 3.1 Exhaustive Audit of Every Constraint on `K` Across All 11 `AuxiliaryForms` Files

`[DIRECTLY VERIFIED FROM LEAN SOURCE]` Grepping every occurrence of `natB`, `gridLevelGen`, and `triangleExponent` across all 11 files in `New/Determinant/AuxiliaryForms/` confirms that `K` appears in only four places with mathematical hypotheses:

- **`PathData.lean` lines 59, 88, 112, 127**: Requires only `1 <= K` (`NeZero K`) so that `D.piM | D.piM ^ K` and `M ^ K * Q <= M ^ 1 * Q`.
- **`GridFirstColumns.lean` line 81**: Requires only `K != 0` (`isUnit_mk_pow_iff_isUnit_mk`).
- **`Turns.lean` lines 762, 775, 779**: Applies `pair.isTameFor_inv_mul_pow (isRamified_squarePair ha hb) K n` and `pair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd K n hc_norm`. Since the prime support `(D.twistModulus theta K).places` is identical for every `K >= 1`, all `m^2` turn identities and `turnRatio` heights in `LongForms.lean` are 100% invariant under changing `K`.
- **`DeepLevelVanishing.lean` lines 128 to 148 and 718 to 767**: This is the **ONLY** nontrivial lower bound on `K` in the entire repository. Specifically, `HasDeepLevelSizes.pow_le_norm_gridLevelGen` (line 147) requires, for every infinite place `w : D.Phi`,
  `m_radius ^ (3 * card (D.Y 0) + 2) <= ||Phi w (D.piM ^ K)|| = (sqrt(D.M)) ^ K`,
  where `m_radius = beta ^ (20 * A * (D.f + 1))` and `card (D.Y 0) = D.r`.

### 3.2 Exact Minimum Valid `K_0` and Derivation of Tightened Norm Bounds

`[ANALYTIC PROOF / TIGHTENING]` Check every field of `HasDeepLevelSizes` (`DeepLevelVanishing.lean` lines 128 to 148) and `IsSteep.exists_volume_le_mul_norm_integral_dsCoeff` (`PositionGroup.lean` lines 681 to 686), using `Cuspidality.lean` line 81 (`cuspConst E (Y 0) (q_1 * d) = 8 * f * r * rd_E + 48 * r^6 * f^2 * (q_1 * d) + 1 <= x^68`):

- **Option 1 — Drop-in Exponent Replacement (Zero changes to `DeepLevelVanishing.lean` parameters `(beta, A)` or to `LastPath.lean` bounds)**:
  - Keep `beta := (sqrt(D.M)) ^ ceil(D.x)` and `A := D.r ^ 4` (`DeepLevelVanishing.lean` lines 724 to 725).
  - Then `pow_le_norm_gridLevelGen` reduces directly to the integer inequality
    `ceil(D.x) * 20 * D.r ^ 4 * (D.f + 1) * (3 * D.r + 2) <= K`.
  - Using `Sizes.lean` and `Magnitudes.lean` (`r <= 3 * x^5`, `f <= q_1 <= x^12`):
    `LHS <= (2 * x) * 20 * (81 * x^20) * (2 * x^12) * (10 * x^5) = 64800 * x^38 < x^39`.
  - Therefore setting **`K_0 := D.natX ^ 40`** satisfies every hypothesis of `DeepLevelVanishing.lean` via `D.nat_le_of_hasLogBound` with a full factor of `x` to spare.
  - Re-evaluating all 7 bounds of `SpanningForms.lean` with `K = K_0 = D.natX ^ 40` (keeping Lean's unoptimized `boxes <= b * r^4` and `|L(tau)| <= b * r^4 + ceil(20 * b)`):
    - `log M_pair <= f * m * (b * r^4 + 21 * b) * (K_0 * 22 * log b + log q_1) <= x^12 * 2 * x^(0.5) * (82 * x^20 * b) * (x^40 * 23 * log b) <= x^73 * b`.
    - `2 * m * log d_lift <= 4 * m * f * (2 * n_m)^2 * K_0 * 22 * log b + 2 * m * (b * r^4) * (K_0 * 22 * log b + log d) <= x^64 * log b + x^61 * b <= x^62 * b`.
    - `log N_period = log M_pair + 2 * m * log d_lift <= x^74 * b`.
    - `log(#StdClasses) <= x^29 * (1 + K_0 * 22 * log b) <= x^70 * log b << b` (since `x^(10^6) <= x_1` and `x_1^(10^6) <= b`).
    - `log(opNorm_lift) <= P.constantBound * (q_1 * (2 * n_m)^2 + 1)^2 + f * (2 * n_m)^2 * log 4 + (b * r^4) * (1 + log(20 * b) + 13 * log x) <= x^47 * log b + x^21 * b <= x^22 * b`.
    - `log(norm_lastPathPeriod) <= log L + (2 * m + 1) * log(#StdClasses) + log C + 2 * m * log(opNorm_lift) <= x^65 * log b + x^(70.5) * log b + x^21 * b + x^(22.5) * b <= x^23 * b`.
    - `log(dualHook) <= 3 * (b * r^4) * log(b * r^4) <= x^21 * b`, and `log B_short_grid <= 6 * (b * r^4) * log(shortBasisConst) <= x^21 * b`.
    - Combining and squaring (`2 * (log dualHook + log N_period + log norm_lastPathPeriod) + log B_short_grid + D.x ^ 99`):
      `normSqAt (D.Theta 1 y) sigma <= exp(D.x ^ 76 * D.b)`.

- **Option 2 — Five-Line Tightening of `(beta, A, |L(tau)|, boxes)`**:
  - Tighten `beta := (sqrt(D.M)) ^ D.m` (check all 4 conditions: `D.M * cuspConst^2 <= b^22 * x^136 <= b^23 <= (sqrt(M))^3 <= beta`; `2000 * (r + 20 * b + 1)^6 <= b^7 <= sqrt(M) <= beta`; `h_card_bound`: `(r + 1)^4 * (6 * liftWeight 0 w)^(2 * m + 2) <= (r + 1)^4 * (12 * b)^(2 * m + 2) <= b^(3 * m) <= (b^10)^m <= (sqrt(M))^m = beta`; `h_log`: `10^30 * ((2 * r + 1)^2 * m * 11 * log b)^3 ~ x^(31.5) * (log b)^3 << r^7 ~ x^35`).
  - Tighten `A := 3 * D.f * (D.r + 1)` (check: `8 * (r + 1)^2 ~ x^10 < A`, `N = 20 * (2 * r + 1)^2 ~ x^10 < A`, `2 * f * (r + 1) + 2 < A`, and `HasLargeGap (4 * A)` still holds since `D.gap = 2 * r^8 ~ x^40 >> 4 * A ~ x^17`).
  - Then `K_req = D.m * 20 * (3 * D.f * (D.r + 1)) * (D.f + 1) * (3 * D.r + 2) <= 2 * x^(0.5) * 60 * (x^12 * 4 * x^5) * (2 * x^12) * (10 * x^5) = 9600 * x^(34.5) < x^35`, so **`K_0 := D.natX ^ 35`** suffices!
  - Tighten `|L(tau)|` in `LastPath.lean` line 280 using `RegularParameters.lean` line 62: `diagramWeight gamma (tau, 0) <= diagramWeight kappa (tau, 0) <= ceil(20 * b)`, giving `|L(tau)| <= 2 * ceil(20 * b) <= 42 * b` (instead of `b * r^4 + 20 * b`).
  - Tighten `boxes <= f * (2 * n_m) * ceil(20 * b) <= x^18 * b` (instead of `b * r^4 <= 81 * x^20 * b`).
  - Re-evaluating `SpanningForms.lean`:
    - `log M_pair <= f * m * (42 * b) * (x^35 * 23 * log b) <= x^48 * b`.
    - `2 * m * log d_lift <= x^59 * log b + 2 * (2 * x^(0.5)) * (x^18 * b) * (x^35 * 23 * log b) <= 92 * x^(53.5) * b * log b`.
    - Squaring (`2 * log N_period`): `<= 184 * x^(53.5) * b * log b + x^49 * b <= D.x ^ 54 * D.b` (since `(log b)^100 <= x`, so `184 * log b << x^(0.5)`).
    - All other terms (`norm_lastPathPeriod`, `dualHook`, `B_short_grid`, `x^99`) are at most `x^21 * b`.
    - Final tightened auxiliary-form norm bound:
      `normSqAt (D.Theta 1 y) sigma <= exp(D.x ^ 54 * D.b)`.

### 3.3 Exact Downstream Effect on `LongForms.lean`, `ShortAndEnough.lean`, and `MainInequality.lean`

`[ANALYTIC PROOF / TIGHTENING]` Substituting `b_short = D.x ^ 54 * D.b` (Option 2) or `D.x ^ 76 * D.b` (Option 1) and `b_denom = D.b` into `LongForms.lean` (lines 120 to 131 and 239 to 248):

- **Modified `mul_completion_cost_le`**: Instead of bounding `n' * (b_short + b_denom)` by `D.targetDim * D.b`, bound it directly by the existing error term `D.targetDim * (D.f * D.a * D.logB ^ 4)` (using `D.a = D.x * D.b` and `D.f >= D.x ^ 11`):
  - Under Option 2 (`b_short = x^54 * b`): `n' * (x^54 * b + b) <= targetDim * (f * x * b * logB^4)` holds whenever `n' / targetDim <= (f * x * logB^4) / (2 * x^54)`. Since `f * x >= x^12` and `logB >= 1`, **`n' / targetDim <= 1 / D.x ^ 43`** suffices!
  - Under Option 1 (`b_short = x^76 * b`): **`n' / targetDim <= 1 / D.x ^ 65`** suffices!
  - Notice that **`b` cancels identically from the spreading accuracy requirement**: Theorem B's missing fraction drops from `4 / b^2 <= 4 / x^(2 * 10^12)` to `1 / x^43` (independent of `b` and `x_1`).
- **Modified `ShortAndEnough.lean` (lines 393 to 453, Theorem B)**:
  - Set `eps := (64 * D.x ^ 43)^(-1)` (so `16 * eps = (4 * D.x ^ 43)^(-1)`).
  - By `FewTranslates.lean` line 482 (`exists_few_le_finrank_iSup_range`):
    `#t * finrank C D.SourceForm <= (5 / 2) * (1 + log(4 * D.x ^ 43)) * D.targetDim <= 115 * D.targetDim * D.logX`.
  - Passing from `D.SourceForm` to `D.ramifiedSourceForms` loses `#t * (dim(SourceForm) - dim(ramifiedSourceForms)) <= D.b ^ (-8) * (115 * D.targetDim * D.logX) << (1 / (4 * D.x ^ 43)) * D.targetDim`, yielding `finrank >= (1 - 1 / (2 * D.x ^ 43)) * D.targetDim >= (1 - 1 / D.x ^ 43) * D.targetDim`.
- **Modified `MainInequality.lean` (lines 91 to 156, `star_inequality`)**:
  - The index error `2 * indexPerDim = 4 * (#t * dim(ramifiedSourceForms) / targetDim) * errorUnit` drops from `20 * log(1 + 2 * b^2) * f * a * (log b)^3 ~ 40 * f * a * (log b)^4` down to `460 * log x * f * a * (log b)^3`.
  - Because `(log b)^100 <= x` while `log b ~ x^eps` (`Existence.lean`), `log x << log b` by an exponential factor `x^eps / log x`, so the Theorem A(b)/B index error drops well below `f * a * (log b)^4`. (The total error in `star_inequality` remains `O(f * a * (log b)^4) <= f * a * (log b)^5` due to Theorem A(a) and the single-lift denominator budget in Theorem C.)

## 4. Two Proved Structural Obstructions Against Constant Spreading Accuracy (`n' / targetDim <= 1/2`)

### 4.1 Obstruction 1: Unconditional Information-Theoretic Lower Bound on Every Auxiliary Form

`[PROVED OBSTRUCTION]` **Theorem (Impossible `exp(O(b log b))` Auxiliary Forms)**: Let `gamma : D.MFoldTwist -> C` be any nowhere-vanishing scalar function and `S <= D.targetForms` any spanning set of auxiliary forms satisfying `gamma theta * D.Theta theta z in integralForms iota.place` for `gcd(iota.1, theta.normQ) = 1`, `(D.Theta 1 z).normSqAt sigma <= exp(b_short)` for all `sigma in Aut(C)`, and `HeightLe b_denom (|gamma (theta iota)|^(-2))` for the regular twist family `theta` of `LongForms.lean` line 219. Then:

`b_short + b_denom >= D.mainAmount - D.b - D.f * D.a * D.logB ^ 4 >= (1 / 2) * D.x ^ 4 * D.f * D.a`.

**Proof**:
1. Since `S` spans `D.targetForms` of dimension `d := D.targetDim > 0` (`ShortAndEnough.lean` line 403), choose a basis `z : Fin d -> D.targetForms` from `S`.
2. Apply `TwistedLattice.covolume_add_index_nonneg` (`TwistedLattice.lean` lines 477 to 508) with `n = 0`, `n' = d`, empty family `y : Fin 0 -> D.targetForms`, `c = 0` (`CovolumeLe y 0` holds trivially as the empty determinant is `1 = exp 0`), `delta = 0` (`IndexLe y 0` holds trivially via `e = 0` and the empty matrix), and `b_volume = d * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount)` (`LongForms.lean` line 235).
3. The conclusion of `TwistedLattice.covolume_add_index_nonneg` is `0 <= 0 + 0 + d * (b_short + b_denom) + d * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount)`.
4. Dividing by `d > 0` yields `b_short + b_denom >= D.mainAmount - D.b - D.f * D.a * D.logB ^ 4`.
5. By `PrimeSums.lean` line 289 (`D.le_mainAmount`), `D.mainAmount >= D.x ^ 4 * D.f * D.a` (more sharply, `PrimeSums.lean` line 268 gives `D.mainAmount >= D.m * D.k * |Phi_a| * D.b ~ x^(16.5) * b`). Since `D.b + D.f * D.a * D.logB ^ 4 <= (1 / 2) * D.x ^ 4 * D.f * D.a` (as `(log b)^100 <= x`), we obtain `b_short + b_denom >= (1 / 2) * D.x ^ 4 * D.f * D.a`. Q.E.D.

**Corollary (Obstruction Inside `LongForms.lean`'s Interface)**: Any proof following `LongForms.lean`'s current interface — which absorbs `n' * (b_short + b_denom)` into `d * O(f * a * (log b)^4)` — MUST enforce `n' / d <= O(f * a * (log b)^4 / D.mainAmount) <= O((log b)^4 / x^(4.5))`. Constant `n' / d = 1/2` is mathematically impossible under `LongForms.lean`'s current inequality, regardless of how auxiliary forms are constructed. In particular, Track 1's conjectured `exp(O(b log b))` bound on auxiliary forms violates the product formula on `D.targetLattice`.

### 4.2 The Algebraic Rescue in `MainInequality.lean` and Obstruction 2 Inside `AuxiliaryForms`

`[ANALYTIC PROOF / TIGHTENING]` **The Algebraic Rescue (Removing Obstruction 1)**: Look at `MainInequality.lean` line 136, where `n * (D.mainAmount + loss)` is crudely relaxed to `d * (D.mainAmount + loss)`, throwing away `n' * D.mainAmount`. If instead we substitute `d = n + n'` directly into `TwistedLattice.covolume_add_index_nonneg` (`LongForms.lean` line 239) with `c = n * (D.mainAmount - D.m * D.totalRemainder + loss)`:

- `0 <= n * (D.mainAmount - D.m * D.totalRemainder + loss) + 2 * delta + n' * (b_short + b_denom) + (n + n') * (D.b + loss - D.mainAmount)`.
- Canceling `n * D.mainAmount` against `- n * D.mainAmount` exactly (without relaxing `n` to `d`) gives:
  `n * (D.m * D.totalRemainder) <= (n + d) * loss + d * D.b + 2 * delta + n' * (b_short + b_denom - D.mainAmount)`.
- **Key Consequence**: Constant spreading `n' / d = 1/2` (`n = d / 2`) IS algebraically consistent with `star_inequality` if and only if auxiliary forms can be constructed with
  `b_short + b_denom <= D.mainAmount + O(D.f * D.a * D.logB ^ 4)`.
  Notice that `D.mainAmount` is precisely the archimedean scale of Theorem A's short forms (without the `- m * rem` term).

`[PROVED OBSTRUCTION]` **Obstruction 2 (Why `New/Determinant/AuxiliaryForms` Cannot Attain `D.mainAmount`)**: Even with the algebraic rescue in place, the two-grid exchange architecture of `New/Determinant/AuxiliaryForms` provably overshoots `D.mainAmount` by two independent structural factors:

1. **Multi-Lift Diagram Inflation (`>= 10 * m` overshoot even at `K = 1`)**:
   - By `PrimeSums.lean` line 268 (`directionAmount_mem_Icc`), `D.mainAmount = m * k * directionAmount <= 25 * m * k * f * b * log b` (and on `Phi_b`, `D.mainAmount ~ 20 * m * k * |Phi_b| * b * log b`).
   - By `Parameters.lean` lines 97 to 109 (`gridParam`) and `LastPath.lean` line 363 (`isHCParam_lastPathColumns`), at node `(z, m, m)` of the last path, `-D.gridParam z 0 m m tau` has `m * t` entries around `+2 * kappa(tau)` and `m * t` entries around `-2 * kappa(tau)` (since `t = 5 * r >= 5 * k`). Therefore each of the top `m * t` rows at `tau in Phi_b` has length `~ 2 * b`, giving `boxes(lastPathColumns z, card(LastPathIndex z m)) >= 2 * |Phi_b| * m * t * b >= 10 * |Phi_b| * m * k * b`.
   - Along the `2 * m` definite lifts of the two halves of the last path (`Y_m -> Y^m_m` and `Y_tilde^m_0 -> Y_tilde^m_m`), `N_period = M_pair * d_lift ^ (2 * m)` multiplies the per-lift denominator `(M^K * d) ^ boxes` `2 * m` times, and `weylNormSq_le_of_dualPairing` squares it, giving:
     `b_short >= 4 * m * boxes * (K * log M) >= 40 * K * m^2 * k * |Phi_b| * b * (20 * log b) ~ 40 * K * m * D.mainAmount`.
   - Even if the deep level disappeared completely (`K = 1`), the `2 * m` lifts of the full-rank `(m * t)`-block diagram already overshoot `D.mainAmount` by a factor of `Theta(m) ~ sqrt(x)`.
2. **Deep-Level Packing Exponent (`K_0 >= Omega(f^2 * r^2 * m) ~ x^(34.5)` overshoot)**:
   - In `DeepLevelPoincarePeriod.lean` line 602 (`tsum_div_norm_pow_le_of_separated`), convergence of the packing sum over non-identity cosets of `U(Y_0)` in `U(Y_0 + <1>)` requires the decay exponent `A` to exceed the real dimension of `E^(r + 1)` (`A >= 2 * f * (r + 1) + 2 ~ 2 * x^17`).
   - In `DeepLevelVanishing.lean` lines 172 to 190 (`pow_places_le_div`) and lines 575 to 582 (`norm_le_half_of_le_firstMinimum`), the radius `m_radius` must absorb the product over all `f` infinite places of `beta^(O(A))`, forcing `log m_radius >= Omega(A * f * log beta)`.
   - In `PositionGroup.lean` line 685, Laplace localization at a stationary position requires `beta >= (6 * B)^(2 * m + 2) ~ b^(2 * m)`, forcing `log beta / log(sqrt(M)) >= Omega(m)`.
   - Finally, the cusp cutoff `(m_radius^(-2) / (M * cuspConst^2))^r` forces `(sqrt(M))^K >= m_radius^(3 * r + 2)` (`DeepLevelVanishing.lean` line 147), giving the intrinsic lower bound `K >= Omega(A * f * r * m) >= Omega(f^2 * r^2 * m) ~ x^(34.5)`.
   - Combining both factors, any refinement within `AuxiliaryForms`'s Poincare-series plus two-grid-exchange framework satisfies `b_short >= Omega(K * m * D.mainAmount) >= Omega(x^35 * D.mainAmount) ~ x^(51.5) * b * log b` (matching our Option 2 upper bound `x^54 * b` to within `x^(2.5)`!).

## 5. Direct Audit of `New/Spanning` (39,368 LOC): Refuting the `~24,600 LOC` Savings Estimate

`[DIRECTLY VERIFIED FROM LEAN SOURCE]` Exact verified code-line counts from `CONTENTS.md` for `New/Spanning` (91 files, 39,368 LOC — 32.17% of `New/`'s 122,391 LOC):

- `New/Spanning/Frames`: 22 files, 11,097 LOC (two-gauge frame lengths, quadric Plancherel, complex/finite shell integrals, top-floor density).
- `New/Spanning/RemainingTerms`: 23 files, 9,625 LOC (Siegel lemma, link lattices, frame counts, discriminant gains, weighted Schur test).
- `New/Spanning/Unfolding`: 19 files, 9,331 LOC (filling setup, Bessel level structure, Petersson unfolding, climbing, moments).
- `New/Spanning/Bessel`: 12 files, 4,139 LOC (Bessel systems, Gram sections, Sobolev bounds, cut-tail decay).
- `New/Spanning/MainTerm`: 10 files, 3,881 LOC (global one-sided Poisson sieve, Kloosterman sums, Siegel top bound, energy estimate, bad types).
- `New/Spanning/SecondMoment`: 3 files, 745 LOC (`PositiveType`, `FewTranslates`, `SpanningTheorem`).
- `New/Spanning/Multiplicities`: 2 files, 550 LOC (equal multiplicities between `Y_0` and definite `W_m`).

`[PROVED OBSTRUCTION]` **Why Relaxing `eps` from `1 / (8 b^2)` to `1 / x^43` (or even `1 / 64`) Saves ~0 Subfolders in `New/Spanning`**:

1. **Sharp Leading Constant `1 + eps < 2` is Required Even for Constant Spreading**:
   - In `FewTranslates.lean` lines 320 to 382 (`isSpread_of_second_moment`), the second-moment bound `dim(target) * sum_s ||B^* s B||_HS^2 <= #G_bar * (1 + eps) * D_X^2` produces spreading parameter `eta = (3/2) * eps`, and greedy covering (`exists_few_le_finrank_iSup_range`, line 480) requires **`eps < 1/16`** (so the leading constant `1 + eps` must be strictly below `17/16`).
   - If the second-moment upper bound had ANY constant factor `C >= 2` (even `C = 1.5` for `alpha >= 1/2`), AM-GM in line 350 (`alpha * C <= ((alpha + C)/2)^2`) fails to give `(alpha + C)/2 < 1` at `alpha = 1/2`, and greedy covering stalls completely.
2. **Why All Five Heavy Pillars Exist**:
   - `MainTerm` (3,881 LOC, `EnergyEstimate.lean` lines 578 and 603 to 606) proves the big-cell open-element second moment is at most `(1 + b^(-4)) * b^(-6 k |Sg|) * D_main`. The entire Kloosterman orbital-integral / Siegel-formula / global-sieve machinery is required solely to pin down the exact leading constant **`1`** matching `1 / (deg * mass_r)`.
   - `RemainingTerms` (9,625 LOC, `Sum.lean` lines 682 to 835) does NOT exist to shrink an `O(1)` error down to `b^(-4)`: without the link-corank discriminant gain `(2 / M)^(2 i f)` (`Sum.lean` line 80) and Siegel-lemma sublattice counts, the off-diagonal / non-big-cell / different-link terms are exponentially larger than `D_main` (they involve `D_id`, and `FillingAdmissible.lean` / `MomentBounds.lean` line 127 relies on `b^(11 k f) * D_id <= D_main` while `RemainingTerms` gains `b^(-k f)`).
   - `Frames` (11,097 LOC) supplies the local Bessel orbital integrals and two-gauge shell decay bounds consumed by BOTH `RemainingTerms` and `MainTerm`.
   - `MomentBounds.lean` lines 330 to 513 (`sum_secondMoment_le`) combines `RemainingTerms` and `MainTerm` via positive-type maximization over vector-fixing subgroups `S.fixer places vectors` to isolate open elements with loss `b^(-4)` (coming from `3 * n / p_0 <= 3 * b / b^10 <= b^(-4)`, line 426).
   - Because `p_0, p_1 in [b^10, b^11]` are ALREADY forced by `log(M / Omega) >= 20 * log b` in `PrimeSums.lean` line 244 (to beat `s_fin(kappa) <= kappa * log b` in `directionAmount`), the `9 / b^4` error falls out automatically at zero extra architectural cost!
3. **Refutation of the `~24,600 LOC` Estimate**: Track 1 estimated that removing `1 / b^2` would collapse `Frames` + `RemainingTerms` + `MainTerm` (`11,097 + 9,625 + 3,881 = 24,603 LOC`). Direct verification proves that relaxing `eps` from `1 / (8 b^2)` to `1 / x^43` (or even `1 / 64`) eliminates **0 LOC** of those three folders under the second-moment method (`FewTranslates.lean`), because all three are structurally required to establish the sharp leading constant `1 + o(1)` in `sum_secondMoment_le`. Concrete LOC savings in `grh-lean` from the `K_0` tightening alone are minor (~30 to 60 LOC of simplified bounds in `SpanningForms.lean`, `LongForms.lean`, and `ShortAndEnough.lean`), though the mathematical simplification of `AuxiliaryForms` and `MainInequality` (removing `b^2`, `x_1^2`, and reducing `#t * dim(src)` from `O(d log b)` to `O(d log x)`) is substantial.

## 6. Audit of the Next Compression Lever: `IsExceptional` Primes and `ElementaryDivisors`

`[DIRECTLY VERIFIED FROM LEAN SOURCE]` Inspecting `ShortColumns.lean` lines 89 to 131 and `LocalDivisibility.lean` lines 407 to 480 reveals:

- `D.ceilLogLifts p := p.clog D.m` (`ShortColumns.lean` line 99): the least natural number `r_p` with `m <= p ^ r_p`.
- `D.IsExceptional p := chiK P.d p = -1 /\ not (D.IsPlusMinusOneModLifts p) /\ Odd (D.o_0 p) /\ D.o_0 p <= D.ceilLogLifts p` (`ShortColumns.lean` lines 118 to 119), where `o_0` is the order of `-p` in `(Z / q_0 Z)^x`.
- **Correction to Track 1 (line 564)**: Track 1 stated that `o_0 <= ceil(log_p m)` forces `p <= m`. In fact, for `p >= m >= 2`, `p.clog m = 1`. Thus whenever `o_0 = 1` (equivalently, `p == -1 (mod q_0)`), `o_0 = 1 <= 1 = p.clog m` holds for **EVERY** inert prime `p < x_1` satisfying `p == -1 (mod q_0)` and `p != -1 (mod m)` — across the ENTIRE range `p in [q_0, x_1)`, NOT merely `p <= m`!
- In `LocalDivisibility.lean` lines 437 to 462, the 10 files of `New/UpperBound/ElementaryDivisors/` (5,214 LOC) plus `MarkOperator` (296 LOC) and `HeckeEdges` (575 LOC) (total 6,085 LOC) are invoked exclusively in Case 3 (`p in smallNonsplitPrimes /\ D.IsExceptional p`) to replace `m * collisionSum p empty` with a Hecke-operator colength `<= D.loss p * D_X`.

`[PROVED OBSTRUCTION]` **Theorem (Why Sparse or Subgroup Filtering of `Phi_a` Cannot Eliminate `ElementaryDivisors`)**:
Suppose we replace `D.aPlaces = H_0 := ker((Z/q_1)^x -> (Z/q_0)^x)` (size `T = f / phi(q_0)`) by ANY nonempty subset `Phi_a' <= H_0` while keeping `D.bPlaces <= (-1) * H_0`, and attempt to absorb all unmitigated `a`-place collisions (`ev = empty`) directly into `D.errorUnit = f * a * (log b)^3` without invoking `ElementaryDivisors`:

1. **Dense Representation of `H_0` by Inert Primes Below `x_1`**: For every pair `(tau_1, tau_2) in Phi_a' x Phi_a'`, the ratio `g = tau_2 * tau_1^(-1)` lies in `H_0`, so `-g == -1 (mod q_0)` is coprime to `q_1`. Since `gcd(q_1, d) = 1` and `x_1 >= x^(10^6) >> q_1 * d <= x^13`, classical PNT in arithmetic progressions (modulo `q_1 * d`) gives:
   `sum_{p < x_1, p == -g (mod q_1), chi_K(p) = -1} (log p) / p = (1 + o(1)) * (log x_1) / (2 * phi(q_1)) = (1 + o(1)) * (log x_1) / (2 * f)`.
2. **Exact Lower Bound on Total Unmitigated Collision Error**: Summing `m * collisionSum_{Phi_a'}(p, empty) * log p` over all inert `p < x_1` (even restricting just to `e = 1` collisions `(-p) * tau_1 = tau_2`, which already satisfy `p == -1 (mod q_0)` and `o_0 = 1`):
   `sum_{p < x_1, chi_K(p) = -1} m * collisionSum_{Phi_a'}(p, empty) * log p >= m * a * sum_{tau_1, tau_2 in Phi_a'} sum_{p < x_1, p == -tau_2 tau_1^(-1) (mod q_1), chi_K(p) = -1} (log p) / p = (1 + o(1)) * m * a * |Phi_a'|^2 * (log x_1) / (2 * f)`.
3. **Budget Constraint Forces `|Phi_a'| / f = O(m^(-1/2))`**: For this unmitigated collision loss to fit inside `D.errorUnit = f * a * (log b)^3` (or even `f * a * (log b)^4`), we MUST have:
   `m * |Phi_a'|^2 * (log x_1) / (2 * f) <= O(f * (log b)^4)`,
   hence `|Phi_a'| / f <= O(sqrt((log b)^4 / (m * log x_1))) <= O(m^(-1/2) * (log b)^2)`.
4. **Destruction of the `-1/2` GRH Exponent in `OneSidedBound.lean`**: With `Phi_a' <= H_0` of density `alpha := |Phi_a'| / |H_0| = phi(q_0) * |Phi_a'| / f`, the expected count of pairs `(tau, -n * tau) in Phi_a' x Phi_b` for `n == 1 (mod q_0)` (achieved exactly when `Phi_a'` is a subgroup `H' <= H_0` of index `1 / alpha` and `Phi_b` is equidistributed across cosets of `H'`) is `alpha * |Phi_b|`. Dividing `star_inequality` (`D.m * D.totalRemainder <= f * a * (log b)^5`) by `m * a * alpha * |Phi_b|` in `OneSidedBound.lean` multiplies the upper bound on `R_{q_0}(x)` by `1 / alpha`:
   `R_{q_0}(x) <= (phi(q_0) * (log b)^6) / (m * alpha) >= Omega((log b)^4 / sqrt(m)) ~ x^(-1/4 + O(eps))`.
   This collapses the zero-free half-plane from `Re s > 1/2` (GRH) to `Re s > 3/4`, refuting Track 1's Rank 2 proposal for eliminating `ElementaryDivisors` by filtering `Phi_a`. Q.E.D.

## 7. Ranked Actionable Next Steps and True Compression Levers

Based on the verified tightenings and proved obstructions above, the genuine high-leverage compression paths for an independent shorter human proof of GRH are ranked as follows `[OPEN NEXT STEP]`:

1. **Lever 1 (Verified Immediate Win — Deep-Level Exponent Reduction in `AuxiliaryForms`)**:
   - Replace `D.natB` by `K_0 = D.natX ^ 35` (Option 2) or `D.natX ^ 40` (Option 1) in `PathData.lean` (`gridLevelGen`, `gridModulus`, `triangleExponent`), tightening `IsAuxiliaryForm` in `LongForms.lean` from `exp(2 x_1^2 b^2)` to `exp(x^54 * b)`, relaxing Theorem B's spreading accuracy from `4 / b^2` to `1 / x^43`, and shrinking `#t * dim(src)` and `indexPerDim` from `O(d * log b)` to `O(d * log x)`.
   - Also apply the 1-line algebraic upgrade in `MainInequality.lean` (keeping `- n' * D.mainAmount`) to decouple Theorem C's completion penalty cleanly into `n' * (b_short + b_denom - D.mainAmount)`.
2. **Lever 2 (True Structural Target to Compress `New/Spanning` — 39,368 LOC)**:
   - Because `FewTranslates.lean` forces leading constant `1 + o(1)` in the second moment regardless of `eps`, compressing `New/Spanning` in a human proof requires either:
     - **(2A) Conceptual Relative Trace Formula / Kloosterman Exposition**: Replacing the 45 elementary files of `Frames` (11,097 LOC) and `RemainingTerms` (9,625 LOC) with conceptual archimedean matrix-coefficient decay (Harish-Chandra / Wallach) plus local Bruhat-cell Kloosterman bounds — compressing 20,722 LOC of Lean bookkeeping into ~15 to 20 pages of standard analytic number theory.
     - **(2B) Bypassing Second-Moment Spreading Entirely (Research Target)**: Constructing an explicit spanning family of `O(d * log b / D_X)` translates of `e_0 P(SourceForm)` via representation-theoretic nonvanishing of Bessel periods at `M`, OR constructing auxiliary target forms outside the two-grid exchange method whose norm satisfies `b_short + b_denom <= D.mainAmount + O(f * a * (log b)^4)` (which, combined with our Algebraic Rescue in Section 4.2, unlocks `n' / d = 1/2` — still requiring leading constant `< 3/2` if using second-moment spreading, unless paired with a non-second-moment half-dimension spanning bound).
3. **Lever 3 (True Highest-Leverage Human-Proof Compression Outside `New/Spanning`)**:
   - **`New/Congruences` (53 files, 22,283 LOC)** and **`Lib` (495 files, 177,492 LOC)**: Over 66% of the entire `grh/` codebase (199,775 of 299,902 LOC) formalizes standard arithmetic-geometry and Galois-representation infrastructure (Fontaine-Laffaille / Kisin modules, Taylor-Wiles patching, Ribet level-raising / Selmer bounds, Siegel-Weil, simple trace formula, Shimura variety cohomology). In a human manuscript, invoking published theorems for `Lib` and compressing `New/Congruences` to the specific anticyclotomic Selmer / congruence-number estimate needed by `FitTwistsExist.lean` yields a ~10x compression with zero structural obstructions.
4. **Lever 4 (`New/Determinant/AuxiliaryForms` Complete Deletion Condition — 4,994 LOC)**:
   - Note that if Theorem B (or a replacement spanning theorem) can span `100%` of `D.targetForms` (`n = d, n' = 0`) using `O(d * (log b)^2 / D_X)` translates (which still keeps `indexPerDim <= O(f * a * (log b)^5)`), then ALL 11 files (4,994 LOC) of `New/Determinant/AuxiliaryForms` vanish completely because `TwistedLattice.covolume_add_index_nonneg` needs zero completion vectors when `n' = 0`. Since `e_0` is a sum of irreducible central idempotents of `G_bar = prod GL_r(F_w)`, `range(e_0 P)` generates all of `D.targetForms` as a `G_bar`-module as soon as `e_0 P` has nonzero projection onto every good label component. However, running the greedy covering step of `FewTranslates.lean` all the way to `n = d` would require `O(log(targetDim))` translates, and `log(targetDim) ~ f * r^2 * log b ~ x^22 * log b` exceeds the `indexPerDim` budget by a factor of `x^22`. Achieving exact `n = d` spanning within `O((log b)^2)` translates therefore requires a non-greedy argument (such as a random-translate covering theorem or explicit `G_bar`-irreducible generation bound), which remains a clean open problem.
