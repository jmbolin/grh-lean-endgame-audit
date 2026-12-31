# Track Eight — independent source audit and endgame optimization
**Date:** 2026-12-30 · **Disposition:** mathematical endgame improvement derived; experimental two-file Lean patch not built; auxiliary-construction compression remains open.  
**Scope:** supplied Track Five, Track 7R and grh-lean archive; isolated working copies only. No action on submissions or correspondence.

## 1. Provenance and evidence status

All three original ZIPs passed CRC checks. Final SHA-256 hashes:
- Track5_OptionA_Archive.zip: `049c54764d8f2e22825e9587b56e6b035020178bcaf194ee6cab24d3977a0167`
- Track7R_Adversarial_Audit_Archive.zip: `09b96acb0d6988ddd1ff80ebb9e3e8798266db86488a8a1d803ca1f4f5df0ffa`
- grh-lean-72fead10.zip: `4befbc0045763bb59d3afe0f1ad85e6c7d3634fc910773c90a6c6d77d96939aa`

The extracted repository directory is labeled 72fead102f663d5c7a407964a13dc0cf9d977207. Git metadata was not supplied; authentication against a remote Git tree was not independently established. Nine supplied Track Five Lean extracts match the corresponding readable edition source files byte-for-byte. The upstream README describes machine checks only, not a human referee review; it attributes the proof to the earlier Alpöge-based work and Anthropic collaborators. This is an audit of the supplied research artifact, not independent verification of RH/GRH or an attribution of the existing proof to this project.

The original Track Five report supplies a proposed 11-file blueprint, not a built modified project. The archived Track 7R file set contains a report, script, and its previous results; its script expects the absent Track Seven original profile-results JSON. Neither Lean/Lake v4.35.0 nor Python FLINT is installed here. The archive's reported numerical and proof checks are not new runs of those tools.

## 2. Actual source footprint and dependency

Counts in the attached source inventory use physical lines and nonblank comment-stripped code lines separately:

| Readable directory | Files | Physical lines | Code lines |
| --- | ---: | ---: | ---: |
| AuxiliaryForms | 11 | 7,775 | 4,994 |
| New/Spanning | 91 | 59,251 | 39,368 |

The readable edition contains 803 Lean modules, the compact edition 794. Compact `New/Exchange` has 31 files and 3,012 comment-stripped code lines; it is *not* an equivalent count of the readable AuxiliaryForms directory alone. Its different cost, row, and determinant infrastructure prevents assuming a direct transplant.

The key caller chain is AuxiliaryForms/SpanningForms -> New/Determinant/Twist/LongForms -> New/Reduction/MainInequality. The genuine interface is in readable `New/Determinant/Twist/LongForms.lean:40–65`:
- simultaneous integrality of gamma(theta) times the lift for every coprime prime-adic place/twist;
- norm-square cap exp(2 x1² b²) for *every* complex conjugate of the trivial lift;
- an integer e, nonvanishing gamma(theta), gamma(1)=1, and exact twist-dependent modulus identity involving all turn ratios;
- full complex span of admissible auxiliary forms.

At lines 219–221 the existing proof already extracts a basis complement from the spanning result. Merely switching to a quotient, or bounding an incomplete Gram determinant, does not provide the missing arithmetic sections. The compact variant `New/Exchange/CrudeRows.lean:186–194` relies on CostsSquares; `New/Endgame/LongForms.lean:39–71` uses the distinct one_determinant path.

The Track Five epsilon = 9/b⁴ and 145/b⁴ deficit blueprint agrees with the relevant numerical structure of `SpanningTheorem.lean:274,292–306,339–364`, `FewTranslates.lean:479–520`, and `ShortAndEnough.lean:410–441`. A complete Lean build is still required to establish the actual amended declarations. The five incomplete-family obstructions apply to the proposed Gram-only bypass, not every possible future alternate proof.

## 3. New source-level result: less than 43 loss units with old auxiliary construction

Write d = targetDim, n = number of independent forms, n' = d-n, A = mainAmount, M = m totalRemainder, L = f a log(b)^4, U = f a log(b)^3, I = 10 log(1+2b²) U. All notation follows the readable source. The scale parameters satisfy a = xb, logB = log b; see `Magnitudes.lean:77–89`.

From the existing `LongForms.lean:117–131,237–248`, with covolume c and index delta:

```
0 <= c + 2 delta + n'(2 x1² b² + b) + d(b + L - A)
n'(2 x1² b² + b) <= db
```

Therefore d(A-L-2b) <= c+2delta. The existing proof absorbs each db into dL and returns d(A-3L). A stronger absorption is 2b <= L/x, since a=xb and f(log b)^4 >= 2 on the supplied scales. Thus

**d(A-(1+1/x)L) <= c+2delta.**

Use the unmodified spanning result n >= (1-4/b²)d, upper covolume c=n(A-M+L), index delta=dI and A+L >=0 from `MainInequality.lean:91–145`. Since n<=d,

```
n M <= d[(2+1/x)L + 2I].
```

For q=4/b² in [0,1/2], (1-q)(1+2q)=1+q(1-2q)>=1. Hence d<=n(1+8/b²) and n>0. We obtain

```
M <= (1+8/b²)[(2+1/x)L + 20 log(1+2b²) U].
```

For b>=1, log(1+2b²)<=2log b+log 3. Consequently

```
M/L <= (1+8/b²)(42+1/x+20 log(3)/log b).
```

Already for the very weak scale assumptions b>=40, x>=4, log b>=100, and log 3<2, this is at most
(1+8/1600)(42+1/4+40/100) = 171453/4000 = **42.86325 < 43**. The source scales greatly exceed those assumptions. This is a mathematical derivation from the reported upstream inequalities, not a machine-checked new theorem. No modified spanning, K0, auxiliary exponent, integrality, or product-formula lemma is used.

The old proof bounds the per-loss expression via a factor of 2 on 4L+2doubled-index terms (approximately 88L at leading scale). Our bound retains the original strong n/d ratio. This does not independently prove the Track Five much smaller Regime II constant, which requires a different translate/index estimate.

### Candidate patch

`Track8_Experimental_Endgame.patch` changes only two files in the readable edition. It adjusts the local integral-forms theorem, adds star_inequality_refined, and retains the original public star_inequality statement. It has 57 insertions and 26 deletions, so this is *not* a line-count reduction; it avoids the need to touch the proposed 11-file optimization pathway just to obtain the 43L error constant. The current repository has only one source caller of integral_forms_long. For downstream compatibility with external clients, the old local theorem statement could be retained by a wrapper. The candidate uses potentially fragile Lean positivity, scale-bound and algebra tactics; none has been elaborated here. Patch applicability passed git apply --check, which checks context only.

Test on a **new** extracted copy:
1. Install Lean v4.35.0 and the pinned mathlib set (upstream README specifies 56a00585).
2. At the duplicate repository root run git apply --check <patch> and then git apply <patch>.
3. In grh/ run lake exe cache get, lake build, lake env lean scripts/PrintAxioms.lean.
4. Compare exported final theorem types, axioms and full dependency counts against an independently built unmodified baseline. Resolve elaboration errors without weakening statements or inserting axioms/sorry.
5. Check compact edition separately only after the readable proof builds.

## 4. The height-ceiling test and compression verdict

The scale x1² <= b already follows from x1^(10^6) <= b and x1>=1. Thus 2 x1² b² <= b⁴ for b>=2: the original auxiliary forms already satisfy the relaxed exp(b⁴) *norm-square* cap. If the proposed 145/b⁴ deficit is established, the original completion would cost per dimension at most
(145/b⁴)(2 x1² b²+b) <= 435/b.
This argument only gives a weak completion budget; it does not establish the sharper b^-2 cost claimed in the expanded blueprint. It also shows that simply raising the cap cannot be a proof of shorter arithmetic construction: the hard simultaneous integrality, scalar identity, conjugate control and full-spanning obligations remain.

**Verdict:** GO on small endgame experiment; NO-GO on claiming deletion of AuxiliaryForms or spanning from the current evidence. Open on finding a shorter equivalent arithmetic construction. A true compression must replace the interface with an independently justified lemma, measure the transitive dependency closure, and preserve final theorem and axiom statements after a Lean build. Citing known published theorems is acceptable in a human exposition if they imply the exact required hypotheses, but does not remove the need to formalize them when claiming a self-contained machine proof.

## 5. Track 7R replay

`replay_track7r_controls.py` recomputes a finite Euler product with rigorous directed integer fixed-point arithmetic, bounding the infinite tail by an elementary product bound. At 500,000 (41,538 primes), the enclosures, rounded outward in the script, are:
- c*: [0.4791444542519569004919, 0.4791454125437402787977]
- 2/c*: [4.1740981915744080746506, 4.1741065397958358794021]

Exact primitive-character count by Mobius convolution vs multiplicative evaluation matches for q<=5000, total 4,621,553. Both archived collar counterexamples reproduce by rational arithmetic. Example 1 trace-square is 40467/380 = 106.4921052631579 (the JSON agrees; the prose value 106.5842 should be corrected), with T2/r²=1/2. Example 2 trace-square is 251001/10, T2/r²=1/5, negative trace coefficient -8/5.

The best archived weighted profile reports 68.0071992312307%; the strongest archived uniform profile reports 67.82887958738709%. Recombining the archived weighted component endpoints with extra 10^-12 padding yields a conservative 68.00719923058073629541% **conditional on validity of the imported integral bounds**. This is not a fresh Arb enclosure of those integrals. The archived script references an absent original-profile parameter JSON and uses float endpoint conversion and sample-grid positivity; replace these with explicit directed endpoint handling and analytical/interval positivity tests. Float Gauss-Legendre quadrature in that script is a cross-check, not an interval certificate.

The archived report itself marks REVISE plus novelty limitation: the transition collar violates a prerequisite, so a corrected two-case collar analysis, explicit widths, upgraded y parameter and Gevrey-2 support/truncation lemma are necessary. Prior-literature comparisons in this packet are not newly researched or independently verified. No claim that 68% has been proved unweighted, nor that the whole theorem is already repaired, is warranted.

## 6. Claim ledger and next decision

| Claim | Status |
| --- | --- |
| Original uploads preserved; 9 Lean excerpts match | directly checked |
| Current auxiliary interface and existing dimensions | source audited |
| 43L bound with original parameters | mathematical derivation from source; not Lean checked |
| Two-file candidate applies to exact uploaded source | git apply --check only |
| 145/b⁴ deficit and Regime II 44x improvement | proposed blueprint, unbuilt |
| Shorter auxiliary arithmetic theorem | open |
| Sieve constant, primitive counts, collar counterexamples | exact independently reproduced controls |
| 68.007199% weighted endpoint recombination | conditional on archived integrals |
| Full Track Seven unconditional theorem and weighted-to-unweighted transfer | not independently certified; revise |
| Full RH/Dirichlet GRH proof rechecked here | not done |

Next: run the two-file candidate through Lean in a duplicate checkout; compare the actual formal proof dependencies. Retrieve the original Track Seven profile parameters, full theorem proof and collar repair before a new Arb replay. Preserve attribution and freeze published/submitted papers; no correspondence action was taken.

