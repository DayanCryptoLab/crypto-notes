# Bounded continued fractions and two-dimensional QMC integration
 
## Main Theorem 1.1

The [Chinese statement](QMC_Main_Theorem_1_1_zh.md) and [Lean theorem](MainTheorem.lean) give the same two parts of Main Theorem 1.1. The exact declaration is `QMC.MainTheorem.main_theorem_1_1`. The proof imports `QMC.Introduction` from this reviewed edition. Run the following commands from the unpacked project directory with the pinned toolchain and dependencies.

```sh
lake build
lake env lean MainTheorem.lean
```

The second command checks the additional top-level theorem and prints its transitive axioms. The expected output is in [Verification/MainTheorem.log](Verification/MainTheorem.log). The existing `verify.sh` and verification report cover the underlying QMC library. This supplemental file is checked separately by the second command. The archive omits compiled objects and third-party dependencies. On a new setup use `lake exe cache get` to obtain the pinned mathlib cache.



Read [the revised paper](../../note.pdf). [Revision.md](Revision.md) tracks changes to the submitted Chinese draft by original equation number. [Verification/References.md](Verification/References.md) maps the paper's named results to their source modules.

The [review report](Review.md) records the earlier review baseline, the reference checks and the independent tests. The updated 49-page manuscript is in [`note.pdf`](../../note.pdf), with `Verification/References.md` synchronized directly to that release.

## Main Theorem 1.1 on page 4

For each fixed integer \(k\ge4\), the arithmetic test for ordinary star discrepancy appears in Main Theorem 1.1 (page 4) and is proved in Theorem 6.3 on page 26. If the signed count at the largest coordinate is \(H\), the optimal order holds along a sequence with \(N\to\infty\) exactly when \(|H|=O(\sqrt{\log N})\). The reflected multiset has optimal order throughout the tree. Theorem 6.7 supplies two sequences with odd continued-fraction length and different discrepancy orders for the same \(k\).

The formal development starts from positive integral solutions, proves descent and the generator congruence, then reaches the actual discrepancy integrals. A `Family` bundles a sequence of paths, the arithmetic generator conditions and growth of the moduli. It includes no digit bound, estimate on the score or discrepancy estimate. The code proves the path exists for every ordered solution. The word “optimal” is implemented as an eventual lower bound of \(\log N/1024\) and a constant multiple of \(\log N\) as an upper bound, before normalization of the squared discrepancy. The separate lower-bound proof makes this formulation equivalent to the order used in the paper for these families.

[QMC/Introduction.lean](QMC/Introduction.lean) proves the bound at every nonroot vertex and converts the squared comparisons into the normalized root mean square statements. The relevant declarations include `variance_lower`, `full_tree`, `count_mean`, `reflected_mean`, `area_criterion`, `area_classical` and `area_reflected`. The main pointwise bound uses no lower cutoff on the logarithm.

## A first check

The toolchain file pins Lean 4.37.0-rc2. The Lake manifest pins mathlib and its dependencies. With Elan, Python 3 and a populated Lake dependency directory, use these commands in the project directory.

```sh
lake build
lake env lean Audit.lean
```

For the complete check including the kernel replay, run

```sh
bash verify.sh
```

For an unpacked source archive on a new machine, run `lake exe cache get` first to obtain mathlib's precompiled files. This requires network access while installing dependencies. The portable archive excludes build caches and third-party repositories.

The verification script checks module coverage and scans the source for proof placeholders and local axiom declarations. It builds the library, walks transitive axiom dependencies, resolves the manuscript references, type-checks all cited declarations and runs two independent exact arithmetic checks. Finally `leanchecker` replays the project modules using Lean's kernel. This is a second pass using the same Lean kernel. The script defaults to two worker threads for replay to limit memory use. The log of the full run is [Verification/build.log](Verification/build.log).

To inspect exact signatures in Lean, open [Verification/References.lean](Verification/References.lean) or run

```sh
lake env lean Verification/References.lean
```

For additional exact checks using Python 3.9 or later with NumPy installed, run

```sh
python3 Verification/independent.py
```

The [supplemental results](Verification/independent.log) cover the first moments, squared errors, wrapped rectangles, finite minima and a separate enumeration of solutions. These checks are independent of the standard verification script.

## Where to start in the proof

| Subject | Starting point |
|---|---|
| Pointwise comparison and normalized area rates | [Introduction](QMC/Introduction.lean) |
| Fourier coefficient balls, integrals and attained supremum | [Quadrature](QMC/Quadrature.lean), [Normalization](QMC/Normalization.lean) |
| All real smoothness parameters \(r>1/2\), both weights and counterexample | [Periodic](QMC/Periodic.lean), [PeriodicOrder](QMC/PeriodicOrder.lean), [Obstruction](QMC/Obstruction.lean) |
| Ordered solutions and multiplicative separation | [Markov](QMC/Markov.lean), [Separation](QMC/Separation.lean) |
| Reciprocity and drift | [Reciprocity](QMC/Reciprocity.lean), [Drift](QMC/Drift.lean) |
| Discrepancy as two- and four-fold integrals | [Star](QMC/Star.lean), [PeriodicIntegral](QMC/PeriodicIntegral.lean) |
| Anchored integration and equality cases | [Anchored](QMC/Anchored.lean) |
| General digit test, full tree, choice of representative | [DigitCriterion](QMC/DigitCriterion.lean), [Tree](QMC/Tree.lean), [Criterion](QMC/Criterion.lean), [Signs](QMC/Signs.lean) |
| Two explicit paths and odd-length counterexamples | [Branches](QMC/Branches.lean), [SpineDigits](QMC/SpineDigits.lean), [Parity](QMC/Parity.lean), [OddFamilies](QMC/OddFamilies.lean) |
| Reversal, exchange of weights and repeated blocks | [Reversal](QMC/Reversal.lean), [Exchange](QMC/Exchange.lean), [Continuant](QMC/Continuant.lean) |
| Analytic error exponent, lower and upper limits | [Analytic](QMC/Analytic.lean), [Exponent](QMC/Exponent.lean), [UniversalRate](QMC/UniversalRate.lean) |
| Covering, metallic meshes and the Pareto theorem | [ReducedBasis](QMC/ReducedBasis.lean), [MetalMesh](QMC/MetalMesh.lean), [Pareto](QMC/Pareto.lean), [MinFormula](QMC/MinFormula.lean) |
| Positive periodic constants for both mixed weights | [Cesaro](QMC/Cesaro.lean), [PeriodicLimit](QMC/PeriodicLimit.lean), [PeriodicAltLimit](QMC/PeriodicAltLimit.lean) |
| Period matrix and limits of both discrepancies | [Growth](QMC/Growth.lean), [DiscrepancyLimit](QMC/DiscrepancyLimit.lean) |

## Scope of verification

The Lean statements and proofs are the formal record. The English exposition combines multiple proved lemmas, sometimes passing from an explicit inequality to asymptotic notation or taking a nonnegative square root. The reference check verifies the named declarations exist and elaborate. Mathematical correspondence with the prose still requires reading the statements. Historical attribution, claims about applications outside the stated spaces, and editorial judgments are outside the kernel check. The project makes no claim to settle Zaremba's conjecture or any higher-dimensional analogue.

