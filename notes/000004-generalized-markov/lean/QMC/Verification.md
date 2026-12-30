# Verification report

**Passed.** The current English manuscript of *Bounded Continued Fractions and Two-Dimensional Quasi-Monte Carlo Integration* (49 pages) is in [`note.pdf`](../../note.pdf). [Review.md](Review.md) records the review history. [Revision.md](Revision.md) concerns the earlier Chinese draft.

## What ran

| Check | Observed result |
|---|---|
| Project build | Built the original 70 modules in a clean project with pinned dependencies, then added QMC.Introduction and rebuilt the root. The complete verification script passed for the expanded library. |
| Toolchain | Lean 4.37.0-rc2. The mathlib checkout and manifest both specify `0c200c9b54fe785fbaeea52be8f47c60245788bc`. |
| Module coverage | `QMC.lean` imports all 71 modules under `QMC/`, comprising 11,328 source lines. |
| Axiom audit | `Audit.lean` examined 2,008 declarations, including 1,650 theorem declarations. These counts include automatically generated declarations. The union of the transitive axiom dependencies was exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Proof integrity | No local axioms or placeholders were found. The source scan also rejects `sorry`, `admit`, `sorryAx`, `native_decide`, `implemented_by` and `unsafe` in the library. |
| Kernel replay | `lake env leanchecker --verbose QMC` returned success. Its log lists the 71 source modules and the root. This rechecks the local declarations in the corresponding imported environments. |
| Manuscript references | All 279 distinct named Lean declarations in the TeX were resolved and individually type-checked. `Verification/References.md` gives their locations and `Verification/Statements.txt` prints their signatures. |
| Exact rational checks | All 323 reduced fractions with \(2\le N\le32\) passed direct integration by the uncentered pair formula. Both original and reflected discrepancies, the sign rule, the inverse-parity test and the alternating-sum bound were included. |
| Tree examples | 882 labeled paths passed for \(3\le k\le9\) and depths 1 through 6. This count includes paths reaching the same vertex. Direct Dedekind summation was used additionally for \(N<5000\). |
| Finite words | All 780 positive words of lengths 1 through 4 on digits 1 through 5 were enumerated. The 779 with \(N>1\) passed the two minimum formulas and mesh checks. All 776 words containing a digit other than 1 passed the common-index witness check. |
| Expanded exact checks | 19,947 reduced grids, 711 wrapped integrals, 39,894 finite words and 42,966 labeled paths passed. The independent search through \(N=10,000\) matched the tree for 21 values of \(k\). See [independent.log](Verification/independent.log). |
| English PDF | Three pdfLaTeX passes produced 49 pages without errors, overfull boxes, or unresolved references. All 23 embedded fonts and all 370 links resolve. The 279 Lean declarations cited in the manuscript resolve via `Verification/references.py` to `Verification/References.md` and `Verification/References.lean`. |

The complete execution log is `Verification/build.log`. The finite checks are independent consistency checks. The general mathematical results come from Lean proofs.

## Result map

The 41 numbered statements comprise Main Theorem 1.1, 25 other theorems, 9 lemmas and 6 corollaries. The main theorem is proved in Section 6.2. The table names principal declarations. All names have a common `QMC.` prefix. An entry with several names indicates that the English result combines several lemmas, such as an equality, explicit bounds and a limiting argument. The more detailed reference index also covers the definitions and supporting results between the numbered statements.

| Result | Main conclusion | Principal Lean declarations |
|---|---|---|
| 1.1 | Full-tree comparison and normalized error criteria | `Introduction.full_tree`, `Introduction.area_criterion`, `Introduction.area_classical`, `Introduction.area_reflected` |
| 2.1 | Signed Fourier error and attained supremum | `Quadrature.signed_error`, `Quadrature.greatest_error`, `Quadrature.worst_sq` |
| 3.1 | Euclidean frame, determinant and gap | `Periodic.Frame.coords`, `Periodic.Frame.gap`, `Periodic.Frame.limits` |
| 3.2 | Bounds with the infinite tail for both mixed norms | `Periodic.bounds`, `Periodic.alt_bounds` |
| 3.3 | Explicit logarithmic order | `Periodic.log_bound_lower`, `Periodic.log_bound_upper` |
| 3.4 | Counterexample to the two original upper bounds | `Periodic.counterexample` |
| 3.5 | Middle-scale count and contribution | `Periodic.box_card`, `Periodic.middle_scale` |
| 3.6 | Bernoulli identity and bounds | `Periodic.V_eq`, `Periodic.V_lower`, `Periodic.V_upper` |
| 3.7 | Finite sine sum | `Periodic.V_sine` |
| 4.1 | Descent, coprimality, height and generator | `Markov.reachable`, `Markov.Path.coprime`, `Markov.Path.height`, `Markov.Equation.generator` |
| 4.2 | Multiplicative separation on all paths | `Markov.Path.all_good`, `Markov.Path.separation_pos` |
| 4.3 | Three-term Dedekind reciprocity | `Markov.reciprocity` |
| 4.4 | Signed count and drift | `Markov.Path.drift_budget`, `Markov.Equation.drift` |
| 5.1 | Three exact discrepancy integrals | `Star.periodic_D2_eq`, `Star.raw_eq`, `Star.sym_eq` |
| 5.2 | Attained upper-anchored quadrature error | `Anchored.attained`, `Anchored.worst_sq`, `Anchored.lattice_sq`, `Anchored.reflected_sq` |
| 6.1 | Alternating sum estimate | `Markov.alternating_bound` |
| 6.2 | Two tests on arbitrary reduced fractions | `Star.raw_digits`, `Star.sym_digits`, `Star.criteria` |
| 6.3 | Full tree, including all fixed \(k\ge4\) | `Introduction.variance_lower`, `Introduction.full_tree`, `Markov.Equation.all_solutions`, `Markov.Family.comparison`, `Markov.Family.criterion`, `Markov.Family.classical_optimal`, `Markov.Family.reflection` |
| 6.4 | Both paths, including exact quadratic coefficient | `Markov.spineA_estimate`, `Markov.spineB_estimate` |
| 6.5 | Exact digits and alternating sum on B | `Markov.spineB_digits_unique`, `Markov.spineB_alt` |
| 6.6 | Modular inverse and parity | `Markov.parity_inverse` |
| 6.7 | Same parity, different orders at fixed \(k\) | `Markov.spineA_parity`, `Markov.odd_families` |
| 7.1 | Logarithmic analytic-error estimate | `Analytic.lower`, `Analytic.analytic_sum`, `Analytic.rate_bound`, `Analytic.rate_limit` |
| 7.2 | Signed reversal and transposed weights | `CF.signed_inverse`, `CF.freq_reverse`, `Quadrature.worst_exchange_abs`, `Quadrature.worst_reverse` |
| 7.3 | Repeated block and the guaranteed indices | `CF.block_identity`, `CF.density_indices`, `CF.periodic_rate_bound` |
| 7.4 | Torus separation and the two norms | `Geometry.separation_radius`, `Geometry.band`, `Geometry.upper_eq_iff` |
| 8.1 | Two exact dual minima | `Metallic.shortest_even`, `Metallic.shortest_odd`, `Metallic.R2_even`, `Metallic.R2_odd` |
| 8.2 | Both parity limits and order in the digit | `Metallic.exponent_limits`, `Metallic.monotone_rates`, `Metallic.sep_limits` |
| 9.1 | Reduced basis, covering radius, strict mesh bound | `Covering.exists_reduced`, `Covering.Basis.covering_radius`, `Covering.Basis.mesh_sq`, `Covering.strict_mesh` |
| 9.2 | Metallic mesh formulas | `Metallic.ratio_even`, `Metallic.ratio_odd`, `Metallic.ratio_odd_limit` |
| 10.1 | Uniform mesh bound | `Covering.reduced_lower`, `Covering.bounded_mesh` |
| 10.2 | Factor \(1/2\) for both normalized error limits | `Analytic.universal_rate`, `CF.Prefixes.rate_kappa` |
| 10.3 | Strict joint dominance over pure periods | `CF.Prefixes.frequent_bounds`, `CF.ones_pair`, `CF.golden_dominates` |
| 10.4 | Finite minimum over every digit position | `CF.minima`, `CF.metallic_min` |
| 10.5 | Bounded digits including trailing ones | `CF.bounded_minima`, `CF.word_mesh`, `CF.Prefixes.kappa_lower`, `CF.Prefixes.rate_lower_bound`, `CF.Prefixes.sep_lower_bound` |
| 11.1 | Full periodic limits in both norms | `Window.periodic_error_limit`, `Window.periodic_alt_error_limit`, `Window.limit_lower`, `Window.constant_reverse`, `Window.constant_rotate` |
| 11.2 | Averaging over all periodic prefixes | `CF.cost_limit`, `CF.mean_rotate` |
| 11.3 | Continuous absolutely summable observable | `Window.observable_continuous`, `Window.observable_absolute` |
| 11.4 | Exact telescope with bounded remainder | `Window.block_sum`, `Window.remainder`, `Window.word_bound` |
| 11.5 | Explicit comparison for the two normalizations | `Window.explicit_comparison` |
| 11.6 | Wrapped and reflected discrepancy constants | `Window.wrapped_limit`, `Window.reflected_limit`, `Window.discConst_reverse`, `Window.discConst_rotate` |

Other verified steps include the exact signs for either representative, the continuant cut and its failed square-root inference, the two metallic roots, the logarithmic period-matrix growth rate, and the examples at the end of the paper. Their names are indexed in `Verification/References.md`.

## Interpretation and limits

The formal objects include actual integrals, suprema and infinite sums. The main arithmetic criterion takes the Markov equation and the path construction as its starting point. It does not assume the originally disputed discrepancy or partial-quotient estimates. The project uses a sufficient \(100k\) bound. It does not assert that this bound is sharp.

Lean checks the precise formal propositions. The correspondence between the English prose and these propositions was reviewed manually. The automated reference test checks names and types, and cannot prove that an English sentence translates to the intended proposition. The bibliography and attribution of priority are outside the kernel audit. The revised manuscript makes no priority claim.

To reproduce the checks from a populated project directory run `bash verify.sh`. On a new machine, use the pinned toolchain and run `lake exe cache get` first. The source ZIP excludes the local dependency cache. Run `python3 Verification/independent.py` separately for the supplemental tests. These require NumPy.

