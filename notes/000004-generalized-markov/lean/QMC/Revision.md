# From the submitted manuscript to the verified revision

The left column follows the numbering in the submitted Chinese manuscript. The English paper uses new section and equation numbers. The original file is preserved separately. The proof library concerns the revised statements.

## Reading the main result

Write the solution as \(1\le x\le y<N\), and take \(0<g<N\) with \(yg\equiv x\pmod N\). The original coordinate order was \((N,a,b)=(N,y,x)\). The depth of \((1,1,1)\) is zero. Thus the old branch index \(m\) is the new depth \(t=m+1\). The signed count starts from three zeros. Whenever a coordinate changes, negate the three counts, add one to the changed count, and reorder with the coordinates. The count at the maximum is \(H\). This gives an arithmetic test that can be evaluated from a path without computing discrepancy.

For any fixed integer \(k\ge3\), on every sequence of solutions with \(N\to\infty\), the ordinary unnormalized squared star discrepancy satisfies
\[
 D^2\asymp_k \log N+(k-3)^2 H^2,\qquad
 D^2=\frac{(k-3)^2H^2}{36}+O_k(1+\log N).
\]
In particular the normalized order \(\sqrt{\log N}/N\) holds for \(k=3\) and holds for \(k\ge4\) precisely when \(|H|=O(\sqrt{\log N})\). Both orders occur at odd lengths for every fixed \(k\ge4\). The reflected multiset has normalized order \(\sqrt{\log N}/(2N)\) for every fixed \(k\). All estimates are for two-dimensional rules. Dependence on \(k\) matters if it varies with the sample size.

## Decisions by original equation and claim

| Original | Disposition in the English revision |
|---|---|
| Title, abstract, Table 1 | State the new criterion and the direction of the analytic exponent. Omit claims of priority, exhaustive comparison with the literature and application speedups. |
| (1)–(3) | Keep the product and determinant convention. Section 7 uses the nonnegative right tail \(T\), including \(T=0\) for the exact finite fraction. The infinite complete quotient is unnecessary at a terminal digit. |
| (4)–(6) | Distinguish the true modular inverse from the numerator of a reversed word. A reversed word ending in 1 need not be canonical. The denominator growth rate follows from the fixed point of one period in Section 11. |
| (7)–(10) | Keep the metallic recurrence and dual lattice. Sections 7–9 justify the Euclidean torus distance, reduction and covering formulas. The Gram cross term is chosen nonnegative by changing one basis sign. Equality in the hexagonal bound is impossible at a finite integer grid. |
| (11) | Use the actual four-endpoint integral for wrapped rectangles. The finite sine identity is retained in Corollary 3.7. The Bernoulli sum \(V\) includes the constant \(1/9\) and identifies the same finite quantity by a direct integral argument. |
| (12)–(14) | Separate the product weights \(\max(1,|h|)^{-s}\) and \((1+|h|^s)^{-1}\). The two squared errors are different at finite size. Section 2 proves the supremum is attained from a summable nonnegative Fourier weight. A coordinate swap also swaps unequal weights. |
| (15) | Use the canonical Euclidean digits, starting the alternating sum with a minus sign. Reflected points are a multiset, with every coincidence counted twice. The tent operation gives a different quadrature even for \(N=3\). |
| (16)–(19), Lemma 3.2 | Keep the two Vieta moves. Only the branch that retains the coordinate 1 has the proposed linear recurrence. For \(k=4\), branch A reaches \(131\), whereas the proposed recurrence gives \(41\). At \(36/131\) the alternating sum is \(-2\). Even at \(k=3\), the prescribed generator \(3/5\) has three digits and alternating sum \(-2\). |
| (20)–(22), Lemma 3.1 | Keep the exact branch B digits and alternating sum. The revised determinant invariant proves the generator congruence and two Euclidean divisions give the inductive step. This also works for the positive generator at \(k=3\). |
| (23), Theorem 3.3 | Preserve the leading quadratic term on B. Replace the parity claim with the signed-count criterion for every path. Section 6 includes the exact parity cycle on A and two odd-length sequences of different orders at the same \(k\). Section 4 proves a sufficient digit bound \(100k\) without importing a sharp bound from the literature. No sharpness of this auxiliary constant is claimed. |
| (24), Theorem 3.4 | The coefficient of \(V\) is \(1/2\). The exact remainder is \(29/12-1/(24N^2)+[2\mid N]/(8N^2)\). The anchored theorem specifies real rectangle primitives with zero upper faces and an \(L_2\) density ball. No equivalence to the Baker transformation is used. |
| (25), Lemma 4.1 | Keep the product inequality. Its purported square-root consequence fails at \(2/7=[0;3,2]\). The exact split formula is in Section 7. |
| (26)–(28), Theorem 4.2 | Keep a lower bound for each convention. Replace both upper bounds. Section 3 includes both axes, all Euclidean strips and the infinite tail. The fraction \(2/3\) disproves both original upper bounds for smoothness just above \(1/2\). |
| Corollary 4.3 | A fixed square of side proportional to \(\sqrt N\) contains a bounded number of dual vectors under a fixed digit cap. Each contributes \(O(N^{-2r})\) to the squared error. The proof uses separation and gives no universal limiting integral for the middle region. |
| (29)–(30), Theorem 5.1 | Reversal of a length-\(n\) word acts by the signed coordinate change \((x,y)\mapsto((-1)^{n-1}y,x)\). Unsigned transposition gives the actual inverse. Section 11 proves existence, positivity and cyclic and reversal invariance of the limits for both mixed norms. It treats all prefix lengths. |
| (31)–(32), Theorem 5.2 and Corollary 5.3 | Keep the divisibility law for the repeated block \((A,c,A)\). For a period of length \(p\) ending in \(c\), \(m=2jp-1\) gives an explicit set of density \(1/(2p)\). The exponent bound along these indices is \(1/\sqrt c\). No claim of an exhaustive set of indices or a bound \(2/\sqrt\lambda\) remains. |
| (33)–(37), Theorem 6.1 | Keep the norm inequalities with a common-minimizer equality condition. Replace the arbitrary-basis argument by a summable pointwise majorant. The logarithm of the error has leading term \(-(-\log\omega)M_1/2\). Take lower and upper limits separately. The factor \(1/2\) is required because the dual sum equals the square of the error. |
| (38)–(41), Theorem 6.2 | Keep the closed form, exact minima and finite minimum representation. Write \(p=P_k,\ q=Q_k,\ S=aq+2p\). The corrected odd numerator is \(P_{2k+1}=pS+(-1)^k\). At \(a=2,k=1\) the convergent is \(5/12\). The minimum over digit positions is also proved for arbitrary finite positive words. |
| (42)–(44), Theorem 6.3 | Keep \(\kappa=2(a^2+4)^{-1/4}\) as a geometric lower limit. The lower limit of the error exponent is \(\kappa/2\). A larger exponent gives faster normalized decay. The odd and even limits differ. Section 9 also gives the two mesh formulas. |
| Figures 1–4 and Tables 2–5 | Replace illustrative charts, inconsistent indices and speedup recommendations with analytic conclusions and exact finite checks. In particular, the displayed denominators for digits 2, 3 and 5 in the original Table 3 correspond to indices 16, 12 and 8. Different sample sizes cannot establish an exponent ordering. The revised Pareto theorem ranges over all pure periods and maximizes two lower limits. |
| Original Section 7 and references | Keep recommendations tied to the proved function classes and objectives. No claim about arbitrary trading, graphics or high-dimensional workloads remains. Bibliographical context, historical priority and the open problems are outside the formal theorem set. |

## Proof entry points

The proof of the full-tree result goes through `QMC.Markov.reachable`, `Path.separation`, `reciprocity`, `Path.drift_budget`, `Path.star_estimate` and `Family.criterion`. Its integral inputs are `QMC.Star.periodic_D2_eq`, `raw_eq` and `sym_eq`. The two odd-length witnesses are in `QMC.Markov.odd_families`. See `Verification/References.md` for the complete cross-reference from named declarations to TeX lines and Lean sources.

