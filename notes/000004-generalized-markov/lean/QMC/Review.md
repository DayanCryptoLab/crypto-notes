# Review of the 30-page arXiv manuscript

The review concerns the English manuscript *Bounded Continued Fractions and Two-Dimensional Quasi-Monte Carlo Integration* with Main Theorem 1.1 on page 2. Page and theorem numbers below apply to both the submitted 30-page copy and the reviewed copy. The earlier 32-page paper had a different layout.

## 1. Mathematical findings

**No counterexample or error invalidating a central conclusion was found.** There is one point where the introductory formulation merits a stronger written justification. The reviewed copy supplies it and preserves the exponent, coefficient and criterion.

### Pages 2 and 15, Main Theorem 1.1 and Theorem 6.3

The introduction says that the comparison is valid on every path. The original proof gives (6.1) and (6.2) at every nonroot vertex, but invokes \(L=\log N\ge160\) in its last step for (6.3). That argument establishes the asymptotic comparison and suffices for the sequence criterion. To give a single explicit pair of constants covering even the smallest moduli, use the following argument.

For \(N\ge2\) and \(0<g<N\) coprime to \(N\), Corollary 3.3 and Theorem 3.6 give
\[
 4\pi^4(V-5/54)
 =N^2E_2+\frac{2}{27}\pi^2(\pi^2-9)\ge2L .
\]
By (5.2), for every such fraction,
\[
 D^2-\big(s(g,N)+3/4\big)^2
 =\tfrac34(V-5/54)+\tfrac1{72N^2}
 \ge\frac{3L}{8\pi^4}\ge\frac{L}{1024}.
\]
This is a lower bound even for the variance. Now let \(b=(k-3)H/6\) on the tree. Since \(1+L\le3L\), (6.1) gives \(|D^2-b^2|\le3R_k L\). Setting \(T=L+36b^2\) yields
\[
 \frac{T}{1060+110592R_k}\le D^2\le (1+3R_k)T .
\]
Indeed \(T\le36D^2+(1+108R_k)L\) and \(L\le1024D^2\). This is the uniform comparison claimed on page 2. The threshold in the separate digit estimates of Theorem 6.2 is unchanged.

For every **fixed** integer \(k\ge4\) and \(N\to\infty\), the ordinary root mean square error has optimal order exactly when \(|H|=O(\sqrt{\log N})\). At \(k=3\) the score term vanishes. For \(k\ge4\), the all-\(L\) and all-\(R\) paths in Corollary 6.4 give the two rates \(\sqrt{\log N}/N\) and \((\log N)/N\), respectively. Reflection with multiplicity gives the optimal order for all fixed \(k\ge3\). The constants may depend on \(k\).

### Other mathematical checks

| Pages | Result of checking |
|---|---|
| 3, 9–11 | The score recurrence and the telescoping drift give \(s(g,N)=(k-3)H/6+O_k(1)\). The alternating sum starts with a minus, so its leading term is \(-2(k-3)H\). |
| 4–8 | Both weight conventions, the axis terms, Euclidean strip argument, threshold counterexample, and the Bernoulli and sine normalizations agree. |
| 11–14 | The first moments are \(s(g,N)+3/4\) and \(3/2\). Formulas (5.1)–(5.3) agree with direct integration, including the extra \(1/(8N^2)\) for even \(N\) in (5.3). The error denominators are \(N\) and \(2N\). |
| 16–17 | The all-\(R\) expansion has odd length at every positive depth. On the all-\(L\) path for \(k\ge4\), odd length occurs at residues \(0,1,2\) modulo 6. Parity alone cannot decide optimality. |
| 18–25 | The sign in the reversal map, the factor \(1/2\) from taking the square root of the analytic error, both norm minima, the mesh formula and the common indices in Theorem 10.3 agree. The optimization is over purely periodic expansions. |
| 26–30 | The window argument accommodates final digits equal to one. The averaging step includes incomplete final periods, so the two normalized squared-error limits concern all prefixes. The periodic and reflected discrepancy constants differ by a factor of \(\sqrt2\) before size normalization. |

## 2. Exposition, references and production

- **Page 2.** Equation (1.1) now makes integrality of \(k\) explicit. The paragraph below the main theorem states that \(\Delta_{P^\pm}\) counts both copies at coincident points and subtracts \(2Nuv\). Section 5 already used this convention correctly.
- **Page 3.** Borda's pointwise comparisons and sequence criteria now have separate citations. The text identifies the bound on \(H\) used when the mean is squared. For \(k=4,N=11,g=4\), the four points in the lower-left quarter have indices \(0,1,3,4\).
- **Page 15.** The proof supplies the all-moduli comparison above and identifies its Lean declarations. The sign change preserves the criterion.
- **Page 22.** The proof of Theorem 9.1 now expressly minimizes over the union of the two axes. Their individual minima in the basis coordinates are \(A\) and \(C\).
- **Page 30.** The bibliography uses a slightly larger font to avoid a pdfTeX font-expansion warning. The original rendered correctly. The reviewed paper compiled in three passes without warnings, missing characters or overfull boxes.
- **Byline.** No author was listed in the supplied source. The reviewed copy leaves the byline blank. Add the approved author details before a named submission.

### Literature checks

1. [Nagel and Pillichshammer, arXiv:2611.27627v1](https://arxiv.org/html/2611.27627v1), Theorems 4 and 7. Their notation is \((N,a,b)=(N,y,x)\). The positive congruence agrees with the present choice. Their sharp digit bound is \(k-1\). Their extreme and periodic discrepancy results cover every fixed \(k\ge3\), and the star conclusion in Theorem 7 is stated for \(k=3\). This motivates the question investigated here.
2. [Borda, published version](https://doi.org/10.1007/s10231-024-01440-4), Proposition 8 and Theorem 5. Proposition 8 gives the pointwise comparisons and Theorem 5 gives the optimality criteria. Exchanging the two axes preserves the anchored discrepancy. Reflection already has optimal order by combining this comparison with the earlier sharp digit bound.
3. [Hinrichs, Kritzinger and Pillichshammer](https://doi.org/10.4064/aa200520-22-12). The publisher record confirms the bibliographic details. The sine formula and Theorem 10 attribution were checked against the formula explicitly reproduced in Section 2 of Nagel and Pillichshammer. The original journal text was behind a paywall.
4. The other three background entries were cross-checked against the bibliography of Nagel and Pillichshammer. This is a check of the cited results and sources, without a claim of exhaustive historical priority.

## 3. Verification and reproduction

The original library of 70 modules and its root passed a fresh build and kernel replay. The revised library adds one module, QMC.Introduction. All 71 modules and the root passed the Lean kernel replay. The audit counted 2,008 declarations, including 1,650 theorem declarations and generated auxiliaries. The only transitive axioms were propext, Classical.choice and Quot.sound. All 279 distinct names cited by the reviewed TeX source resolved and elaborated.

The supplemental exact checks used integer counts in grid cells and rational integration, independently of the pairwise kernel proof. They passed for all 19,947 reduced fractions with \(2\le N\le256\), including 6,717 cases with even modulus. Direct integration over the endpoints of wrapped rectangles passed for all 711 reduced fractions through \(N=48\). The finite minimum checks covered 39,894 words, including both expansions of each fraction. The drift checks covered 42,966 labeled paths at depths 1 through 10 for 21 values of \(k\). An independent enumeration of all nonroot solutions through \(N=10,000\) at those parameters agreed with the 101 distinct tree vertices counted with their parameter.

The archive contains the paper, source code, the verification log, a map of theorem names and the independent test script. Run Bash on verify.sh with the pinned dependencies, then run Python on Verification/independent.py with NumPy installed for the expanded tests. The finite tests are cross-checks. Lean verifies the formal statements and proofs. The connection to the exposition, bibliographic accuracy and the interpretation of previous work require separate review.

The TeX distributed with the original 30-page paper reproduced every page at 144 dpi. The reviewed copy retains all 84 original label numbers, pages and destination names. Its 179 internal links resolve, all 23 fonts are embedded and every page is monochrome. The visible changes are confined to pages 2, 3, 15, 22 and 30.
