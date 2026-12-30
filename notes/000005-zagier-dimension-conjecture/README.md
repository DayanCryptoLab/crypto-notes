# 000005: Zagier's Dimension Conjecture for Double Zeta Values of Even Weight

By Shandong University, using the GLM model.

Zagier's dimension conjecture predicts that the $`\mathbb{Q}`$-space spanned by the double zeta values of even weight $`2m`$ has dimension $`m-1-\dim_{\mathbb{C}}S_{2m}(\mathrm{SL}_2(\mathbb{Z}))`$, so that the relations coming from period polynomials of cusp forms exhaust all rational relations among these values. Gangl, Kaneko and Zagier constructed these relations, and Li's computation of the depth-two graded piece of Brown's motivic algebra gives the dimension in the motivic setting; what was still missing was a direct argument that treats all convergent generators of a weight in one matrix, and a precise statement of what the passage from motivic to real values requires.

**Over Brown's motivic algebra of multiple zeta values, $`\dim_{\mathbb{Q}}\mathcal{DZ}_{2m}^{\mathfrak{m}}=m-1-\dim_{\mathbb{C}}S_{2m}(\mathrm{SL}_2(\mathbb{Z}))`$ for every $`m\ge1`$, with no unproved hypothesis. If the period map is injective on $`\mathcal{DZ}_{2m}^{\mathfrak{m}}`$, the same formula holds for the $`\mathbb{Q}`$-space $`\mathcal{DZ}_{2m}\subset\mathbb{R}`$ of real double zeta values of weight $`2m`$. The derivation is verified in Lean 4; the inputs above are explicit hypotheses of the theorems.**

The main findings:

- **One matrix for all generators.** For the $`2m-2`$ convergent generators $`Z_a=\zeta^{\mathfrak{m}}(2m-a,a)`$, $`1\le a\le 2m-2`$, Brown's odd derivations act by $`\partial_r^{\varphi}(Z_a)=M_{a,r}\,\zeta^{\mathfrak{m}}(2m-r)`$ with an explicit integer matrix $`M`$ (Theorem 3.7).
- **No extra rank.** The rank of $`M`$ equals the rank of its odd-odd block $`A^{(m)}`$ (Corollary 5.9), and $`\ker A^{(m)}`$ is the space $`W_{2m}^{\mathrm{cusp},+}`$ of restricted even period polynomials (Theorem 5.6), a space of dimension $`\dim_{\mathbb{C}}S_{2m}(\mathrm{SL}_2(\mathbb{Z}))`$.
- **The single-zeta direction.** $`\zeta^{\mathfrak{m}}(2m)`$ lies in $`\mathcal{DZ}_{2m}^{\mathfrak{m}}`$ for $`m\ge2`$, and the joint kernel of the derivations on $`\mathcal{DZ}_{2m}^{\mathfrak{m}}`$ is exactly the line $`\mathbb{Q}\cdot\zeta^{\mathfrak{m}}(2m)`$ (Proposition 3.9, Lemma 6.1).
- **Relations among double zeta values.** $`\zeta^{\mathfrak{m}}(2m)`$ and the odd-odd values span $`\mathcal{DZ}_{2m}^{\mathfrak{m}}`$ (Theorem 6.4); the endpoint combination $`\zeta^{\mathfrak{m}}(2m-1,1)+\sum_{a\in\{3,5,\dots,2m-3\}}\zeta^{\mathfrak{m}}(2m-a,a)`$ equals $`\tfrac14\zeta^{\mathfrak{m}}(2m)`$ (Theorem 6.3); the left kernel of $`A^{(m)}`$ yields the Baumard–Schneps relations (Theorem 6.5).
- **Examples.** Weights $`6`$ to $`16`$ are worked out; at weight $`12`$ the kernel is spanned by $`(1,-3,3,-1)`$ and the relation of Gangl–Kaneko–Zagier is recovered (Examples 7.1–7.3).
- **Formalization.** All steps are verified in Lean 4 (v4.36.0, Mathlib) with no `sorry` and no axiom beyond those of Lean's logic; see the section on what remains open for the scope of this statement.

## The conjecture

For $`r\ge2`$ and $`s\ge1`$, the double zeta value of weight $`r+s`$ is the convergent series

$$\zeta(r,s)=\sum_{n_1>n_2\ge1}\frac{1}{n_1^{r}n_2^{s}}.$$

For $`m\ge2`$, let $`\mathcal{DZ}_{2m}`$ be the $`\mathbb{Q}`$-space spanned by the $`2m-2`$ values $`\zeta(2m-a,a)`$, $`1\le a\le 2m-2`$, and put $`\mathcal{DZ}_2=\{0\}`$. Euler's sum formula shows that $`\zeta(2m)`$ lies in this space, and the double-shuffle relations express the values with even $`a`$ through $`\zeta(2m-1,1)`$ and the $`m-2`$ odd-odd values $`\zeta(2m-a,a)`$ with $`a\in\{3,5,\dots,2m-3\}`$. The conjecture (Zagier 1994; Gangl–Kaneko–Zagier 2006) is

$$\dim_{\mathbb{Q}}\mathcal{DZ}_{2m}=m-1-\dim_{\mathbb{C}}S_{2m}(\mathrm{SL}_2(\mathbb{Z}))\qquad(m\ge1),$$

where $`S_{2m}(\mathrm{SL}_2(\mathbb{Z}))`$ is the space of cusp forms of weight $`2m`$ for the full modular group.

The paper proves the motivic analogue. Let $`\mathcal{H}`$ be Brown's graded algebra of motivic multiple zeta values, let $`Z_a=\zeta^{\mathfrak{m}}(2m-a,a)`$ and let $`\mathcal{DZ}_{2m}^{\mathfrak{m}}`$ be their span in $`\mathcal{H}_{2m}`$; the period map sends $`Z_a`$ to $`\zeta(2m-a,a)`$. The argument builds on Brown's odd derivations $`\partial_r^{\varphi}`$ and his description of their joint kernel, on the even Eichler–Shimura isomorphism, and on the double-shuffle and endpoint identities of Gangl–Kaneko–Zagier. Its contribution is the coaction matrix for all convergent generators of a weight, the proof that the rows outside the odd-odd block do not increase the rank, and the corollaries listed above.

## The observation that explains the result

Since every $`\partial_r^{\varphi}`$ acts on the generators through the matrix $`M`$, an element $`\xi=\sum_a u_aZ_a`$ satisfies $`\partial_r^{\varphi}(\xi)=(M^{\top}u)_r\,\zeta^{\mathfrak{m}}(2m-r)`$. So $`\xi`$ is annihilated by all derivations exactly when $`u`$ lies in the kernel of $`M^{\top}`$, and on $`\mathcal{DZ}_{2m}^{\mathfrak{m}}`$ this happens only on the line $`\mathbb{Q}\cdot\zeta^{\mathfrak{m}}(2m)`$. Rank–nullity therefore gives $`\dim_{\mathbb{Q}}\mathcal{DZ}_{2m}^{\mathfrak{m}}=1+\mathrm{rank}\,M`$. The rows with $`a=1`$ or $`a`$ even annihilate $`\ker A^{(m)}`$ (Theorem 5.8), so $`\mathrm{rank}\,M=\mathrm{rank}\,A^{(m)}`$. As $`A^{(m)}`$ has $`m-2`$ columns and kernel $`W_{2m}^{\mathrm{cusp},+}`$, the result follows (Theorem 6.2):

| $`2m`$ | generators $`Z_a`$ | size of $`A^{(m)}`$ | $`\dim\ker A^{(m)}=\dim_{\mathbb{C}}S_{2m}`$ | $`\dim_{\mathbb{Q}}\mathcal{DZ}_{2m}^{\mathfrak{m}}`$ |
| :---: | :---: | :---: | :---: | :---: |
| $`12`$ | $`10`$ | $`4\times4`$ | $`1`$ | $`4`$ |
| $`14`$ | $`12`$ | $`5\times5`$ | $`0`$ | $`6`$ |
| $`16`$ | $`14`$ | $`6\times6`$ | $`1`$ | $`6`$ |

The matrix is Theorem 3.7 of the note (`BrownDerivation.lean`, `MainTheorem.lean`); the kernel identification and the rank equality are Theorems 5.6, 5.8 and Corollary 5.9 (`PeriodPolynomials.lean`, `MatrixA.lean`); the dimension formula is Theorem 6.2 (`MainTheorem.lean`).

## Where the result applies and what remains open

- **Proved without hypothesis.** The motivic dimension formula (Theorem 1.2), the containment $`\zeta^{\mathfrak{m}}(2m)\in\mathcal{DZ}_{2m}^{\mathfrak{m}}`$ for $`m\ge2`$, the odd-odd spanning theorem, the endpoint relation with coefficient $`\tfrac14`$, and the left-kernel relations. The coefficient $`\tfrac14`$ uses the odd-index sum of Gangl–Kaneko–Zagier, a proved numerical identity that includes the endpoint value $`\zeta(2m-1,1)`$.
- **Proved under a hypothesis.** For the real numbers, the formula $`\dim_{\mathbb{Q}}\mathcal{DZ}_{2m}=m-1-\dim_{\mathbb{C}}S_{2m}(\mathrm{SL}_2(\mathbb{Z}))`$ (Theorem 1.3) requires that the period map be injective on $`\mathcal{DZ}_{2m}^{\mathfrak{m}}`$; the note cites the period isomorphism as its source and does not reprove it. The statement for the concrete descending series (Section 6.3) additionally uses that the period map agrees with the series on each generator.
- **Open.** Without injectivity of the period map, the conjecture for the real numbers is not settled by this work. For example, the conjecture predicts that $`\zeta(12),\zeta(9,3),\zeta(7,5),\zeta(5,7),\zeta(3,9)`$ satisfy exactly one rational relation, the one of Gangl–Kaneko–Zagier; the motivic theorem alone does not exclude a further relation among the real numbers.
- **What Lean verifies.** The theorems in Lean take Brown's coaction data, the positivity of the period of the even endpoint sum $`Z_2+Z_{2m-2}`$, the even Eichler–Shimura isomorphism, and (for the real case) period injectivity and series compatibility as hypotheses, supplied as structure fields and parameters. `#print axioms` reports only the axioms of Lean's logic; it says nothing about these hypotheses.

## Where to find the details

- [Full note](./note.pdf) — Section 1 states the conjecture, the main theorems and the idea of the proof; Section 2 recalls the inputs; Sections 3–5 derive the coaction matrix, its odd-odd block and the identification of its kernel with cuspidal period polynomials; Section 6 proves Theorems 1.2 and 1.3 and the corollaries; Section 7 treats weights $`6`$, $`8`$, $`10`$, $`12`$ and $`16`$; Appendix A lists the Lean declarations.
- [Source files](./Lean/ZagierDZ/) — `MainTheorem.lean`: Theorems 1.2, 1.3, the series version of Section 6.3, the coaction matrix of Theorem 3.7 and Proposition 3.9; `BrownDerivation.lean`: the cut sum, the recurrence and Proposition 3.8; `MatrixA.lean`: Theorems 4.2–4.4; `PeriodPolynomials.lean`: Theorems 5.6, 5.8 and Corollary 5.9; `Examples.lean`: Examples 7.1–7.3.
- Build and check (Lean `v4.36.0`, [elan](https://github.com/leanprover/elan) required), from [`./Lean/`](./Lean/):

  ```bash
  lake build
  lake env leanchecker \
    ZagierDZ.MatrixA \
    ZagierDZ.BrownDerivation \
    ZagierDZ.PeriodPolynomials \
    ZagierDZ.MainTheorem \
    ZagierDZ.Examples

  lake env lean --stdin <<'EOF'
  import ZagierDZ
  #print axioms ZagierDZ.zagier_motivic_dimension_conjecture
  #print axioms ZagierDZ.zagier_dimension_conjecture
  #print axioms ZagierDZ.zagier_dimension_conjecture_series
  #print axioms ZagierDZ.ker_brownPartialO_strict
  #print axioms ZagierDZ.derived_euler_stuffle_two
  #print axioms ZagierDZ.actual_series_without_hg12
  #print axioms ZagierDZ.motivic_twelve_from_real
  EOF
  ```
