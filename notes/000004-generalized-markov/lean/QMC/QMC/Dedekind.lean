module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Symmetric Dedekind sums on an integer grid -/
namespace QMC.Markov

noncomputable def saw (N r : ℕ) : ℝ :=
  if r % N = 0 then 0 else ((r % N : ℕ) : ℝ) / N - 1/2

noncomputable def dedekind (N a b : ℕ) : ℝ :=
  ∑ r ∈ Finset.range N, saw N (a*r) * saw N (b*r)

noncomputable def s (g N : ℕ) : ℝ := dedekind N 1 g

end QMC.Markov
