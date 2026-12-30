module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! # Squared star discrepancy before normalizing by the number of points
The index set labels a multiset of points, so coincident points count separately.
-/
namespace QMC.Star

noncomputable section

def D2 {ι : Type*} (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (∑ i ∈ s,
    ((if x i < u then 1 else 0 : ℝ) * (if y i < v then 1 else 0 : ℝ) - u*v))^2

def moment (x : ℝ) : ℝ := (1-x^2)/2 - 1/3

def kernel (x y : ℝ) : ℝ := 1 - max x y - (1-x^2)/2 - (1-y^2)/2 + 1/3

def pair (a b k c d l : ℝ) : ℝ := k*l + (k+l)/3 + (a+b)*l+(c+d)*k + a*d+b*c

end
end QMC.Star

