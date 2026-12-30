module

public import QMC.MetalLimit

@[expose] public section

/-! The exact closed form of the metallic continuants, including m = 0. -/
noncomputable section
namespace QMC.Metallic

def dominant (a : ℤ) : ℝ := ((a:ℝ) + √((a:ℝ)^2+4)) / 2

theorem root_power {a : ℤ} {x : ℝ} (hx : x^2 = a*x + 1) (m : ℕ) :
    x^(m+1) = (Q a m:ℝ)*x + P a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x (m+1),ih,Q_next,P_next,Int.cast_add,Int.cast_mul]
    linear_combination (Q a m:ℝ) * hx

theorem binet (a : ℤ) (m : ℕ) :
    (Q a m:ℝ) = (dominant a ^ (m+1) - ((-dominant a)⁻¹)^(m+1)) /
      √((a:ℝ)^2+4) := by
  let y := ((a:ℝ) - √((a:ℝ)^2+4)) / 2
  have hd : 0 < (a:ℝ)^2+4 := by positivity
  have hs := Real.sq_sqrt hd.le
  have hx : dominant a ^ 2 = (a:ℝ) * dominant a + 1 := by
    unfold dominant
    linear_combination hs / 4
  have hy : y^2 = (a:ℝ) * y + 1 := by
    unfold y
    linear_combination hs / 4
  have hi : (-dominant a)⁻¹ = y := by
    apply inv_eq_of_mul_eq_one_right
    unfold y dominant
    linear_combination hs / 4
  rw [hi,root_power hx,root_power hy,eq_div_iff (Real.sqrt_pos.mpr hd).ne']
  unfold dominant y
  ring

end QMC.Metallic
