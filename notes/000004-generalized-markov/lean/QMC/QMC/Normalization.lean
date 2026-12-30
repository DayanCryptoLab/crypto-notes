module

public import QMC.Anchored
public import QMC.Quadrature
public import QMC.Reversal

@[expose] public section

/-! # Agreement of points, weights and normalizations between sections -/

noncomputable section
namespace QMC.Quadrature
open Filter Topology

variable {W : Weight} {b : Coeff} {N g i : ℕ}

/-- Uniform convergence on the entire plane, hence also on the unit square. -/
theorem series_uniform (hw : ∀ h, 0 ≤ W h) (hs : Summable W) (hb : ball W b) :
    TendstoUniformly (fun s : Finset Index => fun x : ℝ × ℝ =>
      ∑ h ∈ s, b h * χ h.1 x.1 * χ h.2 x.2) (series b) atTop :=
  tendstoUniformly_tsum (f := fun h (x : ℝ × ℝ) => b h * χ h.1 x.1 * χ h.2 x.2)
    (ball_summable hw hs hb) (fun h x => by simp)

/-- Agreement of the fractional-part and discrete residue representatives. -/
theorem point_star (hi : i < N) (g : ℕ) :
    point N g i = (Star.point N 1 i, Star.point N g i) := by
  rw [point, Star.point, Star.point,one_mul,Nat.mod_eq_of_lt hi,Int.cast_natCast,
      ← Nat.cast_mul,Int.fract_div_natCast_eq_div_natCast_mod]

theorem point_opp (hi : i < N) (g : ℕ) :
    point N (-(g:ℤ)) i = (Star.point N 1 i, Star.point N (Star.opp N g) i) := by
  have hn : 0 < N := by omega
  obtain ⟨k,hk⟩ := Star.opp_add hn g
  have he : (Star.opp N g : ℝ)*i/N = (-(g:ℤ):ℝ)*i/N+(↑(k*i : ℕ):ℝ) := by
    have hk' : (g:ℝ) + Star.opp N g = N*(k:ℝ) := by exact_mod_cast hk
    push_cast
    field_simp
    linear_combination (i:ℝ)*hk'
  rw [← point_star hi,point,point,Int.cast_natCast,he,Int.fract_add_natCast,Int.cast_neg]

end QMC.Quadrature

namespace QMC.CF

theorem valid_numerator {w : List ℤ} (hw : Good w) (hn : 1 < q w) :
    0 < p w ∧ p w < q w := by
  cases w with
  | nil => simp at hn
  | cons a w =>
    rw [(prepend ..).1,(prepend ..).2]
    have hq := q_pos hw.tail
    refine ⟨hq,?_⟩
    have ha := hw a List.mem_cons_self
    have h := mul_le_mul_of_nonneg_right ha hq.le
    cases w with
    | nil => simp [(prepend ..).2] at hn ⊢; omega
    | cons b v =>
      have hp : 0 < p (b::v) := by rw [(prepend ..).1]; exact q_pos hw.tail.tail
      omega

end QMC.CF

namespace QMC.Anchored
open MeasureTheory QMC.Star Set

theorem one_ball : ball (fun _ => 1) := by
  refine ⟨memLp_const _,?_⟩
  have h : (∫ _x, (1:ℝ) ∂ν) = 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simp
  simpa only [one_pow,mul_one,h] using
    (integral_prod_mul (μ := ν) (ν := ν) (fun _ => (1:ℝ)) (fun _ => (1:ℝ))).le

theorem primitive_one {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    primitive (fun _ => 1) (x,y) = (1-x)*(1-y) := by
  simp only [primitive,window,mul_one]
  rw [integral_prod_mul (hit x) (hit y),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    (avg_hit hx).value,(avg_hit hy).value]

end QMC.Anchored
