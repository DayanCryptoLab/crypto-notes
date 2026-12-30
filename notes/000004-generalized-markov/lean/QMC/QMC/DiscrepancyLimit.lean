module

public import QMC.PeriodicLimit
public import QMC.Signs

@[expose] public section

/-! # Full-sequence constants for wrapped and reflected discrepancy -/
noncomputable section
namespace QMC.Window
open QMC.CF QMC.Star Filter Topology Real Finset

variable {w : List ℤ}

def wrapped (v : List ℤ) :=
  periodicD2 (range (denom v)) (point (denom v) 1) (point (denom v) (numer v))

def reflectedSq (v : List ℤ) := sym (denom v) (numer v)
def discConst (w : List ℤ) := limitError 2 w / (2 * π^2)

theorem discConst_pos (hw : Good w) (hl : 0 < w.length) : 0 < discConst w :=
  div_pos (constant_pos (by norm_num) hw hl) (by positivity)

theorem discConst_reverse (hw : Good w) (hl : 0 < w.length) :
    discConst w.reverse = discConst w := by
  rw [discConst,constant_reverse (by norm_num) hw hl,discConst]

theorem discConst_rotate (u v : List ℤ) (hu : Good u) (hv : Good v)
    (hl : 0 < (u ++ v).length) : discConst (u ++ v) = discConst (v ++ u) := by
  rw [discConst,constant_rotate _ u v hu hv hl,discConst]

theorem log_grows (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n => log (denom (periodic w n))) atTop atTop := by
  apply tendsto_log_atTop.comp
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro n
  have h := q_growth (hw.periodic_good n)
  rw [periodic_length hl,← den_cast (hw.periodic_good n)] at h
  exact_mod_cast h

theorem wrapped_scaled (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n => wrapped (periodic w n) / log (denom (periodic w n)))
      atTop (𝓝 (limitSq 2 w / (4*π^4))) := by
  have ht := (log_grows hw hl).const_div_atTop (4*π^4/9-2*π^2/3)
  have hu := ((periodic_limit (by norm_num : (1:ℝ)<2) hw hl).add ht).div_const (4*π^4)
  rw [add_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hf := hw.periodic_good n
  obtain ⟨hp,hq⟩ := num_lt hf (by rwa [periodic_length hl])
  simp only [scaled, rpow_two, wrapped, periodic_D2_eq (den_pos hf) (num_den_coprime hf),
    V_eq_periodic, Periodic.V_eq hp hq (num_den_coprime hf),← add_div]
  have h₁ : (1:ℝ) < denom (periodic w n) := by exact_mod_cast (show 1 < denom (periodic w n) by omega)
  have h₂ := log_pos h₁
  field_simp
  ring

theorem wrapped_limit (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n => √(wrapped (periodic w n)) / √(log (denom (periodic w n))))
      atTop (𝓝 (discConst w)) := by
  have ht := (wrapped_scaled hw hl).sqrt
  rw [sqrt_div (by linarith [limit_lower (by norm_num : (1:ℝ)<2) hw hl] : 0 ≤ limitSq 2 w),
    show 4*π^4 = (2*π^2)^2 by ring, sqrt_sq (by positivity)] at ht
  apply ht.congr'
  filter_upwards [(log_grows hw hl).eventually (eventually_ge_atTop 0)] with n hn
  exact sqrt_div' _ hn

theorem reflected_limit (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n => √(reflectedSq (periodic w n)) / √(log (denom (periodic w n))))
      atTop (𝓝 (discConst w / √2)) := by
  have h1 := (wrapped_scaled hw hl).div_const 2
  have h2 := h1.add ((log_grows hw hl).const_div_atTop 3)
  rw [add_zero] at h2
  have h : Tendsto (fun n => reflectedSq (periodic w n) / log (denom (periodic w n)))
      atTop (𝓝 (limitSq 2 w / (4*π^4) / 2)) := by
    have he : ∀ᶠ n in atTop,
        let v := periodic w n
        wrapped v / 2 ≤ reflectedSq v ∧ reflectedSq v ≤ wrapped v / 2 + 3 := by
      apply Eventually.of_forall
      intro n
      dsimp only
      have hf := hw.periodic_good n
      have hp := den_pos hf
      have hp' : (1:ℝ) ≤ denom (periodic w n) := by exact_mod_cast hp
      have ht : 1 ≤ (denom (periodic w n):ℝ)^2 := by nlinarith
      rw [reflectedSq,sym_eq hp (num_den_coprime hf),wrapped,periodic_D2_eq hp (num_den_coprime hf)]
      have ha : 0 ≤ 1/(24*(denom (periodic w n):ℝ)^2) := by positivity
      have hb : 1/(24*(denom (periodic w n):ℝ)^2) ≤ 1/24 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hd : 1/(8*(denom (periodic w n):ℝ)^2) ≤ 1/8 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hx : 0 ≤ 1/(8*(denom (periodic w n):ℝ)^2) := by positivity
      split <;> constructor <;> linarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    · filter_upwards [he,(log_grows hw hl).eventually (eventually_ge_atTop 0)] with n hn hn'
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right hn.1 hn'
    · filter_upwards [he,(log_grows hw hl).eventually (eventually_ge_atTop 0)] with n hn hn'
      rw [div_right_comm (wrapped _), ← add_div]
      exact div_le_div_of_nonneg_right hn.2 hn'
  have ht := h.sqrt
  have h0 : 0 ≤ limitSq 2 w := by linarith [limit_lower (by norm_num : (1:ℝ)<2) hw hl]
  rw [sqrt_div (by positivity),sqrt_div h0,show 4*π^4 = (2*π^2)^2 by ring,
    sqrt_sq (by positivity)] at ht
  apply ht.congr'
  filter_upwards [(log_grows hw hl).eventually (eventually_ge_atTop 0)] with n hn
  exact sqrt_div' _ hn

end QMC.Window

namespace QMC.Window
open QMC.CF QMC.Star Real Finset

/-- Finite invariance even if the reversed word ends in a 1. -/
theorem wrapped_reverse {w : List ℤ} (hw : Good w) : wrapped w.reverse = wrapped w := by
  by_cases h : 2 ≤ w.length
  · have hv (u : List ℤ) (hu : Good u) (hl : 2 ≤ u.length) :
        scaled 2 u = 4 * π^4 * (wrapped u - 1/9) + 2 * π^2 / 3 := by
      obtain ⟨hp,hq⟩ := num_lt hu hl
      rw [scaled, rpow_two, wrapped, periodic_D2_eq (den_pos hu) (num_den_coprime hu),
        V_eq_periodic, Periodic.V_eq hp hq (num_den_coprime hu)]
    have he := scaled_reverse 2 hw
    rw [hv _ hw.reverse (by simpa), hv _ hw h, add_left_inj] at he
    linarith only [mul_left_cancel₀ (by positivity : 4*π^4 ≠ 0) he]
  · have hr : w.reverse = w := by
      match w with
      | [] => rfl
      | [_] => rfl
      | _::_::_ => simp at h
    rw [hr]

end QMC.Window

namespace QMC.Examples
open QMC.Star Finset

/-- The printed reflected multiset and the tent-transformed rule already
differ at N=3 on the upper-anchored primitive of the density 1. -/
def f (x y : ℝ) := (1-x)*(1-y)
def tent (y : ℝ) := 1 - |2*y-1|

theorem tent_example :
    (∑ i ∈ range 3, (f (point 3 1 i) (point 3 1 i) +
      f (point 3 1 i) (point 3 2 i))) / 6 = 1/2 ∧
    (∑ i ∈ range 3, f (point 3 1 i) (tent (point 3 1 i))) / 3 = 4/9 := by
  norm_num [Finset.sum_range_succ, point, f, tent, abs_of_nonneg, abs_of_neg]

theorem unsigned_example :
    (5:ℤ) ∣ -2 + 2*1 ∧ ¬ ((5:ℤ) ∣ 1 + 2*(-2)) := by decide

end QMC.Examples
