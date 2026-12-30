module

public import QMC.WindowWord

@[expose] public section

/-! Signed reversal exchanges the two directional correction terms. -/
noncomputable section

namespace QMC.Window
open QMC.Periodic QMC.CF

variable {N g : ℕ} {s : ℝ} {w : List ℤ}

def product (s : ℝ) (i j : ℕ) := weight s (i:ℤ) * weight s (j:ℤ)

theorem mass_weighted (s : ℝ) (hw : Good w) :
    mass (denom w) (numer w) s = weighted (q w) (p w) (product s) := by
  ext z
  have he := QMC.Quadrature.freq_iff (denom w) (numer w) z
  rw [den_cast hw,num_cast hw] at he
  unfold mass weighted
  rw [if_congr he rfl rfl]
  simp [product,weight]

theorem scaled_reverse (s : ℝ) (hw : Good w) : scaled s w.reverse = scaled s w := by
  have he := reversal_tsum w (product s)
  have he' : Function.swap (product s) = product s := by
    ext i j
    exact mul_comm _ _
  rw [he'] at he
  rw [scaled,scaled,errorSq,errorSq,mass_weighted s hw.reverse,mass_weighted s hw,
    he,show denom w.reverse = denom w by simp [denom,q_reverse]]

def correction (N g : ℕ) (s : ℝ) (I : Point → ℤ) (z : Point) :=
  mass N g s z * weight s (I z)

theorem correction_reverse (s : ℝ) (hw : Good w) :
    ∑' z, correction (denom w.reverse) (numer w.reverse) s Prod.fst z =
      ∑' z, correction (denom w) (numer w) s Prod.snd z := by
  let W := fun i j : ℕ => product s i j * weight s (j:ℤ)
  have he := reversal_tsum w W
  have h₁ : correction (denom w.reverse) (numer w.reverse) s Prod.fst =
      weighted (q w.reverse) (p w.reverse) (Function.swap W) := by
    ext z
    rw [correction,mass_weighted s hw.reverse,weighted,weighted]
    split
    · simp only [Function.swap,W,product,weight,Int.natAbs_natCast]
      ring
    · rw [zero_mul]
  have h₂ : correction (denom w) (numer w) s Prod.snd = weighted (q w) (p w) W := by
    ext z
    rw [correction,mass_weighted s hw,weighted,weighted]
    split
    · simp only [W,weight,Int.natAbs_natCast]
    · rw [zero_mul]
  rw [h₁,h₂,he]

theorem weight_le (hs : 1 < s) (k : ℤ) : weight s k ≤ 1 := by
  have h : 1 ≤ ((max 1 k.natAbs : ℕ):ℝ)^s := by
    apply Real.one_le_rpow _ (by linarith)
    exact_mod_cast (le_max_left 1 k.natAbs)
  rw [weight,div_le_iff₀ (by positivity)]
  simpa only [one_mul] using h

theorem correction_summable (N g : ℕ) (hs : 1 < s) (I : Point → ℤ) :
    Summable (correction N g s I) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (mass_sum N g hs)
  · exact fun z => mul_nonneg (mass_nonneg N g s z) (by unfold weight; positivity)
  · exact fun z => mul_le_of_le_one_right (mass_nonneg N g s z) (weight_le hs _)

theorem difference_weight (hs : 1 < s) (k : ℤ) :
    weight s k - altWeight s k ≤ weight s k * weight s k := by
  by_cases hk : k = 0
  · subst k
    simp [weight,altWeight,Real.zero_rpow (by linarith : s ≠ 0)]
  have hk' : 1 ≤ k.natAbs := by omega
  have ha : weight s k - altWeight s k = weight s k * altWeight s k := by
    rw [weight,altWeight,max_eq_right hk']
    have h : 0 < (k.natAbs:ℝ)^s := Real.rpow_pos_of_pos (by positivity) _
    field_simp
    ring
  rw [ha]
  exact mul_le_mul_of_nonneg_left (compare_weight hs k).1 (by unfold weight; positivity)

theorem difference_mass (N g : ℕ) (hs : 1 < s) (z : Point) :
    mass N g s z - altMass N g s z ≤
      correction N g s Prod.fst z + correction N g s Prod.snd z := by
  simp only [correction,mass,altMass]
  split
  · have hp (k : ℤ) : 0 ≤ weight s k := by unfold weight; positivity
    have h1 := mul_le_mul_of_nonneg_right (difference_weight hs z.1) (hp z.2)
    have h2 := mul_le_mul_of_nonneg_right (difference_weight hs z.2) (hp z.1)
    have h3 := mul_nonneg (sub_nonneg.mpr (compare_weight hs z.1).1)
      (sub_nonneg.mpr (compare_weight hs z.2).1)
    linarith
  · simp

end QMC.Window
