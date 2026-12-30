module

public import QMC.WindowExchange
public import QMC.Cesaro

@[expose] public section

/-! Existence and dihedral invariance of the normalized periodic error constant. -/

noncomputable section

namespace QMC.Window
open QMC.Periodic QMC.CF Filter Topology

variable {s : ℝ} {w : List ℤ}

/-- An error of bounded size is negligible in an average. -/
theorem average_transfer {u v : ℕ → ℝ} {L B : ℝ}
    (hu : Tendsto (fun n : ℕ => u n / (n:ℝ)) atTop (𝓝 L))
    (h : ∀ n : ℕ, |v n - u n| ≤ B) :
    Tendsto (fun n : ℕ => v n / (n:ℝ)) atTop (𝓝 L) := by
  have ht : Tendsto (fun n : ℕ => B / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop B
  have h1 := hu.sub ht
  have h2 := hu.add ht
  rw [sub_zero] at h1
  rw [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
  · intro n
    dsimp only
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (h n)).1]) (by positivity)
  · intro n
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (h n)).2]) (by positivity)

theorem growth_limit (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n : ℕ => Real.log (denom (periodic w n)) / n)
      atTop (𝓝 (mean growth w)) := by
  apply (cost_limit hw hl growth_continuous).congr
  intro n
  rw [growth_sum (hw.periodic_good n)]

theorem growth_pos (hw : Good w) (hl : 0 < w.length) : 0 < mean growth w := by
  have h : 0 < Real.log (3/2)/2 := half_pos (Real.log_pos (by norm_num))
  apply h.trans_le
  apply ge_of_tendsto (growth_limit hw hl)
  filter_upwards [eventually_ge_atTop 2] with n hn
  simpa [periodic_length hl] using
    growth_lower (hw.periodic_good n) (by rwa [periodic_length hl])

theorem scaled_limit (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n : ℕ => scaled s (periodic w n) / n)
      atTop (𝓝 (mean (observable s) w)) :=
  average_transfer (u:=fun n => cost (observable s) (periodic w n) 0 0)
    (cost_limit hw hl (observable_continuous hs))
    (fun n => word_bound hs (hw.periodic_good n))

/-- The limiting squared constant and the limiting error constant. -/
def limitSq (s : ℝ) (w : List ℤ) := mean (observable s) w / mean growth w
def limitError (s : ℝ) (w : List ℤ) := Real.sqrt (limitSq s w)

theorem normalize {u : List ℤ → ℝ} (hw : Good w) (hl : 0 < w.length)
    (hu : Tendsto (fun n : ℕ => u (periodic w n) / n)
       atTop (𝓝 (mean (observable s) w))) :
    Tendsto (fun n : ℕ => u (periodic w n) / Real.log (denom (periodic w n)))
       atTop (𝓝 (limitSq s w)) := by
  apply (hu.div (growth_limit hw hl) (growth_pos hw hl).ne').congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]

theorem periodic_limit (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n : ℕ =>
      scaled s (periodic w n) / Real.log (denom (periodic w n)))
       atTop (𝓝 (limitSq s w)) :=
  normalize (u:=scaled s) hw hl (scaled_limit hs hw hl)

theorem limit_lower (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    2 ≤ limitSq s w := by
  apply ge_of_tendsto (periodic_limit hs hw hl)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hw' := hw.periodic_good n
  obtain ⟨hp,hq⟩ := num_lt hw' (by rwa [periodic_length hl])
  have hp' : (1:ℝ) < denom (periodic w n) := by
    exact_mod_cast (show 1 < denom (periodic w n) by omega)
  rw [le_div_iff₀ (Real.log_pos hp')]
  exact log_bound_lower hp hq (num_den_coprime hw') hs

theorem limit_reverse (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    limitSq s w.reverse = limitSq s w := by
  have ht : Tendsto (fun j => j*w.length) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => Nat.le_mul_of_pos_right j hl) tendsto_id
  apply tendsto_nhds_unique _ ((periodic_limit hs hw hl).comp ht)
  apply ((periodic_limit hs hw.reverse (by simpa)).comp ht).congr
  intro j
  simp only [Function.comp_apply, periodic_reverse hl, scaled_reverse s (hw.periodic_good _),
    denom, q_reverse]

theorem limit_rotate (s : ℝ) (u v : List ℤ) (hu : Good u) (hv : Good v)
    (hl : 0 < (u ++ v).length) : limitSq s (u ++ v) = limitSq s (v ++ u) := by
  rw [limitSq,limitSq,mean_rotate _ u v hu hv hl,mean_rotate growth u v hu hv hl]

theorem constant_pos (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    0 < limitError s w :=
  Real.sqrt_pos_of_pos (by linarith [limit_lower hs hw hl])

theorem constant_reverse (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    limitError s w.reverse = limitError s w :=
  congrArg Real.sqrt (limit_reverse hs hw hl)

theorem constant_rotate (s : ℝ) (u v : List ℤ) (hu : Good u) (hv : Good v)
    (hl : 0 < (u ++ v).length) : limitError s (u ++ v) = limitError s (v ++ u) :=
  congrArg Real.sqrt (limit_rotate s u v hu hv hl)

open QMC.Quadrature

def normalized (W : Weight) (s : ℝ) (w : List ℤ) :=
  (denom w:ℝ)^(s/2) * worst (denom w) (numer w) W / Real.sqrt (Real.log (denom w))

theorem sqrt_normalized {W : Weight} (hw : Good w) (hW : ∀ z, 0 ≤ W z)
    (hsum : Summable W) {E : ℝ} (he : (worst (denom w) (numer w) W)^2 = E) :
    Real.sqrt ((denom w:ℝ)^s * E / Real.log (denom w)) = normalized W s w := by
  have hp : 0 ≤ worst (denom w) (numer w) W := by
    rw [worst_eq (den_pos hw) _ hW hsum]
    exact Real.sqrt_nonneg _
  have hd : ((denom w:ℝ)^(s/2))^2 = (denom w:ℝ)^s := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [normalized,← he,← hd,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq hp,Real.sqrt_sq (by positivity)]

/-- Full sequence of actual quadrature errors with product Fourier weights. -/
theorem periodic_error_limit (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n => normalized (mixed s) s (periodic w n))
      atTop (𝓝 (limitError s w)) := by
  apply (periodic_limit hs hw hl).sqrt.congr
  intro n
  have hv := hw.periodic_good n
  exact sqrt_normalized hv (fun z => by unfold mixed weight; positivity) (mixed_summable hs)
    (mixed_worst (den_pos hv) _ hs)

end QMC.Window
