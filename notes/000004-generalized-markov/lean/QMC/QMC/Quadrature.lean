module

public import QMC.Analytic
public import QMC.PeriodicWave
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Worst-case integration error on an actual lattice rule

`ball W` is the Fourier coefficient model of the periodic Hilbert unit ball
with nonnegative summable weights. Coefficients at zero-weight frequencies
are required to vanish. Functions are evaluated by their continuous Fourier
series, and integration is the iterated integral over the unit square.
-/
noncomputable section
open Real MeasureTheory QMC.Analytic

namespace QMC.Quadrature

abbrev Index := ℤ × ℤ
abbrev Coeff := Index → ℂ
abbrev Weight := Index → ℝ

/-- A single Fourier character. -/
def χ (m : ℤ) (x : ℝ) : ℂ := Complex.exp (m * (2 * π * Complex.I) * x)

theorem χ_cont (m : ℤ) : Continuous (χ m) := by
  unfold χ
  fun_prop

@[simp] theorem χ_norm (m : ℤ) (x : ℝ) : ‖χ m x‖ = 1 := by
  have he : (m : ℂ) * (2 * π * Complex.I) * (x : ℂ) =
      ((↑((m : ℝ) * (2 * π) * x) : ℂ) * Complex.I) := by push_cast; ring
  rw [χ,he,Complex.norm_exp_ofReal_mul_I]

theorem χ_fract (m : ℤ) (x : ℝ) : χ m (Int.fract x) = χ m x := by
  have he : (m : ℂ) * (2 * π * Complex.I) * (x : ℂ) =
      (m : ℂ) * (2 * π * Complex.I) * (↑(Int.fract x) : ℂ) +
        (↑(m * ⌊x⌋ : ℤ) : ℂ) * (2 * π * Complex.I) := by
    conv_lhs => rw [← Int.fract_add_floor x]
    push_cast
    ring
  rw [χ,χ,he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem χ_integral (m : ℤ) :
    (∫ x in (0 : ℝ)..1, χ m x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm,χ,intervalIntegral.integral_const]
  · have hn : (m : ℂ) * (2 * π * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hm) Complex.two_pi_I_ne_zero
    simp only [χ,integral_exp_mul_complex hn, Complex.ofReal_one,Complex.ofReal_zero,
      mul_one,mul_zero,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_zero,
      sub_self,zero_div,ite_eq_right hm]

def series (b : Coeff) (x : ℝ × ℝ) : ℂ :=
  ∑' h : Index, b h * χ h.1 x.1 * χ h.2 x.2

def integral (f : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x,y)

def point (N : ℕ) (g : ℤ) (i : ℕ) : ℝ × ℝ :=
  ((i : ℝ)/N, Int.fract ((g : ℝ)*i/N))

def rule (N : ℕ) (g : ℤ) (f : ℝ × ℝ → ℂ) : ℂ :=
  (∑ i ∈ Finset.range N, f (point N g i)) / N

variable {b : Coeff} {W : Weight} {N : ℕ} {g : ℤ}

theorem series_continuous (hb : Summable (fun h => ‖b h‖)) :
    Continuous (series b) := by
  exact continuous_tsum (f := fun h (x : ℝ × ℝ) => b h * χ h.1 x.1 * χ h.2 x.2)
    (fun h => (continuous_const.mul ((χ_cont _).comp continuous_fst)).mul
      ((χ_cont _).comp continuous_snd)) hb (fun h x => by simp)

theorem series_periodic (b : Coeff) (x y : ℝ) :
    series b (Int.fract x, Int.fract y) = series b (x,y) := by
  simp [series,χ_fract]

private lemma sum_chars (hb : Summable (fun h => ‖b h‖)) (m : Index → ℤ) :
    (∫ x in (0 : ℝ)..1, ∑' h, b h * χ (m h) x) =
      ∑' h, if m h = 0 then b h else 0 := by
  have hs : HasSum (fun h => ∫ x in (0 : ℝ)..1, b h * χ (m h) x)
      (∫ x in (0 : ℝ)..1, ∑' h, b h * χ (m h) x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun h x => b h * χ (m h) x) (fun h _ => ‖b h‖)
    · intro h
      exact (continuous_const.mul (χ_cont (m h))).aestronglyMeasurable
    · intro h
      exact ae_of_all _ fun _ _ => by simp
    · exact ae_of_all _ fun _ _ => hb
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun _ _ => (Summable.of_norm_bounded hb
        (fun _ => by simp)).hasSum
  rw [← hs.tsum_eq]
  exact tsum_congr (fun h => by
    rw [intervalIntegral.integral_const_mul,χ_integral]
    split <;> simp)

theorem integral_eq_zero_mode (hb : Summable (fun h => ‖b h‖)) :
    integral (series b) = b (0,0) := by
  let d : Coeff := fun h => if h.2 = 0 then b h else 0
  have hd : Summable (fun h => ‖d h‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => by
      unfold d
      split
      · exact le_rfl
      · simp) hb
  have inner (x : ℝ) : (∫ y in (0 : ℝ)..1, series b (x,y)) =
      ∑' h, d h * χ h.1 x := by
    have hbx : Summable (fun h => ‖b h * χ h.1 x‖) := by simpa [norm_mul]
    refine (sum_chars (b := fun h => b h * χ h.1 x) hbx Prod.snd).trans ?_
    exact tsum_congr (fun h => by simp [d,ite_mul])
  unfold integral
  simp_rw [inner]
  rw [sum_chars hd Prod.fst,tsum_eq_single (0,0)]
  · simp [d]
  · rintro ⟨i,j⟩ h
    by_cases hi : i = 0
    · subst i
      simp at h
      simp [d,h]
    · simp [hi]

/-- The geometric sum uses the same roots-of-unity calculation as the
periodic section, with an integer (possibly negative) generator. -/
theorem mode_sum (hn : 0 < N) (g : ℤ) (h : Index) :
    ∑ i ∈ Finset.range N, χ h.1 (point N g i).1 * χ h.2 (point N g i).2 =
      if (N : ℤ) ∣ h.1 + g*h.2 then (N : ℂ) else 0 := by
  refine Eq.trans ?_ (QMC.Periodic.wave_orthogonal hn (h.1 + g*h.2))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [point,χ_fract]
  simp only [χ,QMC.Periodic.wave]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rule_eq_dual_sum (hn : 0 < N) (g : ℤ) (hb : Summable (fun h => ‖b h‖)) :
    rule N g (series b) =
    ∑' h, if (N : ℤ) ∣ h.1 + g*h.2 then b h else 0 := by
  let f := fun i (h : Index) => b h * χ h.1 (point N g i).1 * χ h.2 (point N g i).2
  have hf : ∀ i ∈ Finset.range N, Summable (f i) :=
    fun i _ => Summable.of_norm_bounded hb (by intro h; simp [f])
  change (∑ i ∈ Finset.range N, ∑' h, f i h) / (N : ℂ) = _
  rw [← Summable.tsum_finsetSum hf, ← tsum_div_const]
  refine tsum_congr fun h => ?_
  simp only [f,mul_assoc,← Finset.mul_sum,mode_sum hn g h]
  split
  · exact mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')
  · simp

def chosen (N : ℕ) (g : ℤ) (b : Coeff) (h : Index) : ℂ :=
  if freq N g h then b h else 0

theorem signed_error (hn : 0 < N) (g : ℤ) (hb : Summable (fun h => ‖b h‖)) :
    rule N g (series b) - integral (series b) = ∑' h, chosen N g b h := by
  have hs : Summable (fun h : Index => if (N : ℤ) ∣ h.1+g*h.2 then b h else 0) := by
    refine Summable.of_norm_bounded hb ?_
    intro h
    split
    · exact le_rfl
    · simp
  have ht : Summable (fun h : Index => if h = (0,0) then b h else 0) := by
    refine Summable.of_norm_bounded hb ?_
    intro h
    split
    · exact le_rfl
    · simp
  rw [rule_eq_dual_sum hn g hb,integral_eq_zero_mode hb,← tsum_ite_eq (0,0) b,
    ← hs.tsum_sub ht]
  refine tsum_congr ?_
  rintro ⟨x,y⟩
  by_cases hz : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := hz
    simp [chosen,freq]
  · have hne : x ≠ 0 ∨ y ≠ 0 := by omega
    simp [chosen,freq,hz,hne]


/-- The squared contribution of a Fourier coefficient to the Hilbert norm. -/
def cost (W : Weight) (b : Coeff) (h : Index) : ℝ := ‖b h‖^2 / W h

/-- Vanishing on the zero set of W is a separate condition, since in
Lean division by zero alone would not enforce it. -/
def ball (W : Weight) (b : Coeff) : Prop :=
  (∀ h, W h = 0 → b h = 0) ∧ Summable (cost W b) ∧ ∑' h, cost W b h ≤ 1

def mass (N : ℕ) (g : ℤ) (W : Weight) (h : Index) : ℝ :=
  if freq N g h then W h else 0

def total (N : ℕ) (g : ℤ) (W : Weight) := ∑' h, mass N g W h

def errors (N : ℕ) (g : ℤ) (W : Weight) : Set ℝ :=
  {r | ∃ b, ball W b ∧ ‖rule N g (series b) - integral (series b)‖ = r}

def worst (N : ℕ) (g : ℤ) (W : Weight) := sSup (errors N g W)

theorem cost_nonneg (hw : ∀ h, 0 ≤ W h) (b : Coeff) (h : Index) :
    0 ≤ cost W b h := div_nonneg (sq_nonneg _) (hw h)

theorem mass_nonneg (hw : ∀ h, 0 ≤ W h) (N : ℕ) (g : ℤ) (h : Index) :
    0 ≤ mass N g W h := by
  unfold mass
  split
  · exact hw h
  · exact le_rfl

theorem total_nonneg (hw : ∀ h, 0 ≤ W h) (N : ℕ) (g : ℤ) :
    0 ≤ total N g W := tsum_nonneg (mass_nonneg hw N g)

theorem mass_summable (hw : ∀ h, 0 ≤ W h) (hs : Summable W) (N : ℕ) (g : ℤ) :
    Summable (mass N g W) :=
  Summable.of_nonneg_of_le (mass_nonneg hw N g) (fun h => by
    unfold mass
    split
    · exact le_rfl
    · exact hw h) hs

/-- Pointwise completion of a square, valid also where W vanishes. -/
private lemma complete_square (hw : ∀ h, 0 ≤ W h) (hb : ball W b) (r : ℝ) (h : Index) :
    2*r*‖b h‖ ≤ r^2 * cost W b h + W h := by
  rcases (hw h).eq_or_lt with h0 | hp
  · simp [cost, hb.1 h h0.symm, ← h0]
  · unfold cost
    field_simp
    nlinarith [sq_nonneg (r*‖b h‖ - W h)]

theorem ball_summable (hw : ∀ h, 0 ≤ W h) (hs : Summable W) (hb : ball W b) :
    Summable (fun h => ‖b h‖) := by
  refine Summable.of_nonneg_of_le (fun h => norm_nonneg _) ?_ (hb.2.1.add hs)
  intro h
  linarith [norm_nonneg (b h),complete_square hw hb 1 h]

theorem ball_continuous (hw : ∀ h, 0 ≤ W h) (hs : Summable W) (hb : ball W b) :
    Continuous (series b) := series_continuous (ball_summable hw hs hb)

private lemma chosen_sq (hw : ∀ h, 0 ≤ W h) (hb : ball W b)
    (N : ℕ) (g : ℤ) (r : ℝ) (h : Index) :
    2*r*‖chosen N g b h‖ ≤ r^2 * cost W b h + mass N g W h := by
  unfold chosen mass
  split
  · exact complete_square hw hb _ _
  · simp only [norm_zero, mul_zero, add_zero]
    exact mul_nonneg (sq_nonneg _) (cost_nonneg hw _ _)

/-- A bounded functional on the whole weighted unit ball. -/
theorem error_le (hn : 0 < N) (g : ℤ) (hw : ∀ h, 0 ≤ W h)
    (hs : Summable W) (hb : ball W b) :
    ‖rule N g (series b) - integral (series b)‖ ≤ √(total N g W) := by
  have hb' := ball_summable hw hs hb
  rw [signed_error hn g hb']
  let r := ‖∑' h, chosen N g b h‖
  have hr : 0 ≤ r := norm_nonneg _
  have hc : Summable (fun h => ‖chosen N g b h‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => by
      unfold chosen
      split
      · exact le_rfl
      · simp) hb'
  have h₁ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hc)
    (show 0 ≤ 2*r by positivity)
  have h₂ := (hc.mul_left (2*r)).tsum_le_tsum (chosen_sq hw hb N g r)
    ((hb.2.1.mul_left (r^2)).add (mass_summable hw hs N g))
  rw [tsum_mul_left, (hb.2.1.mul_left (r^2)).tsum_add (mass_summable hw hs N g),
    tsum_mul_left] at h₂
  apply Real.le_sqrt_of_sq_le
  change r^2 ≤ ∑' h, mass N g W h
  change 2*r*r ≤ _ at h₁
  nlinarith [mul_le_mul_of_nonneg_left hb.2.2 (sq_nonneg r)]

/-- The normalized dual weight realizes the norm. When total is zero
this is the zero sequence. -/
def maximizer (N : ℕ) (g : ℤ) (W : Weight) : Coeff :=
  fun h => (↑(mass N g W h / √(total N g W)) : ℂ)

theorem maximizer_cost (hw : ∀ h, 0 ≤ W h) (N : ℕ) (g : ℤ) (h : Index) :
    cost W (maximizer N g W) h = mass N g W h / total N g W := by
  rw [cost,maximizer,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
    Real.sq_sqrt (total_nonneg hw N g)]
  unfold mass
  split
  · by_cases he : W h = 0
    · simp [he]
    · rw [div_right_comm,sq, mul_div_cancel_left₀ _ he]
  · simp

theorem maximizer_ball (hw : ∀ h, 0 ≤ W h) (hs : Summable W) (N : ℕ) (g : ℤ) :
    ball W (maximizer N g W) := by
  refine ⟨fun h h0 => by simp [maximizer,mass,h0],?_,?_⟩
  · simp only [funext (maximizer_cost hw N g)]
    exact (mass_summable hw hs N g).div_const _
  · simp only [maximizer_cost hw N g,tsum_div_const]
    exact div_self_le_one _

theorem error_attained (hn : 0 < N) (g : ℤ) (hw : ∀ h, 0 ≤ W h) (hs : Summable W) :
    ‖rule N g (series (maximizer N g W)) - integral (series (maximizer N g W))‖ =
      √(total N g W) := by
  rw [signed_error hn g (ball_summable hw hs (maximizer_ball hw hs N g))]
  have he : chosen N g (maximizer N g W) = maximizer N g W := by
    funext h
    unfold chosen maximizer mass
    split <;> simp
  rw [he]
  unfold maximizer
  rw [← Complex.ofReal_tsum,tsum_div_const,Complex.norm_real,Real.norm_eq_abs]
  change |total N g W / √(total N g W)| = √(total N g W)
  have ht := total_nonneg hw N g
  rw [abs_of_nonneg (by positivity)]
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  · rw [div_eq_iff (Real.sqrt_pos.mpr h).ne', ← sq, Real.sq_sqrt ht]

theorem greatest_error (hn : 0 < N) (g : ℤ) (hw : ∀ h, 0 ≤ W h) (hs : Summable W) :
    IsGreatest (errors N g W) (√(total N g W)) := by
  refine ⟨⟨maximizer N g W, maximizer_ball hw hs N g, error_attained hn g hw hs⟩, ?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact error_le hn g hw hs hb

theorem worst_eq (hn : 0 < N) (g : ℤ) (hw : ∀ h, 0 ≤ W h) (hs : Summable W) :
    worst N g W = √(total N g W) := (greatest_error hn g hw hs).csSup_eq

theorem worst_sq (hn : 0 < N) (g : ℤ) (hw : ∀ h, 0 ≤ W h) (hs : Summable W) :
    (worst N g W)^2 = ∑' h, if freq N g h then W h else 0 := by
  rw [worst_eq hn g hw hs,Real.sq_sqrt (total_nonneg hw N g)]
  rfl

section Applications

variable {ω s : ℝ}

def analyticWeight (ω : ℝ) (h : Index) : ℝ := ω ^ len h

theorem analyticWeight_summable (hω : 0 < ω) (hω' : ω < 1) :
    Summable (analyticWeight ω) := by
  have h₀ := summable_geometric_of_lt_one hω.le hω'
  have h₁ : Summable (fun i : ℤ => ω ^ i.natAbs) := by
    apply Summable.of_nat_of_neg <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast] using h₀
  have h₂ : 0 ≤ (fun i : ℤ => ω ^ i.natAbs) := fun _ => pow_nonneg hω.le _
  exact (h₁.mul_of_nonneg h₁ h₂ h₂).congr fun h => (pow_add ω h.1.natAbs h.2.natAbs).symm

theorem analytic_worst (hn : 0 < N) (g : ℤ) (hω : 0 < ω) (hω' : ω < 1) :
    worst N g (analyticWeight ω) = Analytic.error N g ω :=
  worst_eq hn g (fun _ => pow_nonneg hω.le _) (analyticWeight_summable hω hω')

def mixed (s : ℝ) (h : Index) : ℝ :=
  Periodic.weight s h.1 * Periodic.weight s h.2

def mixedAlt (s : ℝ) (h : Index) : ℝ :=
  Periodic.altWeight s h.1 * Periodic.altWeight s h.2

theorem weight_summable (hs : 1 < s) : Summable (Periodic.weight s) := by
  have h : Summable (fun n : ℕ => Periodic.weight s n) := by
    rw [← summable_nat_add_iff 1]
    have h' := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
    exact h'.congr fun n => by
      simp only [Periodic.weight,Int.natAbs_natCast,max_eq_right (by omega : 1 ≤ n+1)]
  exact Summable.of_nat_of_neg h (by simpa [Periodic.weight] using h)

theorem mixed_summable (hs : 1 < s) : Summable (mixed s) := by
  have h : 0 ≤ Periodic.weight s := by
    intro i
    simp only [Periodic.weight,Pi.zero_apply]
    positivity
  exact (weight_summable hs).mul_of_nonneg (weight_summable hs) h h

theorem mixedAlt_summable (hs : 1 < s) : Summable (mixedAlt s) := by
  have h : 0 ≤ Periodic.altWeight s := by
    intro i
    simp only [Periodic.altWeight,Pi.zero_apply]
    positivity
  have h' : Summable (Periodic.altWeight s) :=
    Summable.of_nonneg_of_le h (fun k => (Periodic.compare_weight hs k).1) (weight_summable hs)
  exact h'.mul_of_nonneg h' h h

theorem freq_iff (N g : ℕ) (h : Index) :
    freq N g h ↔ Periodic.dual N g h ∧ h ≠ 0 := by
  rcases h with ⟨x,y⟩
  simp only [freq, Periodic.dual,Ne,Prod.mk_eq_zero]
  tauto

theorem mixed_worst (hn : 0 < N) (g : ℕ) (hs : 1 < s) :
    (worst N g (mixed s))^2 = Periodic.errorSq N g s := by
  rw [worst_sq hn g (fun h => by unfold mixed Periodic.weight; positivity) (mixed_summable hs)]
  exact tsum_congr fun h => if_congr (freq_iff N g h) rfl rfl

theorem mixedAlt_worst (hn : 0 < N) (g : ℕ) (hs : 1 < s) :
    (worst N g (mixedAlt s))^2 = Periodic.altErrorSq N g s := by
  rw [worst_sq hn g (fun h => by unfold mixedAlt Periodic.altWeight; positivity)
    (mixedAlt_summable hs)]
  exact tsum_congr fun h => if_congr (freq_iff N g h) rfl rfl

end Applications
end QMC.Quadrature
