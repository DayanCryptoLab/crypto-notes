module

public import QMC.Star
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

/-! # Integration on the upper-anchored mixed first-order unit ball

For each real L² density b on the unit square, its primitive is the integral
of b over the rectangle (x₁,1] × (x₂,1]. This continuous representative
vanishes on both upper faces. Its equal-weight error is paired with the
ordinary local star discrepancy. The exact worst case is attained.
-/

noncomputable section
namespace QMC.Anchored
open QMC.Star MeasureTheory Filter Set Finset

abbrev Plane := ℝ × ℝ
abbrev Density := Plane → ℝ
abbrev ν : Measure ℝ := volume.restrict (Ioc 0 1)
abbrev μ : Measure Plane := ν.prod ν

def window (x t : Plane) := hit x.1 t.1 * hit x.2 t.2

def primitive (b : Density) (x : Plane) := ∫ t, window x t * b t ∂μ

def ball (b : Density) : Prop := MemLp b 2 μ ∧ (∫ t, (b t)^2 ∂μ) ≤ 1

variable {b : Density}

theorem square_ae : ∀ᵐ t ∂μ, t.1 ∈ Ioc (0:ℝ) 1 ∧ t.2 ∈ Ioc (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))

theorem window_bound (x t : Plane) : ‖window x t‖ ≤ 1 := by
  simp only [window,hit]
  split <;> split <;> norm_num

private theorem measurable_window {α : Type*} [MeasurableSpace α] {x t : α → Plane}
    (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun z => window (x z) (t z)) := by
  exact (Measurable.ite (measurableSet_lt hx.fst ht.fst) measurable_const measurable_const).mul
    (Measurable.ite (measurableSet_lt hx.snd ht.snd) measurable_const measurable_const)

theorem window_lp (x : Plane) : MemLp (window x) 2 μ :=
  MemLp.of_bound (measurable_window (x := fun _ => x) measurable_const measurable_id).aestronglyMeasurable
    1 (Eventually.of_forall (window_bound x))

theorem product_lp : MemLp (fun t : Plane => t.1*t.2) 2 μ := by
  refine MemLp.of_bound (measurable_fst.mul measurable_snd).aestronglyMeasurable 1 ?_
  filter_upwards [square_ae] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1.1.le ht.2.1.le)]
  exact (mul_le_of_le_one_left ht.2.1.le ht.1.2).trans ht.2.2

private theorem joint (hb : MemLp b 2 μ) :
    Integrable (Function.uncurry (fun x t => window x t*b t)) (μ.prod μ) :=
  ((hb.integrable (by norm_num)).comp_snd μ).bdd_mul
    (measurable_window measurable_fst measurable_snd).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun z => window_bound _ _)

theorem primitive_integrable (hb : MemLp b 2 μ) :
    Integrable (primitive b) μ := (joint hb).integral_prod_left

theorem upper_faces (b : Density) (x : Plane) (hx : x.1 = 1 ∨ x.2 = 1) :
    primitive b x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [square_ae] with t ht
  rcases hx with h | h
  · simp [window,hit,h,not_lt_of_ge ht.1.2]
  · simp [window,hit,h,not_lt_of_ge ht.2.2]

private theorem no_atom (x : ℝ) : ∀ᵐ t ∂ν, t ≠ x := by
  rw [ae_iff]
  simp [measure_singleton]

private theorem hit_cont {f : Plane → ℝ} {x : Plane} (hf : ContinuousAt f x) {t : ℝ}
    (ht : t ≠ f x) : ContinuousAt (fun z => hit (f z) t) x := by
  rcases ht.lt_or_gt with h | h
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hf h] with z hz
    simp [hit,not_lt_of_ge hz.le]
  · refine (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hf.eventually_lt continuousAt_const h] with z hz
    simp [hit,hz]

theorem primitive_continuous (hb : MemLp b 2 μ) : Continuous (primitive b) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (F := fun x t => window x t * b t) _ _
    (hb.integrable (by norm_num)).norm
  · have h1 : ∀ᵐ t ∂μ, t.1 ≠ x.1 := Measure.quasiMeasurePreserving_fst.ae (no_atom x.1)
    have h2 : ∀ᵐ t ∂μ, t.2 ≠ x.2 := Measure.quasiMeasurePreserving_snd.ae (no_atom x.2)
    filter_upwards [h1,h2] with t ht hu
    exact ((hit_cont continuousAt_fst ht).mul (hit_cont continuousAt_snd hu)).mul continuousAt_const
  · exact Eventually.of_forall fun z =>
      ((window_lp z).integrable_mul hb).aestronglyMeasurable
  · exact Eventually.of_forall fun z => Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (window_bound z t)

private theorem hit_average {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ x, hit x u ∂ν) = u := by
  have he : (fun x => hit x u) = (Iio u).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [hit,Set.indicator]
  have h : Iio u ∩ Ioc (0:ℝ) 1 = Ioo 0 u := by
    ext x
    simp only [mem_inter_iff,Set.mem_Iio,Set.mem_Ioc,Set.mem_Ioo]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans hu.2⟩⟩
  rw [he,integral_indicator measurableSet_Iio,setIntegral_const,measureReal_restrict_apply
    measurableSet_Iio,h,Real.volume_real_Ioo,sub_zero,max_eq_left hu.1.le,smul_eq_mul,mul_one]

theorem primitive_integral (hb : MemLp b 2 μ) :
    (∫ x, primitive b x ∂μ) = ∫ t, t.1*t.2*b t ∂μ := by
  unfold primitive
  rw [integral_integral_swap (joint hb)]
  apply integral_congr_ae
  filter_upwards [square_ae] with t ht
  rw [integral_mul_const,show (∫ x, window x t ∂μ) =
      (∫ x, hit x t.1 ∂ν)*(∫ y, hit y t.2 ∂ν) from
      integral_prod_mul (fun x => hit x t.1) (fun y => hit y t.2),
      hit_average ht.1,hit_average ht.2]

section Multiset

variable {ι : Type*} (s : Finset ι) (x y : ι → ℝ)

def D (t : Plane) := ∑ i ∈ s, (window (x i,y i) t - t.1*t.2)

theorem D_lp : MemLp (D s x y) 2 μ :=
  memLp_finsetSum s (fun i _ => (window_lp (x i,y i)).sub product_lp)

theorem D_sq : (∫ t, (D s x y t)^2 ∂μ) = D2 s x y := by
  rw [integral_prod _ (D_lp s x y).integrable_sq]
  unfold D2
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rfl

theorem D2_nonneg : 0 ≤ D2 s x y := by
  rw [← D_sq]
  exact integral_nonneg fun _ => sq_nonneg _

def rule (f : Density) := (∑ i ∈ s, f (x i,y i)) / s.card

def err (b : Density) := rule s x y (primitive b) - ∫ z, primitive b z ∂μ

theorem signed_error (hs : 0 < s.card) (hb : MemLp b 2 μ) :
    err s x y b = (∫ t, D s x y t*b t ∂μ) / s.card := by
  have h1 (i : ι) : Integrable (fun t => window (x i,y i) t*b t) μ :=
    (window_lp _).integrable_mul hb
  have h2 : Integrable (fun t : Plane => t.1*t.2*b t) μ := product_lp.integrable_mul hb
  rw [err,primitive_integral hb,rule]
  simp only [D,Finset.sum_mul,sub_mul]
  rw [integral_finsetSum s (f := fun i (t:Plane) => window (x i,y i) t*b t - t.1*t.2*b t)
    (fun i _ => (h1 i).sub h2)]
  simp only [integral_sub (h1 _) h2, Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,primitive]
  field_simp

/-- Cauchy-Schwarz on the unit ball by completing a square. -/
theorem pair_bound (hb : ball b) :
    (∫ t, D s x y t*b t ∂μ)^2 ≤ D2 s x y := by
  let r := ∫ t, D s x y t*b t ∂μ
  have hc : Integrable (fun t => D s x y t*b t) μ := (D_lp s x y).integrable_mul hb.1
  have hd := (D_lp s x y).integrable_sq
  have ht := hb.1.integrable_sq.const_mul (r^2)
  have he := integral_mono ((hc.const_mul (2*r))) (hd.add ht) (by
    intro t
    change 2*r*(D s x y t*b t) ≤ D s x y t ^2 + r^2 * b t ^2
    nlinarith [sq_nonneg (D s x y t-r*b t)])
  simp only [Pi.add_apply,integral_add hd ht, integral_const_mul,D_sq] at he
  change 2*r*r ≤ D2 s x y + r^2*(∫ t, b t ^2 ∂μ) at he
  change r^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hb.2 (sq_nonneg r)]

theorem error_le (hs : 0 < s.card) (hb : ball b) :
    |err s x y b| ≤ √(D2 s x y) / s.card := by
  rw [signed_error s x y hs hb.1,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.card)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact pair_bound s x y hb

def extremal (t : Plane) := D s x y t / √(D2 s x y)

theorem extremal_ball : ball (extremal s x y) := by
  constructor
  · unfold extremal; simpa only [div_eq_mul_inv] using (D_lp s x y).mul_const (√(D2 s x y))⁻¹
  · simp only [extremal,div_pow,Real.sq_sqrt (D2_nonneg s x y),integral_div,D_sq]
    exact div_self_le_one _

theorem attained (hs : 0 < s.card) :
    err s x y (extremal s x y) = √(D2 s x y) / s.card := by
  rw [signed_error s x y hs (extremal_ball s x y).1]
  simp only [extremal,← mul_div_assoc,← sq,integral_div,D_sq]
  rcases (D2_nonneg s x y).eq_or_lt with h | h
  · simp [← h]
  · have he : D2 s x y / √(D2 s x y) = √(D2 s x y) := by
      rw [div_eq_iff (by positivity), ← sq,Real.sq_sqrt h.le]
    rw [he]

def errors : Set ℝ := {r | ∃ b, ball b ∧ |err s x y b| = r}
def worst := sSup (errors s x y)

theorem greatest (hs : 0 < s.card) :
    IsGreatest (errors s x y) (√(D2 s x y) / s.card) := by
  constructor
  · exact ⟨extremal s x y,extremal_ball s x y,by
      rw [attained s x y hs,abs_of_nonneg (by positivity)]⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact error_le s x y hs hb

theorem worst_eq (hs : 0 < s.card) :
    worst s x y = √(D2 s x y) / s.card := (greatest s x y hs).csSup_eq

theorem worst_sq (hs : 0 < s.card) :
    worst s x y ^ 2 = D2 s x y / (s.card:ℝ)^2 := by
  rw [worst_eq s x y hs,div_pow,Real.sq_sqrt (D2_nonneg s x y)]

end Multiset

def latticeWorst (N g : ℕ) := worst (range N) (point N 1) (point N g)

def reflectedWorst (N g : ℕ) :=
  worst (range N ×ˢ (Finset.univ : Finset Bool)) (fun i => point N 1 i.1)
    (fun i => if i.2 then point N g i.1 else point N (opp N g) i.1)

theorem lattice_sq {N : ℕ} (hn : 0 < N) (g : ℕ) :
    latticeWorst N g ^2 = raw N g / (N:ℝ)^2 := by
  unfold latticeWorst raw
  rw [worst_sq _ _ _ (by simpa),card_range]

theorem reflected_sq {N : ℕ} (hn : 0 < N) (g : ℕ) :
    reflectedWorst N g ^2 = sym N g / (2*(N:ℝ))^2 := by
  unfold reflectedWorst sym
  rw [worst_sq _ _ _ (by simp [hn])]
  simp [mul_comm]

end QMC.Anchored
