module

public import QMC.StarBasic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Integrating star discrepancy, with multiplicities

First prove three one-dimensional moments. A finite product rule then
gives Warnock's formula and its reflected version, with no assumptions
on repetitions in the underlying point list.
-/
namespace QMC.Star
noncomputable section

open MeasureTheory Set Finset

/-- A certified integral on the unit interval. -/
structure Avg (f : ℝ → ℝ) (c : ℝ) : Prop where
  integrable : IntervalIntegrable f volume 0 1
  value : (∫ u in (0:ℝ)..1, f u) = c

variable {a d : ℝ} {f h : ℝ → ℝ} {ι : Type*}

theorem Avg.add (hf : Avg f a) (hh : Avg h d) :
    Avg (fun u => f u + h u) (a+d) :=
  ⟨hf.integrable.add hh.integrable, by
    rw [intervalIntegral.integral_add hf.integrable hh.integrable,hf.value,hh.value]⟩

theorem Avg.sub (hf : Avg f a) (hh : Avg h d) :
    Avg (fun u => f u - h u) (a-d) :=
  ⟨hf.integrable.sub hh.integrable, by
    rw [intervalIntegral.integral_sub hf.integrable hh.integrable,hf.value,hh.value]⟩

theorem Avg.scale (c : ℝ) (hf : Avg f a) :
    Avg (fun u => c*f u) (c*a) :=
  ⟨hf.integrable.const_mul c, by rw [intervalIntegral.integral_const_mul, hf.value]⟩

theorem Avg.mul_const (hf : Avg f a) (c : ℝ) : Avg (fun u => f u*c) (a*c) := by
  simpa only [mul_comm c] using hf.scale c

theorem Avg.const (c : ℝ) : Avg (fun _ => c) c :=
  ⟨intervalIntegrable_const, by simp⟩

theorem Avg.congr (hf : Avg f a) (he : ∀ u, f u = h u) (hc : a = d) : Avg h d := by
  rw [← funext he, ← hc]; exact hf

theorem Avg.sum (s : Finset ι) (F : ι → ℝ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Avg (F i) (c i)) :
    Avg (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, c i) := by
  have h₁ := fun i hi => (hf i hi).integrable
  refine ⟨?_,?_⟩
  · convert IntervalIntegrable.sum s h₁ using 1; ext u; simp
  · rw [intervalIntegral.integral_finsetSum h₁]
    exact sum_congr rfl (fun i hi => (hf i hi).value)

/-- The anchored interval indicator. -/
def hit (x u : ℝ) : ℝ := if x < u then 1 else 0

theorem hit_mul (x y u : ℝ) : hit x u * hit y u = hit (max x y) u := by
  unfold hit
  by_cases h : x < u <;> by_cases h' : y < u <;> simp [h,h',max_lt_iff]

theorem hit_integrable (x l r : ℝ) : IntervalIntegrable (hit x) volume l r := by
  have h : Monotone (hit x) := by
    intro u v huv
    unfold hit
    by_cases hx : x < u
    · simp [hx,hx.trans_le huv]
    · simp [hx]; split <;> norm_num
  exact h.intervalIntegrable

/-- Removing the part at the left of x uses the half-open interval Ioc.
This also handles endpoints x = 0 and x = 1. -/
theorem cut_hit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ u in (0:ℝ)..1, hit x u * g u) = ∫ u in x..1, g u := by
  have hi (p q : ℝ) := (hit_integrable x p q).mul_continuousOn hg.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x 1)]
  have e : (∫ u in (0:ℝ)..x, hit x u * g u) = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply Filter.Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hx.1] at hu
    simp [hit,not_lt.mpr hu.2]
  rw [e,zero_add]
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u hu
  rw [uIoc_of_le hx.2] at hu
  simp [hit,hu.1]

theorem avg_hit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : Avg (hit x) (1-x) := by
  refine ⟨hit_integrable x 0 1,?_⟩
  simpa using cut_hit hx (continuous_const (y := (1:ℝ)))

theorem avg_hit_prod {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Avg (fun u => hit x u * hit y u) (1-max x y) := by
  simp only [hit_mul]
  exact avg_hit ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩

theorem avg_hit_id {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Avg (fun u => hit x u * u) ((1-x^2)/2) := by
  refine ⟨(hit_integrable x 0 1).mul_continuousOn continuous_id'.continuousOn,?_⟩
  rw [cut_hit hx continuous_id', integral_id, one_pow]

theorem avg_id : Avg (fun u => u) (1/2) :=
  ⟨continuous_id'.intervalIntegrable _ _, by rw [integral_id]; norm_num⟩

theorem avg_sq : Avg (fun u => u * u) (1/3) := by
  simp only [← sq]
  exact ⟨(continuous_id'.pow 2).intervalIntegrable _ _, by rw [integral_pow]; norm_num⟩

/-- A certified iterated integral. -/
structure Avg2 (F : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  inside : ∀ u ∈ Icc (0:ℝ) 1, IntervalIntegrable (F u) volume 0 1
  outside : Avg (fun u => ∫ v in (0:ℝ)..1, F u v) c

variable {F H : ℝ → ℝ → ℝ}

/-- For the outside integration it is enough to know function values in Icc. -/
theorem Avg.on_Icc (hf : Avg f a) (he : ∀ u ∈ Icc (0:ℝ) 1, f u = h u) : Avg h a := by
  have hi : EqOn f h (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun u hu => he u hu
  refine ⟨?_, (intervalIntegral.integral_congr hi.symm).trans hf.value⟩
  exact hf.integrable.congr (fun u hu => hi (uIoc_subset_uIcc hu))

theorem Avg2.tensor (hf : Avg f a) (hh : Avg h d) :
    Avg2 (fun u v => f u * h v) (a*d) := by
  refine ⟨fun u _ => (hh.scale (f u)).integrable, ?_⟩
  simp only [intervalIntegral.integral_const_mul, hh.value]
  exact hf.mul_const d

theorem Avg2.add (hf : Avg2 F a) (hh : Avg2 H d) :
    Avg2 (fun u v => F u v + H u v) (a+d) := by
  refine ⟨fun u hu => (hf.inside u hu).add (hh.inside u hu), ?_⟩
  exact (hf.outside.add hh.outside).on_Icc fun u hu =>
    (intervalIntegral.integral_add (hf.inside u hu) (hh.inside u hu)).symm

theorem Avg2.sub (hf : Avg2 F a) (hh : Avg2 H d) :
    Avg2 (fun u v => F u v - H u v) (a-d) := by
  refine ⟨fun u hu => (hf.inside u hu).sub (hh.inside u hu), ?_⟩
  exact (hf.outside.sub hh.outside).on_Icc fun u hu =>
    (intervalIntegral.integral_sub (hf.inside u hu) (hh.inside u hu)).symm

theorem Avg2.congr (hf : Avg2 F a) (he : ∀ u v, F u v = H u v) (hc : a = d) : Avg2 H d := by
  rw [← funext (fun u => funext (he u)), ← hc]; exact hf

theorem Avg2.sum (s : Finset ι) (T : ι → ℝ → ℝ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Avg2 (T i) (c i)) :
    Avg2 (fun u v => ∑ i ∈ s, T i u v) (∑ i ∈ s, c i) := by
  have h₁ := fun u hu i hi => (hf i hi).inside u hu
  refine ⟨?_, ?_⟩
  · intro u hu
    convert IntervalIntegrable.sum s (h₁ u hu) using 1; ext v; simp
  · refine (Avg.sum s (fun i u => ∫ v in (0:ℝ)..1, T i u v) c
      (fun i hi => (hf i hi).outside)).on_Icc ?_
    intro u hu
    exact (intervalIntegral.integral_finsetSum (h₁ u hu)).symm


/-- Two elementary discrepancy factors integrated together. -/
theorem avg_star_pair {x x' y y' : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hx' : x' ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hy' : y' ∈ Icc (0:ℝ) 1) :
    Avg2 (fun u v => (hit x u * hit y v - u*v) * (hit x' u * hit y' v - u*v))
      (pair (moment x) (moment x') (kernel x x') (moment y) (moment y') (kernel y y')) := by
  have h₁ := Avg2.tensor (avg_hit_prod hx hx') (avg_hit_prod hy hy')
  have h₂ := Avg2.tensor (avg_hit_id hx) (avg_hit_id hy)
  have h₃ := Avg2.tensor (avg_hit_id hx') (avg_hit_id hy')
  have h₄ := Avg2.tensor avg_sq avg_sq
  refine (((h₁.sub h₂).sub h₃).add h₄).congr (by intros; ring) ?_
  unfold pair moment kernel
  ring

/-- Warnock's formula written in the centered basis. -/
theorem D2_eq (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i ∈ s, x i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0:ℝ) 1) :
    D2 s x y = ∑ i ∈ s, ∑ j ∈ s,
      pair (moment (x i)) (moment (x j)) (kernel (x i) (x j))
        (moment (y i)) (moment (y j)) (kernel (y i) (y j)) := by
  let T := fun i u v => hit (x i) u * hit (y i) v - u*v
  let U := fun i j => pair (moment (x i)) (moment (x j)) (kernel (x i) (x j))
    (moment (y i)) (moment (y j)) (kernel (y i) (y j))
  have h := Avg2.sum s (fun i u v => ∑ j ∈ s, T i u v * T j u v)
    (fun i => ∑ j ∈ s, U i j) (fun i hi =>
      Avg2.sum s (fun j u v => T i u v * T j u v) (U i)
        (fun j hj => avg_star_pair (hx i hi) (hx j hj) (hy i hi) (hy j hj)))
  exact (h.congr (H := fun u v => (∑ i ∈ s, T i u v)^2)
    (fun u v => by rw [sq, sum_mul_sum]) rfl).outside.value

/-- Multiset symmetrization: *all four* vertical kernel combinations occur
and coincident points count twice, including the origin. -/
theorem symm_D2_eq (N : ℕ) (x y y' : ℕ → ℝ)
    (hx : ∀ i ∈ range N, x i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i ∈ range N, y i ∈ Set.Icc (0:ℝ) 1)
    (hy' : ∀ i ∈ range N, y' i ∈ Set.Icc (0:ℝ) 1) :
    D2 (range N ×ˢ (univ : Finset Bool)) (fun i => x i.1)
      (fun i => if i.2 then y i.1 else y' i.1) =
      4 * ∑ i ∈ range N, ∑ j ∈ range N,
        pair (moment (x i)) (moment (x j)) (kernel (x i) (x j))
          ((moment (y i)+moment (y' i))/2)
          ((moment (y j)+moment (y' j))/2)
          ((kernel (y i) (y j)+kernel (y i) (y' j)+kernel (y' i) (y j)+kernel (y' i) (y' j))/4) := by
  rw [D2_eq _ _ _ (fun i hi => hx i.1 (mem_product.mp hi).1) (by
    intro i hi
    split
    · exact hy i.1 (mem_product.mp hi).1
    · exact hy' i.1 (mem_product.mp hi).1)]
  simp only [sum_product, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold pair
  ring

end
end QMC.Star

