module

public import QMC.PeriodicWave
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Bernoulli correlation and the squared error at s=2. This section
derives the identity from the absolutely convergent Fourier series,
including the zero frequency and both coordinate axes. -/

noncomputable section

namespace QMC.Periodic

open Real Complex

variable {N g : ℕ}

/-- Second Bernoulli polynomial at the fractional part of i/N. -/
def bern (n i : ℕ) : ℝ := (1/2-((i%n : ℕ) : ℝ)/n)^2 - 1/12

def V (N g : ℕ) : ℝ :=
  (N:ℝ)*(∑ i ∈ Finset.range N, bern N i * bern N (g*i)) + 1/9

theorem bern_poly (n i : ℕ) : bern n i = bernoulliFun 2 (((i%n : ℕ):ℝ)/n) := by
  rw [bernoulliFun_two, bern]
  ring

theorem sum_bern (hN : 0 < N) :
    (N:ℝ) * ∑ i ∈ Finset.range N, bern N i = 1/6 := by
  have h := bernoulliFun_mul 2 hN.ne' 0
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [mul_zero, bernoulliFun_two, pow_two (N:ℝ), mul_div_cancel_right₀ _ hn] at h
  have he : ∑ i ∈ Finset.range N, bern N i =
      ∑ i ∈ Finset.range N, bernoulliFun 2 (0 + (i:ℝ) / N) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [bern_poly, Nat.mod_eq_of_lt (Finset.mem_range.mp hi), zero_add]
  rw [he, ← h]
  norm_num

theorem sum_bern_mul (hN : 0 < N) (hc : N.Coprime g) :
    (N:ℝ) * ∑ i ∈ Finset.range N, bern N (g*i) = 1/6 := by
  let I : ℕ → ℕ := fun i => g*i % N
  have hi : Set.InjOn I (↑(Finset.range N) : Set ℕ) := by
    intro x hx y hy hxy
    have h : g*x ≡ g*y [MOD N] := hxy
    exact (Nat.ModEq.cancel_left_of_coprime hc h).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  have him : (Finset.range N).image I = Finset.range N := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injOn hi])
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  rw [← sum_bern hN]
  conv => rhs; rhs; arg 1; rw [← him]
  rw [Finset.sum_image hi]
  simp [bern, I]

theorem weight_two {m : ℤ} (hm : m ≠ 0) :
    weight 2 m = 1 / (m:ℝ)^2 := by
  have hp : 1 ≤ m.natAbs := by omega
  rw [weight, max_eq_right hp, Real.rpow_two, ← Int.cast_natCast, Int.natCast_natAbs,
    Int.cast_abs, sq_abs]

def coeff (N i : ℕ) (m : ℤ) : ℂ := (weight 2 m : ℂ) * wave N i m
def kernel (N i : ℕ) : ℝ := 1 + 2*π^2 * bern N i

theorem coeff_sum (hN : 0 < N) (i : ℕ) :
    HasSum (coeff N i) (kernel N i : ℂ) := by
  have hx : ((↑(i%N) : ℝ)/N) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (by positivity : (0:ℝ)<N)).mpr ?_⟩
    exact_mod_cast (Nat.mod_lt i hN).le
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (by decide : 2 ≤ 2) hx
  have h' := (hasSum_ite_eq (0:ℤ) (1:ℂ)).add h
  have he : (kernel N i : ℂ) = (1:ℂ) + (-(2*(π:ℂ)*I)^2 / (Nat.factorial 2:ℂ)) *
      (bernoulliFun 2 ((↑(i%N) : ℝ)/N):ℂ) := by
    have hfactor : -(2*(π:ℂ)*I)^2 / (Nat.factorial 2:ℂ) = 2*(π:ℂ)^2 := by
      rw [mul_pow (_*_) I, Complex.I_sq]
      norm_num [Nat.factorial]
      ring
    rw [kernel, bern_poly, hfactor]
    push_cast
    rfl
  rw [he]
  apply h'.congr_fun
  intro m
  rw [coeff, wave_fourier hN]
  by_cases hm : m = 0
  · subst m
    simp [weight]
  · rw [ite_eq_right hm, zero_add, weight_two hm]
    push_cast
    rfl


theorem pair_sum (hN : 0 < N) (i j : ℕ) :
    HasSum (fun z : Point => coeff N i z.1 * coeff N j z.2)
      (↑(kernel N i * kernel N j) : ℂ) := by
  rw [Complex.ofReal_mul]
  have hi := coeff_sum hN i
  have hj := coeff_sum hN j
  exact hi.mul hj (hi.summable.norm.mul_norm hj.summable.norm).of_norm

theorem pair_sample (hN : 0 < N) (g : ℕ) (z : Point) :
    (∑ i ∈ Finset.range N, coeff N i z.1 * coeff N (g*i) z.2) =
      (↑((N:ℝ) * ((if z = 0 then (1:ℝ) else 0) + mass N g 2 z)) : ℂ) := by
  have hmul (i : ℕ) : coeff N i z.1 * coeff N (g*i) z.2 =
      (↑(weight 2 z.1 * weight 2 z.2) : ℂ) * (wave N i z.1 * wave N (g*i) z.2) := by
    rw [coeff, coeff, Complex.ofReal_mul]
    ring
  simp_rw [hmul, ← Finset.mul_sum, wave_dual hN]
  by_cases h : z = 0
  · subst z
    simp [mass, dual, weight]
  · by_cases hd : dual N g z
    · simp [mass, hd, h, mul_comm]
    · simp [mass, hd, h]

theorem rule_identity (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) :
    ∑ i ∈ Finset.range N, kernel N i * kernel N (g*i) = N * (1 + errorSq N g 2) := by
  have hN := hg.trans hgN
  have h := hasSum_sum (s := Finset.range N) (f := fun i (z : Point) =>
      coeff N i z.1 * coeff N (g*i) z.2)
    (a := fun i => (↑(kernel N i * kernel N (g*i)) : ℂ))
    (fun i _ => pair_sum hN i (g*i))
  have ht := ((hasSum_ite_eq (0:Point) (1:ℝ)).add
      (summable_mass hg hgN hc (by norm_num : (1:ℝ)<2)).hasSum).mul_left (N:ℝ)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  exact h.unique ((Complex.hasSum_ofReal.mpr ht).congr_fun (pair_sample hN g))

theorem V_eq (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) :
    (N:ℝ)^2 * errorSq N g 2 = 4 * π^4 * (V N g - 1/9) + 2 * π^2 / 3 := by
  have hN := hg.trans hgN
  have h := rule_identity hg hgN hc
  have he (i : ℕ) :
      kernel N i * kernel N (g*i) =
        1 + 2*π^2 * bern N i + 2*π^2 * bern N (g*i) +
          4*π^4 * (bern N i * bern N (g*i)) := by
    unfold kernel
    ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at h
  unfold V
  linear_combination -(N:ℝ)*h + 2*π^2*(sum_bern hN) + 2*π^2*(sum_bern_mul hN hc)

/-- A uniform comparison in one direction. -/
theorem V_compare_lower (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) :
    (N:ℝ)^2 * errorSq N g 2 ≤ 4 * π^4 * V N g := by
  rw [V_eq hg hgN hc]
  have hpi : 3/2 ≤ π^2 := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_left hpi (sq_nonneg π)]

theorem V_lower (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) :
    Real.log N / 512 ≤ V N g := by
  have h := log_bound_lower hg hgN hc (by norm_num : (1:ℝ) < 2)
  rw [Real.rpow_two] at h
  have h' := h.trans (V_compare_lower hg hgN hc)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hg.trans hgN
  have hv : 0 ≤ V N g := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num) (Real.log_nonneg hN)).trans h') (by positivity)
  have hpi : π ^ 4 ≤ (4:ℝ)^4 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le _
  linarith [mul_le_mul_of_nonneg_right hpi hv]

theorem V_upper {M : ℕ} (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g)
    (hM : ∀ c ∈ digits N g, c ≤ M) :
    V N g ≤ 4 * Z 2 * (1 + Z 2 + ((M:ℝ)+2)^(2:ℝ) *
      (1 + Real.log N / Real.log (3/2))) + 1/9 := by
  have h := log_bound_upper hg hgN hc (by norm_num : (1:ℝ) < 2) hM
  rw [Real.rpow_two] at h
  have hv : 0 ≤ (N:ℝ)^2 * errorSq N g 2 :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg (fun z => mass_nonneg N g 2 z))
  have hpi : 1 ≤ 4 * π^4 := by
    have h1 : 1 ≤ π^4 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    linarith
  have h' : V N g - 1/9 ≤ (N:ℝ)^2 * errorSq N g 2 := by
    rcases le_or_gt (V N g - 1/9) 0 with h0|h0
    · exact h0.trans hv
    · rw [V_eq hg hgN hc]
      nlinarith [mul_le_mul_of_nonneg_right hpi h0.le, sq_nonneg π]
  linarith

end QMC.Periodic
