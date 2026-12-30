module

public import QMC.PeriodicBridge

@[expose] public section

/-! Finite Fourier transform of the second Bernoulli polynomial. The two
differences of a quadratic are combined in a telescoping polynomial. -/
noncomputable section

namespace QMC.Periodic
open Real Complex Finset

variable {N g : ℕ} {m : ℤ}

def transform (N : ℕ) (m : ℤ) : ℂ :=
  ∑ i ∈ range N, (bern N i:ℂ) * wave N i m

theorem transform_zero (hn : 0 < N) :
    transform N 0 = 1/(6*(N:ℂ)) := by
  have h : (N:ℂ) * ∑ i ∈ range N, (bern N i:ℂ) = 1/6 := by
    have h := congrArg Complex.ofReal (sum_bern hn)
    push_cast at h
    exact h
  simp only [transform,wave,Int.cast_zero,zero_mul,zero_div,Complex.exp_zero,mul_one]
  rw [eq_div_iff (mul_ne_zero (by norm_num) (by exact_mod_cast hn.ne'))]
  linear_combination 6*h

private theorem phase_sq (t : ℂ) :
    (Complex.exp (2*t*I)-1)^2 =
      -4*Complex.exp (2*t*I)*(Complex.sin t)^2 := by
  have he : Complex.exp (2*t*I) = (Complex.exp (t*I))^2 := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  rw [he, Complex.sin,neg_mul t I,Complex.exp_neg,div_pow,mul_pow _ I,Complex.I_sq]
  have hn := Complex.exp_ne_zero (t*I)
  field_simp
  ring

private def primitive (n i z : ℂ) :=
  (z-1)*(i^2-n*i)-z*(2*i+1-n)

private theorem primitive_step (n i z : ℂ) :
    primitive n (i+1) z * z - primitive n i z =
    (z-1)^2*(i^2-n*i) - 2*z^2 := by
  unfold primitive
  ring

private theorem bern_rescale (hn : 0 < N) {i : ℕ} (hi : i < N) :
    (i:ℂ)^2 - (N:ℂ)*i = (N:ℂ)^2*(bern N i:ℂ) - (N:ℂ)^2/6 := by
  rw [bern,Nat.mod_eq_of_lt hi]
  push_cast
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

private theorem transform_phase (hn : 0 < N) (hm : ¬ (N:ℤ) ∣ m) :
    let z := Complex.exp ((m:ℂ)*(2*π*I)/N)
    (N:ℂ)^2*(z-1)^2*transform N m = -2*N*z := by
  let z := Complex.exp ((m:ℂ)*(2*π*I)/N)
  let F := fun i : ℕ => primitive N i z * wave N i m
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : wave N 0 m = 1 := by simp [wave]
  have h1 : wave N N m = 1 := by
    rw [wave,div_mul_cancel₀ _ hN,Complex.exp_int_mul_two_pi_mul_I]
  have hz : ∀ i, wave N (i+1) m = z * wave N i m := by
    intro i
    unfold wave z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hF : F N - F 0 = -2*N*z := by
    unfold F
    rw [h0,h1, Nat.cast_zero,primitive,primitive]
    ring
  let C := (z-1)^2 * (N:ℂ)^2 / 6 + 2*z^2
  have hd : ∀ i ∈ range N, F (i+1)-F i =
      (N:ℂ)^2*(z-1)^2*((bern N i:ℂ)*wave N i m) - C*wave N i m := by
    intro i hi
    rw [show F (i+1) - F i =
        (primitive N ((i:ℂ)+1) z * z - primitive N i z) * wave N i m by
        simp only [F,hz,Nat.cast_add,Nat.cast_one]; ring,
      primitive_step,bern_rescale hn (mem_range.mp hi)]
    unfold C
    ring
  have hs := sum_congr (s₁:=range N) rfl hd
  rw [sum_range_sub,hF,sum_sub_distrib,← mul_sum,← mul_sum,
    wave_orthogonal hn,ite_eq_right hm,mul_zero,sub_zero] at hs
  exact hs.symm

theorem transform_sine (hn : 0 < N) (hm : ¬ (N:ℤ) ∣ m) :
    transform N m =
      Complex.ofReal (1/(2*(N:ℝ)*Real.sin (π*(m:ℝ)/N)^2)) := by
  let t := (π:ℂ)*m/N
  let z := Complex.exp ((m:ℂ)*(2*π*I)/N)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (z-1)^2 = -4*z*(Complex.sin t)^2 := by
    rw [show z = Complex.exp (2*t*I) by unfold z t; congr 1; ring]
    exact phase_sq _
  have h : (N:ℂ)^2*(z-1)^2*transform N m = -2*N*z := transform_phase hn hm
  rw [he] at h
  have heq : transform N m * (2*N*Complex.sin t ^ 2) = 1 := by
    have hnz : (-2:ℂ)*N*z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hN) hz
    apply mul_left_cancel₀ hnz
    linear_combination h
  have hd : 2*N*Complex.sin t ^ 2 ≠ 0 := by
    intro hd
    rw [hd,mul_zero] at heq
    exact zero_ne_one heq
  push_cast
  exact eq_div_of_mul_eq hd heq


private theorem inverse (hn : 0 < N) (g i : ℕ) :
    ∑ r ∈ range N, wave N i (-↑(g*r:ℕ)) * transform N r = N * (bern N (g*i):ℂ) := by
  have hw (j r : ℕ) :
      wave N i (-↑(g*r:ℕ)) * ((bern N j:ℂ)*wave N j r) =
      (bern N j:ℂ)*wave N r ((j:ℤ)-↑(g*i:ℕ)) := by
    rw [mul_left_comm,wave,wave,wave,← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [transform,mul_sum,hw]
  rw [sum_comm]
  simp only [← mul_sum,wave_orthogonal hn]
  have he : ∀ j ∈ range N,
      (bern N j:ℂ)*(if (N:ℤ) ∣ (j:ℤ)-↑(g*i:ℕ) then (N:ℂ) else 0) =
        (if j = (g*i)%N then (N:ℂ)*bern N j else 0) := by
    intro j hj
    have h : (N:ℤ) ∣ (j:ℤ)-↑(g*i:ℕ) ↔ j = g*i%N := by
      rw [← Nat.modEq_iff_dvd]
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (mem_range.mp hj),eq_comm]
    rw [if_congr h rfl rfl]
    split <;> simp [mul_comm]
  rw [sum_congr rfl he,sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.mod_lt _ hn))]
  simp only [bern,Nat.mod_mod]

theorem transform_pair (hn : 0 < N) (g : ℕ) :
    (∑ r ∈ range N, transform N (-↑(g*r:ℕ))*transform N r) =
      N * ∑ i ∈ range N, (bern N i:ℂ)*bern N (g*i) := by
  have he (r : ℕ) :
      transform N (-↑(g*r:ℕ))*transform N r =
        ∑ i ∈ range N, (bern N i:ℂ)*(wave N i (-↑(g*r:ℕ))*transform N r) := by
    rw [transform,sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  rw [sum_comm]
  simp only [← mul_sum,inverse hn]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem V_sine (hn : 0 < N) (hc : N.Coprime g) :
    V N g = 1/(4*(N:ℝ)^2) *
      (∑ r ∈ Ico 1 N, 1/(Real.sin (π*r/N)^2 * Real.sin (π*r*g/N)^2))
       + 1/9 + 1/(36*(N:ℝ)^2) := by
  let F := fun r : ℕ => transform N (-↑(g*r:ℕ)) * transform N r
  let S := fun r : ℕ => 1/(Real.sin (π*r/N)^2 * Real.sin (π*r*g/N)^2)
  have h0 : F 0 = Complex.ofReal (1/(36*(N:ℝ)^2)) := by
    simp only [F,Nat.mul_zero,Nat.cast_zero,neg_zero,transform_zero hn]
    push_cast
    rw [one_div_mul_one_div]
    congr 1
    ring
  have he : ∀ r ∈ Ico 1 N, F r = Complex.ofReal (1/(4*(N:ℝ)^2) * S r) := by
    intro r hr
    obtain ⟨hl,hu⟩ := mem_Ico.mp hr
    have hr' : ¬ N ∣ r := fun h => (by omega : r ≠ 0) (Nat.eq_zero_of_dvd_of_lt h hu)
    have hg' : ¬ N ∣ g*r := fun h => hr' (hc.dvd_of_dvd_mul_left h)
    have ha : ¬ (N:ℤ) ∣ -↑(g*r:ℕ) := by rwa [dvd_neg,Int.natCast_dvd_natCast]
    have hb : ¬ (N:ℤ) ∣ (r:ℤ) := by rwa [Int.natCast_dvd_natCast]
    unfold F
    rw [transform_sine hn ha,transform_sine hn hb,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    push_cast
    rw [show π*(-((g:ℝ)*r))/N = -(π*r*g/N) by ring,Real.sin_neg,neg_sq]
    unfold S
    rw [one_div_mul_one_div,one_div_mul_one_div]
    congr 1
    ring
  have ht := sum_Ico_eq_sub F (show 1 ≤ N from hn)
  rw [sum_range_one,h0,sum_congr rfl he,← Complex.ofReal_sum,← mul_sum] at ht
  have hp : (∑ r ∈ range N, F r) =
      Complex.ofReal ((N:ℝ) * ∑ i ∈ range N, bern N i * bern N (g*i)) := by
    push_cast
    exact transform_pair hn g
  rw [hp,← Complex.ofReal_sub] at ht
  have h := Complex.ofReal_injective ht
  unfold V
  unfold S at h
  linarith

end QMC.Periodic
