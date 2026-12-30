module

public import QMC.PeriodicDigits
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

/-! Orthogonality of Fourier characters on the N-point rule. -/
noncomputable section

namespace QMC.Periodic

open Real Complex

variable {N g : ℕ}

/-- The elementary phase at index i. -/
def wave (N i : ℕ) (m : ℤ) : ℂ :=
  Complex.exp ((m:ℂ)*(2*π*I)/N * i)

theorem wave_fourier (hN : 0 < N) (i : ℕ) (m : ℤ) :
    wave N i m = AddCircle.fourier m ((((i % N:ℕ):ℝ)/N : ℝ) : UnitAddCircle) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hi : (↑(i%N) : ℂ) + (N : ℂ) * ↑(i/N) = i := by exact_mod_cast Nat.mod_add_div i N
  rw [wave, AddCircle.fourier_coe_apply, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast, Complex.ofReal_one, div_one]
  have he : (m:ℂ)*(2*π*I)/N * i =
      2*π*I*m*((↑(i%N):ℂ)/N) + (↑(m * (i/N:ℕ) : ℤ):ℂ)*(2*π*I) := by
    rw [← hi, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem wave_orthogonal (hN : 0 < N) (m : ℤ) :
    ∑ i ∈ Finset.range N, wave N i m = if (N:ℤ) ∣ m then (N:ℂ) else 0 := by
  let r : ℂ := Complex.exp ((m:ℂ)*(2*π*I)/N)
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hw (i : ℕ) : wave N i m = r^i := by
    rw [wave, mul_comm, Complex.exp_natCast_mul]
  have hr : r = 1 ↔ (N:ℤ) ∣ m := by
    unfold r
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k,hk⟩
      rw [div_eq_iff hn] at hk
      have he : (m:ℂ) = N * (k:ℂ) := by
        apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
        rw [hk]
        ring
      exact ⟨k, by exact_mod_cast he⟩
    · rintro ⟨k,rfl⟩
      refine ⟨k, ?_⟩
      rw [Int.cast_mul, Int.cast_natCast]
      field_simp
  have hpow : r^N = 1 := by
    unfold r
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hn, Complex.exp_int_mul_two_pi_mul_I]
  simp_rw [hw]
  split
  · rename_i h
    simp [hr.mpr h]
  · rename_i h
    rw [geom_sum_eq (mt hr.mp h), hpow, sub_self, zero_div]

theorem wave_dual (hN : 0 < N) (g : ℕ) (z : Point) :
    ∑ i ∈ Finset.range N, wave N i z.1 * wave N (g*i) z.2 =
      if dual N g z then (N:ℂ) else 0 := by
  refine Eq.trans ?_ (wave_orthogonal hN (z.1 + (g:ℤ)*z.2))
  apply Finset.sum_congr rfl
  intro i _
  rw [wave,wave,wave,← Complex.exp_add]
  congr 1
  push_cast
  ring

end QMC.Periodic
