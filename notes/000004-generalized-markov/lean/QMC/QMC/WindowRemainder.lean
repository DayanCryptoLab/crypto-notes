module

public import QMC.WindowLattice

@[expose] public section

/-! Both endpoint terms of the scale decomposition are bounded uniformly
in the sample size and the continued-fraction digits. -/

noncomputable section

namespace QMC.Window
open QMC.Periodic Finset

variable {N g : ℕ} {s : ℝ}

theorem half (hcop : N.Coprime g) (hs : 1 < s) :
    Major N s (fun z => dual N g z ∧ z.1 ≠ 0 ∧
      N ≤ 2*z.2.natAbs ∧ z.2.natAbs < N) (4 * ((2:ℝ)^s * Z s)) := by
  apply Major.quadrants
  intro d e
  refine Major.inject (pterm s) pterm_nonneg (pterm_summable hs)
    (fun z => z.1.natAbs) (by positivity) ?_ ?_
  · intro z hz w hw eq
    obtain ⟨⟨hz,_,_,hy⟩,dx,dy⟩ := hz
    obtain ⟨⟨hw,_,_,hy'⟩,ex,ey⟩ := hw
    have hx : z.1 = w.1 := by
      have hh : 0 < z.1 ↔ 0 < w.1 := by simpa using dx.trans ex.symm
      dsimp only at eq
      omega
    have hl := same_sign_diff (dy.trans ey.symm) hy hy'
    have hd : (N:ℤ) ∣ z.2-w.2 :=
      hcop.isCoprime.dvd_of_dvd_mul_left
        (by simpa [dual,hx] using dual_sub hz hw)
    exact Prod.ext hx (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa)))
  · rintro z ⟨⟨_,hx,hy,_⟩,_,_⟩
    have hm : N*z.1.natAbs ≤ 2*height z := by
      rw [height,← mul_assoc, Nat.mul_comm N]
      calc
        _ ≤ z.1.natAbs * (2*z.2.natAbs) := Nat.mul_le_mul_left _ hy
        _ = 2*z.1.natAbs*z.2.natAbs := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) (le_max_right _ _)
    simpa using score_upper hs (by omega : 0 < z.1.natAbs) hm

theorem end_major (hN : 0 < N) (hcop : N.Coprime g) (hs : 1 < s) :
    Major N s (fun z => dual N g z ∧ z ≠ 0 ∧ N ≤ 2*z.2.natAbs)
      (2*Z s + (4*(Z s * Z s) + 4*((2:ℝ)^s * Z s))) := by
  apply Major.split (fun z => z.1 = 0)
  · exact (vertical hcop hs).mono (fun z hz => ⟨hz.1.1,hz.1.2.1,hz.2⟩)
  apply Major.split (fun z => N ≤ z.2.natAbs)
  · exact (tail hN hcop hs).mono (fun z hz => ⟨hz.1.1.1,hz.1.2,hz.2⟩)
  exact (half hcop hs).mono
    (fun z hz => ⟨hz.1.1.1,hz.1.2,hz.1.1.2.2,lt_of_not_ge hz.2⟩)

theorem bounded_by_major {C : ℝ} {P : Point → Prop} {f : Point → ℝ}
    (hm : Major N s P C) (hsum : Summable f)
    (hP : ∀ z, f z ≠ 0 → P z) (h : ∀ z, f z ≤ score N s z) :
    ∑' z, f z ≤ C := by
  classical
  apply hsum.tsum_le_of_sum_le
  intro S
  have he : ∑ z ∈ S, f z = ∑ z ∈ S.filter P, f z := by
    apply (sum_subset (filter_subset P S) ?_).symm
    intro z hz hn
    by_contra h0
    exact hn (mem_filter.mpr ⟨hz,hP z h0⟩)
  rw [he]
  exact (sum_le_sum (fun z _ => h z)).trans (hm _ (fun _ hz => (mem_filter.mp hz).2))

theorem scaled_le (N g : ℕ) (s : ℝ) (z : Point) :
    (N:ℝ)^s * mass N g s z ≤ score N s z := by
  rw [mass]
  split
  · exact (score_eq N s z).symm.le
  · rw [mul_zero]; exact score_nonneg N s z

theorem end_bound (hN : 0 < N) (hcop : N.Coprime g) (hs : 1 < s) :
    cutoff N g s N ≤ 2*Z s + (4*(Z s * Z s) + 4*((2:ℝ)^s * Z s)) := by
  apply bounded_by_major (end_major hN hcop hs) (above_sum N g hs N) _
    (fun z => (above_bounds N g s N z).2.trans (scaled_le N g s z))
  intro z hz
  by_cases hd : dual N g z ∧ z ≠ 0
  · refine ⟨hd.1,hd.2,?_⟩
    by_contra! h
    have hl : |(z.2:ℝ)/N| ≤ 1/2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (N:ℝ)), ← cast_abs, div_le_iff₀ (by positivity)]
      linarith [show 2*(z.2.natAbs:ℝ) < N by exact_mod_cast h]
    exact hz (by rw [above,ramp_zero hl,mul_zero])
  · exact (hz (by simp [above,mass,hd])).elim

theorem start_bound (N g : ℕ) (hs : 1 < s) :
    (N:ℝ)^s * errorSq N g s - cutoff N g s 1 ≤ 2*Z s := by
  rw [errorSq,cutoff,← tsum_mul_left, ← ((mass_sum N g hs).mul_left _).tsum_sub
    (above_sum N g hs 1)]
  apply bounded_by_major (horizontal hs)
    (((mass_sum N g hs).mul_left _).sub (above_sum N g hs 1))
  · intro z hz
    by_cases hd : dual N g z ∧ z ≠ 0
    · refine ⟨hd.1,hd.2,?_⟩
      by_contra h
      have hl : 1 ≤ |(z.2:ℝ)/(↑(1:ℕ):ℝ)| := by
        rw [Nat.cast_one,div_one,← cast_abs]
        exact_mod_cast (by omega : 1 ≤ z.2.natAbs)
      exact hz (by simp only [above,ramp_one hl,mul_one,sub_self])
    · exact (hz (by simp [above,mass,hd])).elim
  · exact fun z => (sub_le_self _ (above_bounds N g s 1 z).1).trans (scaled_le N g s z)

def budget (s : ℝ) := 2*Z s + (2*Z s + (4*(Z s * Z s) + 4*((2:ℝ)^s * Z s)))

theorem remainder (hN : 0 < N) (hcop : N.Coprime g) (hs : 1 < s) :
    |(N:ℝ)^s * errorSq N g s - (cutoff N g s 1 - cutoff N g s N)| ≤ budget s := by
  have h1 : cutoff N g s 1 ≤ (N:ℝ)^s * errorSq N g s := by
    rw [errorSq,← tsum_mul_left]
    exact (above_sum N g hs 1).tsum_le_tsum (fun z => (above_bounds N g s 1 z).2)
      ((mass_sum N g hs).mul_left _)
  have h2 : 0 ≤ cutoff N g s N := tsum_nonneg (fun z => (above_bounds N g s N z).1)
  rw [abs_of_nonneg (by linarith),budget]
  linarith [start_bound N g hs,end_bound hN hcop hs]

end QMC.Window
