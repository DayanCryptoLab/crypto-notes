module

public import QMC.PeriodicUpper

@[expose] public section

/-! Explicit two-sided Fourier bounds for rank-one lattice rules.
Here s = 2r > 1, and weight s k = max(1,|k|)⁻ˢ.
All constants are uniform in the numerator and denominator. -/

noncomputable section

namespace QMC.Periodic

variable {N g u v a b : ℕ} {s : ℝ}

theorem Frame.witness (h : Frame N g u v a b) (hv : 0 < v) (hs : 1 < s) :
    ∃ z : Point, dual N g z ∧ z.1.natAbs = v ∧ z.2 = b ∧
      ((↑(u/v) : ℝ) ^ s) ≤ score N s z := by
  obtain ⟨e, he, _, h2⟩ := h.orient
  let z : Point := (-e * v, b)
  have hx : z.1.natAbs = v := by simp [z, he, Int.natAbs_mul]
  have hy : z.2.natAbs = b := by simp [z]
  have hh : height z = v * b := by
    rw [height, hx, hy, max_eq_right hv, max_eq_right h.pos]
  refine ⟨z, h2, hx, rfl, Real.rpow_le_rpow (by positivity) ?_ (by linarith)⟩
  have hp := height_pos z
  rw [le_div_iff₀ (by positivity), mul_comm, hh]
  exact_mod_cast (h.limits hv).1

theorem score_neg (N : ℕ) (s : ℝ) (z : Point) : score N s (-z) = score N s z := by
  simp [score, height]

/-- A *finite* certificate for the lower bound. Distinct remainders, rather
than denominators, distinguish the vectors even when the first digit is 1. -/
theorem lower_witness (h : Frame N g u v a b) (hs : 1 < s) :
    ∃ S : Finset Point, (∀ z ∈ S, dual N g z ∧ z ≠ 0 ∧ z.1.natAbs ≤ v) ∧
      2 * powerSum s 0 (digits u v) ≤ ∑ z ∈ S, score N s z := by
  induction v using Nat.strong_induction_on generalizing u a b with
  | ind v ih =>
    by_cases hv : v = 0
    · subst v
      refine ⟨∅, by simp, ?_⟩
      rw [digits, dite_eq_left rfl]
      simp [powerSum]
    have hp := Nat.pos_of_ne_zero hv
    have hlt := Nat.mod_lt u hp
    obtain ⟨S, hS, hsum⟩ := ih (u%v) hlt (h.step hp)
    obtain ⟨z, hz, hx, hy, hbound⟩ := h.witness hp hs
    have hn : z ≠ 0 := by intro e; subst z; simp at hx; omega
    have hn' : -z ≠ 0 := neg_ne_zero.mpr hn
    have hsep : z ≠ -z := by
      intro e
      have h1 : z.2 = -z.2 := congrArg Prod.snd e
      have := h.pos
      omega
    have hx' : (-z).1.natAbs = v := by simpa
    have no : ∀ w : Point, w.1.natAbs = v → w ∉ S := by
      intro w hw hwS
      have := (hS w hwS).2.2
      omega
    refine ⟨insert z (insert (-z) S), ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hw
      · exact ⟨hz, hn, le_of_eq hx⟩
      · exact ⟨dual_neg hz, hn', le_of_eq hx'⟩
      · obtain ⟨hw,hnw,habs⟩ := hS w hw
        exact ⟨hw,hnw,habs.trans hlt.le⟩
    · rw [Finset.sum_insert (by simpa [hsep] using no z hx), Finset.sum_insert (no _ hx'),
          score_neg, digits, dite_eq_right hv,
          show powerSum s 0 (u/v :: digits v (u%v)) =
            (↑(u/v):ℝ)^s + powerSum s 0 (digits v (u%v)) by simp [powerSum]]
      linarith

theorem finite_upper (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) (hs : 1 < s)
    (S : Finset Point) :
    (N:ℝ)^s * ∑ z ∈ S, mass N g s z ≤ 4 * Z s * (1 + Z s + powerSum s 2 (digits N g)) := by
  let P := fun z => dual N g z ∧ z ≠ 0
  have h := upper_major hg hgN hc hs (S.filter P)
    (fun _ hz => (Finset.mem_filter.mp hz).2)
  rw [Finset.sum_filter] at h
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) h
  intro z _
  unfold mass
  split
  · rw [score_eq]
  · rw [mul_zero]

theorem summable_mass (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) (hs : 1 < s) :
    Summable (mass N g s) := by
  have hN := hg.trans hgN
  apply summable_of_sum_le (mass_nonneg N g s)
    (c := (4 * Z s * (1 + Z s + powerSum s 2 (digits N g))) / (N:ℝ)^s)
  intro S
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact finite_upper hg hgN hc hs S

/-- Squared error of the periodic kernel with product Fourier weights.
No restriction on the length of the continued fraction is needed. -/
theorem bounds (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) (hs : 1 < s) :
    2 * powerSum s 0 (digits N g) ≤ (N : ℝ)^s * errorSq N g s ∧
    (N : ℝ)^s * errorSq N g s ≤ 4 * Z s * (1 + Z s + powerSum s 2 (digits N g)) := by
  have hN := hg.trans hgN
  have hsum := summable_mass hg hgN hc hs
  unfold errorSq
  constructor
  · obtain ⟨S, hS, hw⟩ := lower_witness (init hgN.le) hs
    have hl := hsum.sum_le_tsum S (fun z _ => mass_nonneg N g s z)
    refine hw.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hd, hn, _⟩ := hS z hz
    simp [mass, hd, hn, score_eq]
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    apply hsum.tsum_le_of_sum_le
    intro S
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact finite_upper hg hgN hc hs S

end QMC.Periodic
