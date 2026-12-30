module

public import QMC.PeriodicMajorant

@[expose] public section

/-! A bound for all points on the axes and in the infinitely many terminal
strips. Combined with Frame.strip, this controls the whole dual lattice. -/
noncomputable section

namespace QMC.Periodic

variable {N g u v a b : ℕ} {s : ℝ} {P : Point → Prop}

private theorem sign_abs_eq {x y : ℤ} (hs : decide (0 < x) = decide (0 < y))
    (h : x.natAbs = y.natAbs) : x = y := by
  have h' : 0 < x ↔ 0 < y := by simpa using hs
  omega

private theorem axis (I : Point → ℤ) (hs : 1 < s)
    (hinj : Set.InjOn I {z | P z}) (hd : ∀ z, P z → (N:ℤ) ∣ I z)
    (hx : ∀ z, P z → I z ≠ 0 ∧ (I z).natAbs ≤ height z) :
    Major N s P (2 * Z s) := by
  apply Major.bySign I
  intro d
  have exact_div : ∀ z, P z → N * ((I z).natAbs / N) = (I z).natAbs := by
    intro z hz
    apply Nat.mul_div_cancel'
    simpa using (Int.natAbs_dvd_natAbs.mpr (hd z hz))
  conv => rhs; rw [← one_mul (Z s)]
  refine Major.inject (pterm s) pterm_nonneg (pterm_summable hs)
    (fun z => (I z).natAbs / N) zero_le_one ?_ ?_
  · intro z hz w hw eq
    apply hinj hz.1 hw.1
    apply sign_abs_eq (hz.2.trans hw.2.symm)
    dsimp only at eq
    rw [← exact_div z hz.1, ← exact_div w hw.1, eq]
  · rintro z ⟨hz,_⟩
    obtain ⟨hn, hl⟩ := hx z hz
    have he := exact_div z hz
    have hp : 0 < (I z).natAbs / N := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
      omega
    simpa using (score_upper (A:=1) (N:=N) (z:=z) hs hp (by simpa [he] using hl))

private theorem vert_dvd (hc : N.Coprime g) {z : Point} (hz : dual N g z)
    (hx : z.1 = 0) : (N:ℤ) ∣ z.2 :=
  hc.isCoprime.dvd_of_dvd_mul_left (by simpa [dual, hx] using hz)

theorem horizontal (hs : 1 < s) :
    Major N s (fun z => dual N g z ∧ z ≠ 0 ∧ z.2 = 0) (2 * Z s) := by
  refine axis Prod.fst hs ?_ ?_ ?_
  · intro z hz w hw h
    exact Prod.ext h (hz.2.2.trans hw.2.2.symm)
  · rintro z ⟨hz,_,hy⟩
    simpa [dual, hy] using hz
  · rintro z ⟨_,hn,hy⟩
    exact ⟨fun hx => hn (Prod.ext hx hy), by simp [height, hy]⟩

theorem vertical (hc : N.Coprime g) (hs : 1 < s) :
    Major N s (fun z => dual N g z ∧ z ≠ 0 ∧ z.1 = 0) (2 * Z s) := by
  refine axis Prod.snd hs ?_ ?_ ?_
  · intro z hz w hw h
    exact Prod.ext (hz.2.2.trans hw.2.2.symm) h
  · rintro z ⟨hz,_,hx⟩
    exact vert_dvd hc hz hx
  · rintro z ⟨_,hn,hx⟩
    exact ⟨fun hy => hn (Prod.ext hx hy), by simp [height, hx]⟩

theorem tail (hN : 0 < N) (hc : N.Coprime g) (hs : 1 < s) :
    Major N s (fun z => dual N g z ∧ z.1 ≠ 0 ∧ N ≤ z.2.natAbs)
      (4 * (Z s * Z s)) := by
  let F : ℕ × ℕ → ℝ := fun k => pterm s k.1 * pterm s k.2
  have hp := pterm_summable hs
  have hp0 : 0 ≤ pterm s := pterm_nonneg
  have hf : Summable F := hp.mul_of_nonneg hp hp0 hp0
  have hf0 : 0 ≤ F := fun k => mul_nonneg (hp0 k.1) (hp0 k.2)
  have ht : ∑' k, F k = Z s * Z s := by
    rw [hf.tsum_prod]
    simp only [F, tsum_mul_left, tsum_mul_right, Z]
  apply Major.quadrants
  intro d e
  rw [← ht, ← one_mul (∑' k, F k)]
  refine Major.inject F hf0 hf (fun z => (z.1.natAbs,z.2.natAbs / N))
    zero_le_one ?_ ?_
  · intro z hz w hw eq
    obtain ⟨⟨hz,_,_⟩, dx, dy⟩ := hz
    obtain ⟨⟨hw,_,_⟩, ex, ey⟩ := hw
    have hx := sign_abs_eq (dx.trans ex.symm) (congrArg Prod.fst eq)
    have hy := same_bin (dy.trans ey.symm) hN (congrArg Prod.snd eq)
    have hd : (N : ℤ) ∣ z.2 - w.2 := vert_dvd hc (dual_sub hz hw) (sub_eq_zero.mpr hx)
    exact Prod.ext hx (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa)))
  · rintro z ⟨⟨_,hx,hy⟩,_,_⟩
    have hy' : 1 ≤ z.2.natAbs / N := (Nat.le_div_iff_mul_le hN).mpr (by simpa)
    have hx' : 0 < z.1.natAbs := by omega
    have hm : N * (z.1.natAbs * (z.2.natAbs/N)) ≤ 1 * height z := by
      rw [one_mul, mul_left_comm, height]
      exact Nat.mul_le_mul (le_max_right _ _) ((Nat.mul_div_le _ _).trans (le_max_right _ _))
    have hl := score_upper hs (by exact Nat.mul_pos hx' hy') hm
    simp only [F, pterm, one_mul, one_div_mul_one_div]
    rw [pterm, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Nat.cast_one, Real.one_rpow, one_mul] at hl
    exact hl

theorem coprime_step (huv : u.Coprime v) : v.Coprime (u%v) := by
  rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
  exact huv.symm

/-- Euclidean descent, bounding one denominator block at each step. -/
theorem off_axis (hN : 0 < N) (hc : N.Coprime g) (hs : 1 < s)
    (h : Frame N g u v a b) (huv : u.Coprime v) :
    Major N s (fun z => dual N g z ∧ z.1 ≠ 0 ∧ b ≤ z.2.natAbs)
      (4 * Z s * (Z s + powerSum s 2 (digits u v))) := by
  induction v using Nat.strong_induction_on generalizing u a b with
  | ind v ih =>
    by_cases hv : v = 0
    · subst v
      have hb := h.terminal huv
      rw [digits, dite_eq_left rfl, hb, show powerSum s 2 [] = 0 by simp [powerSum], add_zero, mul_assoc]
      exact tail hN hc hs
    · have hp := Nat.pos_of_ne_zero hv
      have nxt := ih (u%v) (Nat.mod_lt u hp) (h.step hp) (coprime_step huv)
      have strip := h.strip hp hs
      rw [digits, dite_eq_right hv, show powerSum s 2 (u/v :: digits v (u%v)) =
          ((u/v+2:ℕ):ℝ)^s + powerSum s 2 (digits v (u%v)) by simp [powerSum]]
      rw [show 4 * Z s * (Z s + (((u/v+2:ℕ):ℝ)^s + powerSum s 2 (digits v (u%v)))) =
          4 * (((u / v + 2 : ℕ):ℝ)^s * Z s) +
          4 * Z s * (Z s + powerSum s 2 (digits v (u%v))) by ring]
      apply Major.split (fun z => z.2.natAbs < a + u/v*b)
      · exact strip.mono (fun z hz => ⟨hz.1.1,hz.1.2.2,hz.2⟩)
      · exact nxt.mono (fun z hz => ⟨hz.1.1,hz.1.2.1,le_of_not_gt hz.2⟩)

theorem upper_major (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) (hs : 1 < s) :
    Major N s (fun z => dual N g z ∧ z ≠ 0)
      (4 * Z s * (1 + Z s + powerSum s 2 (digits N g))) := by
  have hN := hg.trans hgN
  rw [show 4 * Z s * (1 + Z s + powerSum s 2 (digits N g)) =
    2 * Z s + (2 * Z s + 4 * Z s * (Z s + powerSum s 2 (digits N g))) by ring]
  apply Major.split (fun z => z.2 = 0)
  · exact (horizontal hs).mono (fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩)
  apply Major.split (fun z => z.1 = 0)
  · exact (vertical hc hs).mono (fun z hz => ⟨hz.1.1.1, hz.1.1.2, hz.2⟩)
  apply (off_axis hN hc hs (init hgN.le) hc).mono
  rintro z ⟨⟨⟨hz,_⟩, hy⟩, hx⟩
  exact ⟨hz, hx, by omega⟩

end QMC.Periodic
