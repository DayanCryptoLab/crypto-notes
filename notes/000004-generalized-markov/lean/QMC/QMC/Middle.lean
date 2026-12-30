module

public import QMC.PeriodicOrder

@[expose] public section

/-! Uniform bounds for frequencies of order √N. A multiplicative lower
bound holds on the whole nonzero dual lattice. Packing by square bins
then gives a bound independent of the denominator. -/
noncomputable section
namespace QMC.Periodic

open Real Finset

variable {N g u v a b M : ℕ} {s C : ℝ} {z : Point}

theorem Frame.prod_bound (h : Frame N g u v a b) (hc : u.Coprime v)
    (hM : ∀ c ∈ digits u v, c ≤ M)
    (hz : dual N g z) (hn : z ≠ 0) (hy : b ≤ z.2.natAbs) :
    N ≤ (M+2)*height z := by
  induction v using Nat.strong_induction_on generalizing u a b with
  | ind v ih =>
    by_cases hv : v = 0
    · subst v
      rw [h.terminal hc] at hy
      calc
        N ≤ z.2.natAbs := hy
        _ ≤ height z := (le_max_right _ _).trans
          (Nat.le_mul_of_pos_left _ (by positivity : 0 < max 1 z.1.natAbs))
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    have hp := Nat.pos_of_ne_zero hv
    rw [digits,dite_eq_right hv] at hM
    by_cases hlt : z.2.natAbs < a + u/v*b
    · have hx := h.gap hp hz hn hlt
      have hr := (h.limits hp).2
      have h1 := hM (u/v) (List.mem_cons_self ..)
      rw [mul_comm]
      exact hr.trans (Nat.mul_le_mul (Nat.mul_le_mul
        (hx.trans (le_max_right _ _)) (hy.trans (le_max_right _ _))) (by omega))
    · exact ih _ (Nat.mod_lt u hp) (h.step hp) (coprime_step hc)
        (fun c h => hM c (List.mem_cons_of_mem _ h)) (le_of_not_gt hlt)

/-- Multiplicative separation including the axes. -/
theorem prod_bound (hgN : g < N) (hc : N.Coprime g)
    (hM : ∀ c ∈ digits N g, c ≤ M) (hz : dual N g z) (hn : z ≠ 0) :
    N ≤ (M+2)*height z := by
  by_cases hy : z.2 = 0
  · have hx : (N:ℤ) ∣ z.1 := by simpa [dual,hy] using hz
    have hx' : z.1 ≠ 0 := fun he => hn (Prod.ext he hy)
    have hd : N ∣ z.1.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hx
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hx') hd
    have h1 : N ≤ height z := by simpa [height,hy] using h.trans (le_max_right 1 z.1.natAbs)
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact (init hgN.le).prod_bound hc hM hz hn (Int.natAbs_pos.mpr hy)

/-- L-infinity separation for a nonzero dual vector. -/
theorem square_separation (hgN : g < N) (hc : N.Coprime g)
    (hM : ∀ c ∈ digits N g, c ≤ M) (hz : dual N g z) (hn : z ≠ 0) :
    √(N:ℝ) ≤ √((M:ℝ)+2) * max |(z.1:ℝ)| |(z.2:ℝ)| := by
  let m := max z.1.natAbs z.2.natAbs
  have h1 : 1 ≤ m := by
    by_contra! e
    apply hn
    unfold m at e
    exact Prod.ext (by change z.1 = 0; omega) (by change z.2 = 0; omega)
  have h2 : height z ≤ m^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (max_le h1 (le_max_left ..)) (max_le h1 (le_max_right ..))
  have h3 : N ≤ (M+2)*m^2 :=
    (prod_bound hgN hc hM hz hn).trans (Nat.mul_le_mul_left _ h2)
  have h4 : (m:ℝ) = max |(z.1:ℝ)| |(z.2:ℝ)| := by
    simp [m]
  rw [← h4, Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
  exact ⟨by positivity, by exact_mod_cast h3⟩

private def bin (N M : ℕ) (C : ℝ) (x : ℤ) : ℕ :=
  ⌊(((x:ℝ)/√(N:ℝ)) + C) * √((M:ℝ)+2)⌋₊

private theorem bin_mem (hN : 0 < N) (M : ℕ) {x : ℤ} (hx : |(x:ℝ)| ≤ C * √(N:ℝ)) :
    bin N M C x ∈ range (⌊2*C*√((M:ℝ)+2)⌋₊ + 1) := by
  have h1 := (div_le_iff₀ (by positivity : 0 < √(N:ℝ))).mpr
    ((le_abs_self _).trans hx)
  rw [mem_range, Nat.lt_succ_iff]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private theorem bin_tight (hN : 0 < N) {x y : ℤ} (hx : |(x:ℝ)| ≤ C * √(N:ℝ))
    (hy : |(y:ℝ)| ≤ C * √(N:ℝ)) (he : bin N M C x = bin N M C y) :
    √((M:ℝ)+2) * |((x-y:ℤ):ℝ)| < √(N:ℝ) := by
  let A := √((M:ℝ)+2)
  let B := √(N:ℝ)
  have hb : 0 < B := by unfold B; positivity
  have ha : 0 < A := by unfold A; positivity
  have hp {w : ℤ} (hw : |(w:ℝ)| ≤ C * B) : 0 ≤ ((w:ℝ)/B+C)*A := by
    have hh := (le_div_iff₀ hb).mpr (show -C*B ≤ (w:ℝ) by
      rw [neg_mul]; exact (abs_le.mp hw).1)
    exact mul_nonneg (by linarith) ha.le
  have h1 := Nat.floor_le (hp hx)
  have h2 := Nat.floor_le (hp hy)
  have h3 := Nat.lt_floor_add_one (((x:ℝ)/B+C)*A)
  have h4 := Nat.lt_floor_add_one (((y:ℝ)/B+C)*A)
  change ⌊((x:ℝ)/B+C)*A⌋₊ = ⌊((y:ℝ)/B+C)*A⌋₊ at he
  rw [he] at h1 h3
  have hh : |((x:ℝ)/B+C)*A - ((y:ℝ)/B+C)*A| < 1 := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  rw [show ((x:ℝ)/B+C)*A - ((y:ℝ)/B+C)*A = A*((x:ℝ)-y)/B by ring,
      abs_div, abs_of_pos hb, abs_mul, abs_of_pos ha, div_lt_iff₀ hb, one_mul] at hh
  rwa [Int.cast_sub]

/-- Number of dual vectors in an arbitrary centered square of radius C√N. -/
theorem box_card (hgN : g < N) (hc : N.Coprime g)
    (hM : ∀ c ∈ digits N g, c ≤ M) (S : Finset Point)
    (hS : ∀ z ∈ S, dual N g z ∧ |(z.1:ℝ)| ≤ C * √(N:ℝ) ∧ |(z.2:ℝ)| ≤ C * √(N:ℝ)) :
    S.card ≤ (⌊2*C*√((M:ℝ)+2)⌋₊ + 1)^2 := by
  have hN : 0 < N := by omega
  let I := range (⌊2*C*√((M:ℝ)+2)⌋₊ + 1)
  let f : Point → ℕ × ℕ := fun z => (bin N M C z.1, bin N M C z.2)
  have hinto : Set.MapsTo f ↑S ↑(I ×ˢ I) := by
    intro z hz
    exact mem_product.mpr ⟨bin_mem hN M (hS z hz).2.1, bin_mem hN M (hS z hz).2.2⟩
  have hinj : Set.InjOn f ↑S := by
    intro z hz w hw he
    by_contra hn
    obtain ⟨hdu,hx,hy⟩ := hS z hz
    obtain ⟨hdv,hx',hy'⟩ := hS w hw
    have h1 := bin_tight (M:=M) hN hx hx' (congrArg Prod.fst he)
    have h2 := bin_tight (M:=M) hN hy hy' (congrArg Prod.snd he)
    have h3 := square_separation hgN hc hM (dual_sub hdu hdv) (sub_ne_zero.mpr hn)
    rw [mul_max_of_nonneg _ _ (by positivity)] at h3
    exact (not_lt_of_ge h3) (max_lt h1 h2)
  simpa [I,pow_two] using card_le_card_of_injOn f hinto hinj

/-- Stronger than the middle-window estimate: arbitrary finite subsets
of the square suffice, with no inner cutoff and no smoothness restriction. -/
theorem middle_scale (hgN : g < N) (hc : N.Coprime g)
    (hM : ∀ c ∈ digits N g, c ≤ M) (hs : 0 ≤ s) (S : Finset Point)
    (hS : ∀ z ∈ S, dual N g z ∧ z ≠ 0 ∧ |(z.1:ℝ)| ≤ C * √(N:ℝ) ∧ |(z.2:ℝ)| ≤ C * √(N:ℝ)) :
    (N:ℝ)^s * ∑ z ∈ S, weight s z.1 * weight s z.2 ≤
      (((⌊2*C*√((M:ℝ)+2)⌋₊ + 1 : ℕ) : ℝ)^2) * ((M:ℝ)+2)^s := by
  have hcard := box_card hgN hc hM (C:=C) S (fun z hz => ⟨(hS z hz).1,(hS z hz).2.2⟩)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _z ∈ S, ((M:ℝ)+2)^s := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hd,hn,_⟩ := hS z hz
      rw [← score_eq, score]
      apply Real.rpow_le_rpow (by positivity) _ hs
      rw [div_le_iff₀ (by exact_mod_cast height_pos z : (0:ℝ) < height z)]
      exact_mod_cast prod_bound hgN hc hM hd hn
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end QMC.Periodic
