module

public import QMC.WindowExchange

@[expose] public section

/-! The two product norms give the same asymptotic constant. The extra
one-dimensional factor leaves a bounded scaled sum in each direction. -/

noncomputable section

namespace QMC.Window
open QMC.Periodic QMC.CF Finset

variable {N g a b M : ℕ} {s : ℝ} {w : List ℤ} {z : Point}

def bounded (w : List ℤ) (M : ℕ) := ∀ c ∈ w, c.toNat ≤ M

theorem periodic_bounded (w : List ℤ) :
    ∃ M : ℕ, ∀ n : ℕ, bounded (periodic w n) M := by
  refine ⟨w.toFinset.sup Int.toNat,?_⟩
  intro n c hc
  have hm : c ∈ copies w (n+1) := List.mem_of_mem_take hc
  obtain ⟨v,hv,hc'⟩ := List.mem_flatten.mp hm
  have hv' : v = w := (List.mem_replicate.mp hv).2
  exact le_sup (f:=Int.toNat) (List.mem_toFinset.mpr (hv' ▸ hc'))

theorem word_height_frame (hw : Good w) (hm : bounded w M)
    (h : Frame N g (denom w) (numer w) a b)
    (hz : dual N g z) (hn : z ≠ 0) (hy : b ≤ z.2.natAbs) :
    N ≤ (M+2)*height z := by
  induction w generalizing a b with
  | nil =>
    have hd := h.det
    simp [denom,numer] at hd
    rw [hd]
    calc
      b ≤ z.2.natAbs := hy
      _ ≤ height z := (le_max_right _ _).trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0 < max 1 z.1.natAbs))
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    have hcm := hm c List.mem_cons_self
    have hc' : 1 ≤ c.toNat := by omega
    rw [num_cons] at h
    by_cases hlt : z.2.natAbs < a + c.toNat*b
    · have h1 : c.toNat ≤ denom (c::w) / denom w :=
        (Nat.le_div_iff_mul_le (den_pos hw.tail)).mpr
          (by rw [den_cons hw]; exact Nat.le_add_left _ _)
      have hx := h.gap (den_pos hw.tail) hz hn
        (hlt.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right b h1) a))
      have h2 : denom (c::w) ≤ (M+1)*denom w := by
        rw [den_cons hw,add_mul,one_mul,add_comm]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hcm) (num_le hw.tail)
      calc
        N = denom (c::w) * b + denom w * a := h.det
        _ ≤ (M+1)*denom w*b + denom w * b :=
          Nat.add_le_add (Nat.mul_le_mul_right b h2) (Nat.mul_le_mul_left _ h.den)
        _ = (M+2)*(denom w*b) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (hx.trans (le_max_right _ _)) (hy.trans (le_max_right _ _)))
    · exact ih hw.tail (fun c hc => hm _ (List.mem_cons_of_mem _ hc))
        (step h hc' (num_le hw.tail) (den_cons hw)) (le_of_not_gt hlt)

theorem word_height (hw : Good w) (hm : bounded w M)
    (hz : dual (denom w) (numer w) z) (hn : z ≠ 0) :
    denom w ≤ (M+2)*height z := by
  by_cases hy : z.2 = 0
  · have hx : (denom w:ℤ) ∣ z.1 := by simpa [dual,hy] using hz
    have hx' : z.1 ≠ 0 := fun he => hn (Prod.ext he hy)
    have hd : denom w ∣ z.1.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hx
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hx') hd
    have h1 : denom w ≤ height z := by
      simpa [height,hy] using h.trans (le_max_right 1 z.1.natAbs)
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact word_height_frame hw hm (init (num_le hw)) hz hn (Int.natAbs_pos.mpr hy)

def localBudget (s : ℝ) (M : ℕ) :=
  ((M:ℝ)+2)^s * (∑' k : ℤ, weight s k)

def corrBudget (s : ℝ) (M : ℕ) :=
  localBudget s M + localBudget s M + (2*Z s + 4*(Z s*Z s))

def scaledCorrection (N g : ℕ) (s : ℝ) (z : Point) :=
  (N:ℝ)^s * correction N g s Prod.fst z

theorem small_sum (hs : 1 < s) (hw : Good w) (hm : bounded w M)
    (d : Bool) (S : Finset Point)
    (hS : ∀ z ∈ S, dual (denom w) (numer w) z ∧ z ≠ 0 ∧
      z.2.natAbs < denom w ∧ decide (0 < z.2) = d) :
    ∑ z ∈ S, scaledCorrection (denom w) (numer w) s z ≤ localBudget s M := by
  have hi : Set.InjOn Prod.fst (↑S : Set Point) := by
    intro z hz y hy hx
    obtain ⟨hd,_,hl,he⟩ := hS _ hz
    obtain ⟨hd',_,hl',he'⟩ := hS _ hy
    have hh := same_sign_diff (he.trans he'.symm) hl hl'
    have hdiv : (denom w:ℤ) ∣ z.2 - y.2 := (num_den_coprime hw).isCoprime.dvd_of_dvd_mul_left
      (by simpa [dual,hx] using dual_sub hd hd')
    exact Prod.ext hx (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa)))
  calc
    _ ≤ ∑ z ∈ S, ((M:ℝ)+2)^s * weight s z.1 := by
      apply sum_le_sum
      intro z hz
      have hh := word_height hw hm (hS z hz).1 (hS z hz).2.1
      rw [scaledCorrection,correction,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
      refine (scaled_le _ _ _ _).trans ?_
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      rw [div_le_iff₀ (by exact_mod_cast height_pos z : 0 < (height z:ℝ))]
      exact_mod_cast hh
    _ = ((M:ℝ)+2)^s * (∑ k ∈ S.image Prod.fst, weight s k) := by
      rw [sum_image hi,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((QMC.Quadrature.weight_summable hs).sum_le_tsum _
      (fun _ _ => by unfold weight; positivity)) (by positivity)

theorem large_sum (hs : 1 < s) (hN : 0 < N) (hcop : N.Coprime g)
    (S : Finset Point)
    (hS : ∀ z ∈ S, dual N g z ∧ z ≠ 0 ∧ N ≤ z.2.natAbs) :
    ∑ z ∈ S, scaledCorrection N g s z ≤ 2*Z s + 4*(Z s * Z s) := by
  have h : Major N s (fun z => dual N g z ∧ z ≠ 0 ∧ N ≤ z.2.natAbs)
      (2*Z s + 4*(Z s * Z s)) := by
    apply Major.split (fun z => z.1 = 0)
    · exact (vertical hcop hs).mono (fun z hz => ⟨hz.1.1,hz.1.2.1,hz.2⟩)
    exact (tail hN hcop hs).mono (fun z hz => ⟨hz.1.1,hz.2,hz.1.2.2⟩)
  apply le_trans _ (h S hS)
  apply sum_le_sum
  intro z _
  rw [scaledCorrection,correction,← mul_assoc]
  exact (mul_le_of_le_one_right
    (mul_nonneg (by positivity) (mass_nonneg N g s z)) (weight_le hs _)).trans
      (scaled_le N g s z)


theorem correction_bound (hs : 1 < s) (hw : Good w) (hm : bounded w M) :
    (denom w:ℝ)^s * ∑' z, correction (denom w) (numer w) s Prod.fst z ≤ corrBudget s M := by
  let N := denom w
  let g := numer w
  let F := scaledCorrection N g s
  have hsum : Summable F :=
    (correction_summable N g hs Prod.fst).mul_left _
  rw [← tsum_mul_left]
  apply hsum.tsum_le_of_sum_le
  intro S
  let T := S.filter (fun z => dual N g z ∧ z ≠ 0)
  have hT : ∀ z ∈ T, dual N g z ∧ z ≠ 0 := fun _ hz => (mem_filter.mp hz).2
  have he : ∑ z ∈ S, F z = ∑ z ∈ T, F z := by
    apply (sum_subset (filter_subset _ S) ?_).symm
    intro z hz hn
    have hd : ¬ (dual N g z ∧ z ≠ 0) := fun h => hn (mem_filter.mpr ⟨hz,h⟩)
    simp [F,scaledCorrection,correction,mass,hd]
  let U := T.filter (fun z => z.2.natAbs < N)
  have hU : ∀ z ∈ U, dual N g z ∧ z ≠ 0 ∧ z.2.natAbs < N := by
    intro z hz
    obtain ⟨ht,hl⟩ := mem_filter.mp hz
    exact ⟨(hT z ht).1,(hT z ht).2,hl⟩
  rw [he,← sum_filter_add_sum_filter_not T (fun z => z.2.natAbs < N),corrBudget]
  apply add_le_add
  · rw [← sum_filter_add_sum_filter_not U (fun z => 0 < z.2)]
    apply add_le_add
    · apply small_sum hs hw hm true
      intro z hz
      obtain ⟨ht,hl⟩ := mem_filter.mp hz
      exact ⟨(hU z ht).1,(hU z ht).2.1,(hU z ht).2.2,decide_eq_true hl⟩
    · apply small_sum hs hw hm false
      intro z hz
      obtain ⟨ht,hl⟩ := mem_filter.mp hz
      exact ⟨(hU z ht).1,(hU z ht).2.1,(hU z ht).2.2,decide_eq_false hl⟩
  · apply large_sum hs (den_pos hw) (num_den_coprime hw)
    intro z hz
    obtain ⟨ht,hl⟩ := mem_filter.mp hz
    exact ⟨(hT z ht).1,(hT z ht).2,le_of_not_gt hl⟩

def scaledAlt (s : ℝ) (w : List ℤ) :=
  (denom w:ℝ)^s * altErrorSq (denom w) (numer w) s

theorem alt_difference (hs : 1 < s) (hw : Good w) (hm : bounded w M) :
    |scaledAlt s w - scaled s w| ≤ 2*corrBudget s M := by
  let N := denom w
  let g := numer w
  have hm' : bounded w.reverse M := fun c hc => hm c (List.mem_reverse.mp hc)
  have hx := correction_bound hs hw hm
  have hy := correction_bound hs hw.reverse hm'
  rw [correction_reverse s hw,show denom w.reverse = denom w by simp [denom,q_reverse]] at hy
  have hm1 := mass_sum N g hs
  have hm2 := Summable.of_nonneg_of_le
    (fun z => (compare_mass (N:=N) (g:=g) hs z).1)
    (fun z => (compare_mass hs z).2.1) hm1
  have hn := hm2.tsum_le_tsum (fun z => (compare_mass hs z).2.1) hm1
  have he := (hm1.sub hm2).tsum_le_tsum (fun z => difference_mass N g hs z)
    ((correction_summable N g hs Prod.fst).add (correction_summable N g hs Prod.snd))
  rw [hm1.tsum_sub hm2,(correction_summable N g hs Prod.fst).tsum_add
    (correction_summable N g hs Prod.snd)] at he
  rw [abs_sub_comm,scaled,scaledAlt,errorSq,altErrorSq,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hn
      (by positivity : 0 ≤ (N:ℝ)^s))),← mul_sub]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)^s)).trans
  rw [mul_add,two_mul]
  exact add_le_add hx hy

end QMC.Window
