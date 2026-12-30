module

public import QMC.Reversal

@[expose] public section

/-! # A simultaneous dual witness at a recurrent maximal digit

The two neighboring denominators at a digit can be balanced up to
a factor √(M+1). The same vector then bounds both the Euclidean
and taxicab minima at infinitely many lengths.
-/

namespace QMC.CF
open QMC.Analytic

def Capped (M : ℤ) (w : List ℤ) : Prop := ∀ a ∈ w, a ≤ M

variable {l r w : List ℤ} {M : ℤ}

theorem Capped.reverse (h : Capped M w) : Capped M w.reverse :=
  fun _ hb => h _ (List.mem_reverse.mp hb)

theorem Capped.copies (h : Capped M w) (n : ℕ) : Capped M (CF.copies w n) := by
  intro a ha
  obtain ⟨b,hb,hab⟩ := List.mem_flatten.mp ha
  rw [(List.mem_replicate.mp hb).2] at hab
  exact h _ hab

theorem Capped.periodic (h : Capped M w) (n : ℕ) : Capped M (CF.periodic w n) :=
  fun _ ha => h.copies (n+1) _ (List.mem_of_mem_take ha)

theorem adjacent (hw : Good w) (hM : Capped M w) (hn : w ≠ []) :
    q w ≤ (M+1)*p w := by
  cases w with
  | nil => contradiction
  | cons c t =>
    rw [(prepend ..).1,(prepend ..).2]
    have h := mul_le_mul_of_nonneg_right (hM c List.mem_cons_self) (q_pos hw.tail).le
    linarith [(bounds hw.tail).2.1]

theorem joined_q (l r : List ℤ) (M : ℤ) :
    q (l ++ M :: r) = M*q l*q r + p l.reverse*q r + q l*p r := by
  rw [q,mat_append,Matrix.mul_apply,Fin.sum_univ_two,p_reverse]
  change mat l 1 0 * p (M::r)+ q l * q (M::r) = _
  rw [(prepend ..).1,(prepend ..).2]
  ring

theorem joined_freq (hl : Good l) (r : List ℤ) (M : ℤ) :
    freq (q (l ++ M :: r)) (p (l ++ M :: r)) (eps l*q r,q l) := by
  refine ⟨Or.inr (q_pos hl).ne',p l,?_⟩
  have hp : p (l ++ M :: r) = mat l 0 0*q r+p l*(p r+M*q r) := by
    rw [p,mat_append,Matrix.mul_apply,Fin.sum_univ_two]
    change mat l 0 0 * p (M::r)+ p l * q (M::r) = _
    rw [(prepend ..).1,(prepend ..).2]
  simp only [hp,joined_q,eps,p_reverse]
  linear_combination q r * cassini l

/-- First prefix where the squared denominator reaches q²/(M+1). -/
theorem balanced_prefix (hr : Good r) (hc : Capped M r) (hM : 2 ≤ M)
    {Q : ℤ} (hp : M+1 < Q) (ht : Q ≤ q r) :
    ∃ j : ℕ, 0 < j ∧ j ≤ r.length ∧
      Q^2 ≤ (M+1)*q (r.take j)^2 ∧ q (r.take j)^2 ≤ (M+1)*Q^2 := by
  have hh : ∃ i, Q^2 ≤ (M+1)*q (r.take i)^2 := by
    refine ⟨r.length, ?_⟩
    rw [List.take_of_length_le le_rfl]
    exact (pow_le_pow_left₀ (by omega) ht 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by omega))
  have hle : Nat.find hh ≤ r.length := by
    apply Nat.find_min' hh
    rw [List.take_of_length_le le_rfl]
    exact (pow_le_pow_left₀ (by omega) ht 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by omega))
  have hspec := Nat.find_spec hh
  have hpos : 0 < Nat.find hh := by
    by_contra! hn
    rw [show Nat.find hh = 0 by omega, List.take_zero,q_nil] at hspec
    nlinarith
  refine ⟨Nat.find hh,hpos,hle,hspec,?_⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hj' : j < r.length := by omega
  have hprev := lt_of_not_ge (Nat.find_min hh (show j < Nat.find hh by omega))
  rw [hj,List.take_succ_eq_append_getElem hj']
  have hstep : q (r.take j ++ [r[j]]) ≤ (M+1)*q (r.take j) := by
    rw [(append_step ..).2.2.2,← p_reverse]
    have hg : Good (r.take j) := fun _ ha => hr _ (List.mem_of_mem_take ha)
    have hb := (bounds hg.reverse).2.1
    rw [q_reverse] at hb
    have hu := mul_le_mul_of_nonneg_right (hc _ (List.getElem_mem hj')) (q_pos hg).le
    linarith
  have hg : Good (r.take j ++ [r[j]]) := by
    rw [← List.take_succ_eq_append_getElem hj']
    exact fun _ ha => hr _ (List.mem_of_mem_take ha)
  calc
    _ ≤ ((M+1)*q (r.take j))^2 := pow_le_pow_left₀ (q_pos hg).le hstep 2
    _ = (M+1)*((M+1)*q (r.take j)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprev.le (by omega)

private theorem arithmetic {x y N : ℤ} (hM : 2 ≤ M) (hx : 0 < x) (hy : 0 < y)
    (hx' : x^2 ≤ (M+1)*y^2) (hy' : y^2 ≤ (M+1)*x^2)
    (hN : M*x*y ≤ N) (hN' : M = 2 → 8*x*y ≤ 3*N) :
    8*(x^2+y^2) ≤ 7*N ∧ 8*(x+y)^2 ≤ 13*N := by
  have hxy := mul_pos hx hy
  have hsq : (M+1)*(x^2+y^2)^2 ≤ (M+2)^2*(x*y)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]
  have h1 : 8*x*y ≤ 3*N := by
    by_cases h : M = 2
    · exact hN' h
    · linarith only [hN,mul_le_mul_of_nonneg_right (by omega : 3 ≤ M) hxy.le,hxy]
  have h2 : 8*(x^2+y^2) ≤ 7*N := by
    by_cases h : M = 2
    · subst M
      have he : 3*(x^2+y^2) ≤ 7*(x*y) := by
        apply le_of_sq_le_sq _ (by positivity)
        linarith only [hsq,sq_nonneg (x*y)]
      linarith only [h1,he]
    · have h3 : 3 ≤ M := by omega
      have he : 2*(x^2+y^2) ≤ (M+2)*(x*y) := by
        apply le_of_sq_le_sq _ (by positivity)
        linarith only [hsq,mul_le_mul_of_nonneg_right h3 (sq_nonneg (x^2+y^2))]
      linarith only [he,hN,mul_le_mul_of_nonneg_right h3 hxy.le,hxy]
  exact ⟨h2,by linarith only [h1,h2]⟩

theorem joined_bounds (hl : Good l) (hr : Good r) (cl : Capped M l) (cr : Capped M r)
    (hM : 2 ≤ M) (hl' : l ≠ []) (hr' : r ≠ [])
    (hx : q l ^2 ≤ (M+1)*q r ^2) (hy : q r ^2 ≤ (M+1)*q l ^2) :
    8*((q l)^2+(q r)^2) ≤ 7*q (l ++ M::r) ∧
    8*(q l+q r)^2 ≤ 13*q (l ++ M::r) := by
  rw [joined_q]
  apply arithmetic hM (q_pos hl) (q_pos hr) hx hy
  · linarith only [mul_nonneg (bounds hl.reverse).1 (q_pos hr).le,
       mul_nonneg (q_pos hl).le (bounds hr).1]
  · intro he
    subst M
    have h := adjacent hl.reverse cl.reverse (List.reverse_ne_nil_iff.mpr hl')
    rw [q_reverse] at h
    linarith only [mul_le_mul_of_nonneg_right h (q_pos hr).le,
      mul_le_mul_of_nonneg_left (adjacent hr cr hr') (q_pos hl).le]

/-- Prefix consistency for an infinite word, without requiring periodicity. -/
structure Prefixes (W : ℕ → List ℤ) : Prop where
  good : ∀ m, Good (W m)
  length : ∀ m, (W m).length = m
  take : ∀ m n, m ≤ n → (W n).take m = W m

theorem periodic_prefixes (h : Good w) (hw : 0 < w.length) : Prefixes (periodic w) := by
  refine ⟨h.periodic_good,periodic_length hw,fun m n hmn => ?_⟩
  unfold periodic
  conv_lhs =>
    rw [List.take_take,min_eq_left hmn,← Nat.add_sub_of_le (show m+1 ≤ n+1 by omega),copies_add]
  rw [List.take_append_of_le_length (by rw [copies_length]; exact Nat.le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_right _ hw))]

theorem periodic_occurs (hm : M ∈ w) (j : ℕ) :
    ∃ k ≥ j, periodic w (k+1) = periodic w k ++ [M] := by
  obtain ⟨s,t,hw⟩ := List.append_of_mem hm
  let k := j*w.length+s.length
  have hlen := List.length_pos_of_mem hm
  have hj := Nat.le_mul_of_pos_right j hlen
  have h1 : k+1 ≤ (j+1)*w.length := by
    dsimp [k]
    rw [Nat.succ_mul]
    have he : w.length = s.length+1+t.length := by rw [hw]; simp; omega
    omega
  refine ⟨k,by unfold k; omega,?_⟩
  rw [periodic_take (r := j+1) (by unfold k; omega) h1,
      periodic_take (r := j+1) (by unfold k; omega) (by omega),copies_succ]
  have hc : copies w j ++ w = (copies w j ++ s) ++ [M] ++ t := by
    conv_lhs => rhs; rw [hw]
    simp
  rw [hc, List.take_left' (by simp [copies_length,k,add_assoc] : (copies w j ++ s ++ [M]).length = k+1),
    List.append_assoc (copies w j ++ s),List.take_left' (by simp [copies_length,k] :
      (copies w j ++ s).length = k)]

variable {W : ℕ → List ℤ}

theorem Prefixes.witness (hw : Prefixes W) (hc : ∀ n, Capped M (W n)) (hM : 2 ≤ M)
    (hi : ∀ j, ∃ k ≥ j, W (k+1) = W k ++ [M]) (j : ℕ) :
    ∃ m ≥ j, ∃ l r : List ℤ, W m = l ++ M::r ∧ Good l ∧ Good r ∧
      8*((q l)^2+(q r)^2) ≤ 7*q (W m) ∧ 8*(q l+q r)^2 ≤ 13*q (W m) := by
  obtain ⟨k,hk,he⟩ := hi (j+M.toNat+2)
  have hq : M+1 < q (W k) := by
    have h := q_growth (hw.good k)
    rw [hw.length] at h
    omega
  let n := k+1+(q (W k)).toNat
  let t := (W n).drop (k+1)
  have ht : t.length = (q (W k)).toNat := by
    simp only [t,List.length_drop,hw.length,n]
    omega
  have ht' : Good t := fun _ ha => hw.good n _ (List.mem_of_mem_drop ha)
  have ct : Capped M t := fun _ ha => hc n _ (List.mem_of_mem_drop ha)
  have htq : q (W k) ≤ q t := by
    have h := q_growth ht'
    rw [ht] at h
    omega
  obtain ⟨i,h1,h2,h3,h4⟩ := balanced_prefix ht' ct hM hq htq
  let r := t.take i
  let m := k+1+i
  have hr : Good r := fun _ ha => ht' _ (List.mem_of_mem_take ha)
  have cr : Capped M r := fun _ ha => ct _ (List.mem_of_mem_take ha)
  have he' : W m = W k ++ M::r := by
    rw [← hw.take m n (by unfold m n; omega)]
    have hs : W n = W (k+1) ++ t := by
      rw [← hw.take (k+1) n (by unfold n;omega)]
      exact (List.take_append_drop _ _).symm
    rw [hs,List.take_append,List.take_of_length_le (by rw [hw.length]; unfold m; omega),
       hw.length, show m-(k+1)=i by unfold m;omega, he, List.append_assoc]
    rfl
  have hl : W k ≠ [] := by intro h; have := hw.length k; rw [h] at this; simp at this; omega
  have hr' : r ≠ [] := by
    intro h
    have hlen : r.length = i := by rw [show r = t.take i from rfl,List.length_take,min_eq_left h2]
    rw [h] at hlen
    simp at hlen
    omega
  refine ⟨m,by unfold m;omega,W k,r,he',hw.good _,hr,?_⟩
  rw [he']
  exact joined_bounds (hw.good _) hr (hc _) cr hM hl hr' h3 h4

end QMC.CF
