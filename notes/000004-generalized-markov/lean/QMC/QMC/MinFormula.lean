module

public import QMC.Pareto
public import QMC.QuasiUniform

@[expose] public section

/-! # Finite continuant formulas for both minima

Every split at one digit produces a nonzero dual vector. Every nonzero
dual vector has both norms at least those of a vector produced by a split.
No convention on the final digit is needed.
-/

namespace QMC.CF
open QMC.Geometry QMC.Analytic QMC.Covering Filter Topology

variable {w l r : List ℤ} {c M : ℤ}

theorem Good.left (h : Good (l ++ r)) : Good l :=
  fun _ ha => h _ (List.mem_append_left _ ha)

theorem Good.right (h : Good (l ++ r)) : Good r :=
  fun _ ha => h _ (List.mem_append_right _ ha)

theorem q_append_digit (l : List ℤ) (c : ℤ) :
    q (l ++ [c]) = p l.reverse + c * q l := by rw [(append_step ..).2.2.2,p_reverse]

private theorem at_split_basis (hw : Good (l ++ c::r)) :
    Basis (q (l ++ c::r)) (p (l ++ c::r))
      (eps l*q r,q l) (-(eps l)*p r,q (l ++ [c])) := by
  refine ⟨(joined_freq hw.left _ _).2,?_,?_⟩
  · cases r with
    | nil =>
      simp [p_nil,lattice]
    | cons d t =>
      have he : l ++ c::d::t = (l ++ [c]) ++ d::t := by simp
      rw [he] at hw ⊢
      have heps : -(eps l) = eps (l ++ [c]) := by simp [eps,pow_succ]
      rw [heps,(prepend ..).1]
      exact (joined_freq hw.left _ _).2
  · have he : Covering.det (eps l*q r,q l) (-(eps l)*p r,q (l ++ [c])) =
        eps l * q (l ++ c :: r) := by
      rw [q_append_digit,joined_q]
      simp only [Covering.det]
      ring
    rw [he,mul_pow,eps_sq,one_mul]

private theorem coordinate_gap {a b u v m n : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 ≤ v)
    (hp : 0 < |a*m+b*n|) (ht : |a*m+b*n| < b) : u ≤ |u*m-v*n| := by
  have hm : m ≠ 0 := by
    intro h
    subst m
    rw [mul_zero,zero_add,abs_mul,abs_of_pos hb] at hp ht
    have hn : n ≠ 0 := by intro h'; simp [h'] at hp
    nlinarith [Int.one_le_abs hn]
  have hl := (abs_lt.mp ht).1
  have hr := (abs_lt.mp ht).2
  rcases lt_or_gt_of_ne hm with h | h
  · have hn : 0 ≤ n := by
      by_contra! hn
      nlinarith [show n ≤ -1 by omega]
    have hm' : m ≤ -1 := by omega
    exact le_trans (by nlinarith : u ≤ -(u*m-v*n)) (neg_le_abs _)
  · have hn : n ≤ 0 := by
      by_contra! hn
      nlinarith [show 1 ≤ n by omega]
    have hm' : 1 ≤ m := by omega
    exact le_trans (by nlinarith : u ≤ u*m-v*n) (le_abs_self _)

theorem split_gap (hw : Good (l ++ c::r)) {z : Point}
    (hz : freq (q (l ++ c::r)) (p (l ++ c::r)) z)
    (hy : 0 < |z.2|) (hy' : |z.2| < q (l ++ [c])) : q r ≤ |z.1| := by
  obtain ⟨m,n,hx,he⟩ := (at_split_basis hw).coordinates (q_pos hw) (z := z) hz.2
  have hlc : Good (l ++ [c]) := hw.left.append
    ((show Good [] by simp [Good]).cons (hw.right c List.mem_cons_self))
  have hx' : z.1 = eps l*(q r*m-p r*n) := by
    rw [hx]
    dsimp
    ring
  change z.2 = q l*m+q (l++[c])*n at he
  rw [he] at hy hy'
  rw [hx',abs_mul,eps_abs,one_mul]
  exact coordinate_gap (q_pos hw.left) (q_pos hlc) (q_pos hw.right.tail)
    (bounds hw.right.tail).1 hy hy'

private theorem denominator_crossing (l r : List ℤ) (y : ℤ)
    (hl : q l ≤ y) (hr : y < q (l ++ r)) :
    ∃ a b : List ℤ, ∃ d : ℤ, l ++ r = a ++ d::b ∧ q a ≤ y ∧ y < q (a ++ [d]) := by
  induction r generalizing l with
  | nil => simp at hr; omega
  | cons c r ih =>
    by_cases h : y < q (l ++ [c])
    · exact ⟨l,r,c,rfl,hl,h⟩
    · simpa using ih (l ++ [c]) (le_of_not_gt h) (by simpa)

private theorem first_split (hw : Good w) (hn : 1 < q w) :
    ∃ l r : List ℤ, ∃ c : ℤ, w = l ++ c::r ∧ q l + q r ≤ q w := by
  cases w with
  | nil => simp at hn
  | cons c r =>
    refine ⟨[],r,c,rfl,?_⟩
    rw [q_nil,(prepend ..).2]
    have h := mul_le_mul_of_nonneg_right (hw c List.mem_cons_self) (q_pos hw.tail).le
    cases r with
    | nil => simp [(prepend ..).2] at hn ⊢; omega
    | cons d t =>
      have hp : 0 < p (d::t) := by rw [(prepend ..).1]; exact q_pos hw.tail.tail
      omega

private theorem dominate (hw : Good w) (hn : 1 < q w) {z : Point}
    (hz : freq (q w) (p w) z) :
    ∃ l r : List ℤ, ∃ c : ℤ, w = l ++ c::r ∧
      q l+q r ≤ |z.1|+|z.2| ∧ q l^2+q r^2 ≤ z.1^2+z.2^2 := by
  by_cases hy : 0 < |z.2| ∧ |z.2| < q w
  · obtain ⟨l,r,c,he,h1,h2⟩ := denominator_crossing [] w |z.2|
      (by rw [q_nil];omega) (by simpa using hy.2)
    rw [List.nil_append] at he
    subst w
    have h3 := split_gap hw hz hy.1 h2
    refine ⟨l,r,c,rfl,by omega,?_⟩
    have hl := pow_le_pow_left₀ (q_pos hw.left).le h1 2
    have hr := pow_le_pow_left₀ (q_pos hw.right.tail).le h3 2
    nlinarith [sq_abs z.1,sq_abs z.2]
  · have h : q w ≤ |z.1| ∨ q w ≤ |z.2| := by
      by_cases he : z.2 = 0
      · have hx := hz.1.resolve_right (by simp [he])
        have hd : q w ∣ z.1 := by simpa [he] using hz.2
        exact .inl (Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hd))
      · exact .inr (le_of_not_gt fun h => hy ⟨abs_pos.mpr he,h⟩)
    obtain ⟨l,r,c,he,hf⟩ := first_split hw hn
    subst w
    have hq := q_pos hw.left
    have hr := q_pos hw.right.tail
    refine ⟨l,r,c,rfl,by have := abs_nonneg z.1; have := abs_nonneg z.2; omega,?_⟩
    have hxy : q (l++c::r)^2 ≤ z.1^2+z.2^2 := by
      rcases h with hx | hy <;> nlinarith [sq_abs z.1,sq_abs z.2,sq_nonneg z.1,sq_nonneg z.2]
    nlinarith

theorem minima (hw : Good w) (hn : 1 < q w) :
    IsLeast {L : ℤ | ∃ l r : List ℤ, ∃ c : ℤ, w = l ++ c::r ∧ L = q l+q r}
      (M1 (q w).toNat (p w).toNat : ℤ) ∧
    IsLeast {R : ℤ | ∃ l r : List ℤ, ∃ c : ℤ, w = l ++ c::r ∧ R = q l^2+q r^2}
      (R2 (q w).toNat (p w).toNat : ℤ) := by
  obtain ⟨⟨z,hz,hz'⟩,hl⟩ := shortest_M1 (q w).toNat (p w).toNat
  obtain ⟨⟨t,ht,ht'⟩,hr⟩ := shortest_R2 (q w).toNat (p w).toNat
  rw [Int.toNat_of_nonneg (q_pos hw).le,Int.toNat_of_nonneg (bounds hw).1] at hz ht hl hr
  have hs (l r : List ℤ) (c : ℤ) (he : w = l ++ c::r) :
      (M1 (q w).toNat (p w).toNat:ℤ) ≤ q l+q r ∧
      (R2 (q w).toNat (p w).toNat:ℤ) ≤ q l^2+q r^2 := by
    subst w
    have hf := joined_freq hw.left r c
    have h1 := Int.ofNat_le.mpr (hl _ hf)
    have h2 := Int.ofNat_le.mpr (hr _ hf)
    simp only [len,Nat.cast_add,Int.natCast_natAbs,abs_mul,eps_abs,one_mul,
      abs_of_pos (q_pos hw.left),abs_of_pos (q_pos hw.right.tail)] at h1
    simp [normSq,sq_abs,mul_pow,eps_sq] at h2
    constructor <;> linarith
  constructor
  · obtain ⟨l,r,c,he,h,_⟩ := dominate hw hn hz
    refine ⟨⟨l,r,c,he,le_antisymm (hs l r c he).1 ?_⟩,?_⟩
    · rw [← hz',len,Nat.cast_add,Int.natCast_natAbs,Int.natCast_natAbs]
      exact h
    · rintro _ ⟨a,b,d,h',rfl⟩
      exact (hs a b d h').1
  · obtain ⟨l,r,c,he,_,h⟩ := dominate hw hn ht
    refine ⟨⟨l,r,c,he,le_antisymm (hs l r c he).2 ?_⟩,?_⟩
    · rw [← ht']
      simpa [normSq,sq_abs] using h
    · rintro _ ⟨a,b,d,h',rfl⟩
      exact (hs a b d h').2

theorem metallic_min (ha : 1 ≤ c) {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {L : ℤ | ∃ i : ℕ, i < m ∧ L = Metallic.Q c i + Metallic.Q c (m-i-1)}
      (M1 (Metallic.Q c m).toNat (Metallic.P c m).toNat : ℤ) := by
  let w := List.replicate m c
  have hw : Good w := by intro d hd; rw [(List.mem_replicate.mp hd).2]; exact ha
  have hp : p w = Metallic.P c m := (Metallic.repeated_digit c m).1
  have hq : q w = Metallic.Q c m := (Metallic.repeated_digit c m).2
  have hn : 1 < q w := by rw [hq]; have := Metallic.Q_growth ha m; omega
  obtain ⟨⟨l,r,d,he,hl⟩,h⟩ := (minima hw hn).1
  rw [← hp,← hq]
  constructor
  · have hlen : m = l.length+1+r.length := by
      have := congrArg List.length he
      simp [w] at this
      omega
    have h1 : l = List.replicate l.length c := by
      apply List.eq_replicate_of_mem
      intro b hb
      have hb' : b ∈ w := by rw [he]; exact List.mem_append_left _ hb
      exact (List.mem_replicate.mp hb').2
    have h2 : r = List.replicate (m-l.length-1) c := by
      refine List.eq_replicate_iff.mpr ⟨by omega,fun b hb => ?_⟩
      have hb' : b ∈ w := by
        rw [he]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
      exact (List.mem_replicate.mp hb').2
    refine ⟨l.length,by omega,?_⟩
    rw [hl,← (Metallic.repeated_digit c l.length).2,← (Metallic.repeated_digit c (m-l.length-1)).2,
      ← h1,← h2]
  · rintro _ ⟨i,hi,rfl⟩
    apply h
    refine ⟨List.replicate i c,List.replicate (m-i-1) c,c,?_,?_⟩
    · unfold w
      rw [← List.replicate_succ, ← List.replicate_add,show i+(m-i-1+1)=m by omega]
    · rw [(Metallic.repeated_digit ..).2,(Metallic.repeated_digit ..).2]

private theorem split_upper (hw : Good (l++c::r)) (hc : Capped M (l++c::r)) :
    q (l++c::r) ≤ (M+2)*q l*q r := by
  have h1 := (bounds hw.left.reverse).2.1
  rw [q_reverse] at h1
  have h2 := (bounds hw.right.tail).2.1
  have h3 := hc c (List.mem_append_right _ List.mem_cons_self)
  rw [joined_q]
  linarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg (q_pos hw.left).le
    (q_pos hw.right.tail).le),mul_le_mul_of_nonneg_right h1 (q_pos hw.right.tail).le,
    mul_le_mul_of_nonneg_left h2 (q_pos hw.left).le]

theorem bounded_minima (hw : Good w) (hc : Capped M w) (hn : 1 < q w) :
    4*q w ≤ (M+2)*(M1 (q w).toNat (p w).toNat:ℤ)^2 ∧
    2*q w ≤ (M+2)*(R2 (q w).toNat (p w).toNat:ℤ) := by
  constructor
  · obtain ⟨l,r,d,he,h⟩ := (minima hw hn).1.1
    subst w
    have hm := hc d (List.mem_append_right _ List.mem_cons_self)
    have hd := hw.right d List.mem_cons_self
    rw [h]
    linarith only [split_upper hw hc, mul_nonneg (by omega : 0 ≤ M+2) (sq_nonneg (q l-q r))]
  · obtain ⟨l,r,d,he,h⟩ := (minima hw hn).2.1
    subst w
    have hm := hc d (List.mem_append_right _ List.mem_cons_self)
    have hd := hw.right d List.mem_cons_self
    rw [h]
    linarith only [split_upper hw hc, mul_nonneg (by omega : 0 ≤ M+2) (sq_nonneg (q l-q r))]

theorem normalized_lower (hw : Good w) (hc : Capped M w) (hn : 1 < q w) (hM : 1 ≤ M) :
    2 / √((M:ℝ)+2) ≤ normalized (q w).toNat (p w).toNat := by
  have hq : 0 < (q w:ℝ) := by exact_mod_cast q_pos hw
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have h' : 4*(q w:ℝ) ≤ ((M:ℝ)+2)*(M1 (q w).toNat (p w).toNat:ℝ)^2 := by
    exact_mod_cast (bounded_minima hw hc hn).1
  rw [normalized,← Int.cast_natCast (R := ℝ) (q w).toNat,
    Int.toNat_of_nonneg (q_pos hw).le,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hq.le, Real.sq_sqrt (by positivity)]
  linarith

theorem Prefixes.kappa_lower {W : ℕ → List ℤ} (h : Prefixes W)
    (hc : ∀ m, Capped M (W m)) (hM : 1 ≤ M) : 2 / √((M:ℝ)+2) ≤ kappa W := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun m => normalized (q (W m)).toNat (p (W m)).toNat) :=
    ⟨2, eventually_map.mpr (Eventually.of_forall fun m =>
      (normalized_bound (by have := q_pos (h.good m);omega) _).2)⟩
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hn := q_growth (h.good m)
  rw [h.length] at hn
  exact normalized_lower (h.good m) (hc m) (by omega) hM

theorem Prefixes.rate_lower_bound {W : ℕ → List ℤ} (h : Prefixes W)
    (hc : ∀ m, Capped M (W m)) (hM : 1 ≤ M) {ω : ℝ} (hp : 0 < ω) (ho : ω < 1) :
    1 / √((M:ℝ)+2) ≤ rateLower W ω := by
  rw [h.rate_kappa hp ho]
  have := h.kappa_lower hc hM
  simp only [div_eq_mul_inv] at *
  linarith

/-- A bound valid also for noncanonical words ending in 1. -/
theorem word_mesh (hw : Good w) (hc : Capped M w) (hn : 1 < q w) :
    mesh (q w).toNat (p w).toNat ≤ √(1+(((M:ℝ)+2)/2)^2) := by
  let N := (q w).toNat
  let g := (p w).toNat
  have hN : 0 < N := by unfold N; omega
  have hr : 0 < (R2 N g:ℝ) := by
    obtain ⟨u,v,hb,ht⟩ := exists_reduced (by exact_mod_cast hN : (0:ℤ)<N) g
    exact_mod_cast (hb.minimum hN ht).symm ▸ hb.positive (by exact_mod_cast hN)
  have h : (N:ℝ)/R2 N g ≤ ((M:ℝ)+2)/2 := by
    rw [div_le_div_iff₀ hr (by norm_num),mul_comm,← Int.cast_natCast (R := ℝ) N,
      show (N:ℤ) = q w from Int.toNat_of_nonneg (q_pos hw).le]
    exact_mod_cast (bounded_minima hw hc hn).2
  exact Real.le_sqrt_of_sq_le ((mesh_upper hN g).trans
    (add_le_add_right (pow_le_pow_left₀ (by positivity) h 2) _))

theorem sep_bound (hw : Good w) (hc : Capped M w) (hn : 1 < q w) (hM : 1 ≤ M) :
    1 / √(2*((M:ℝ)+2)) ≤ sep w := by
  have hq : 0 < (q w:ℝ) := by exact_mod_cast q_pos hw
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hr : 2*(q w:ℝ) ≤ ((M:ℝ)+2)*(R2 (q w).toNat (p w).toNat:ℝ) := by
    exact_mod_cast (bounded_minima hw hc hn).2
  rw [sep,q2,← Int.cast_natCast (R:=ℝ) (q w).toNat,Int.toNat_of_nonneg (q_pos hw).le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Real.sq_sqrt hq.le]
  field_simp
  linarith

theorem Prefixes.sep_lower_bound {W : ℕ → List ℤ} (h : Prefixes W)
    (hc : ∀ m, Capped M (W m)) (hM : 1 ≤ M) :
    1 / √(2*((M:ℝ)+2)) ≤ sepLower W := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun m => sep (W m)) := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall fun m => ?_)⟩
    have hn : 0 < (q (W m)).toNat := by have := q_pos (h.good m); omega
    have hu := (normalized_bound hn (p (W m)).toNat).2
    have hl := (band hn (p (W m)).toNat).1
    unfold normalized at hu
    unfold sep
    rw [← Int.cast_natCast (R:=ℝ) (q (W m)).toNat,Int.toNat_of_nonneg (q_pos (h.good m)).le]
      at hu hl
    linarith
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hn := q_growth (h.good m)
  rw [h.length] at hn
  exact sep_bound (h.good m) (hc m) (by omega) hM

end QMC.CF
