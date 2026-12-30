module

public import QMC.Centers
public import QMC.MetalGeo
public import QMC.Exponent
public import QMC.UniversalRate

@[expose] public section

/-! # Joint optimization of two lower limits over all pure periods

We maximize the lower limits of the normalized separation and normalized
negative log error. The all-ones expansion strictly dominates every other
purely periodic digit sequence, with no restriction on the period length.
-/

noncomputable section
namespace QMC.CF
open QMC.Geometry QMC.Analytic Filter Topology

def sep (w : List ℤ) := q2 (q w).toNat (p w).toNat * √(q w:ℝ)
def rateAt (ω : ℝ) (w : List ℤ) := rate (q w) (p w) ω

def sepLower (W : ℕ → List ℤ) := liminf (fun m => sep (W m)) atTop
def rateLower (W : ℕ → List ℤ) (ω : ℝ) := liminf (fun m => rateAt ω (W m)) atTop
def kappa (W : ℕ → List ℤ) :=
  liminf (fun m => normalized (q (W m)).toNat (p (W m)).toNat) atTop

variable {w l r : List ℤ} {M : ℤ} {ω : ℝ} {W : ℕ → List ℤ}

theorem Prefixes.denominator_growth (h : Prefixes W) :
    Tendsto (fun m => (q (W m)).toNat) atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun m => ?_) tendsto_id
  have hq := q_growth (h.good m)
  rw [h.length] at hq
  change m ≤ _
  omega

theorem Prefixes.rate_kappa (h : Prefixes W) (hp : 0 < ω) (ho : ω < 1) :
    rateLower W ω = kappa W / 2 := by
  have hr := (universal_rate (fun m => (p (W m)).toNat) h.denominator_growth hp ho).1
  unfold rateLower rateAt
  rw [← show liminf (fun m => rate (q (W m)).toNat (p (W m)).toNat ω) atTop =
      liminf (fun m => rate (q (W m)) (p (W m)) ω) atTop from by
        apply liminf_congr
        exact Eventually.of_forall fun m => by
          rw [Int.toNat_of_nonneg (q_pos (h.good m)).le,Int.toNat_of_nonneg (bounds (h.good m)).1]]
  exact hr

private theorem sep_sq (h : Good w) :
    sep w ^2 = (R2 (q w).toNat (p w).toNat:ℝ) / (4 * (q w:ℝ)) := by
  have hq : 0 < (q w:ℝ) := by exact_mod_cast q_pos h
  rw [sep,q2,mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hq.le,
      ← Int.cast_natCast (R := ℝ) (q w).toNat,Int.toNat_of_nonneg (q_pos h).le]
  field_simp
  ring

theorem bounds_at_center (hw : Good w) (hl : Good l) (hr : Good r)
    (he : w = l ++ M::r)
    (h1 : 8*((q l)^2+(q r)^2) ≤ 7*q w)
    (h2 : 8*(q l+q r)^2 ≤ 13*q w)
    (hp : 0 < ω) (ho : ω < 1) :
    sep w ≤ √(7/32) ∧ rateAt ω w ≤ √(13/32) := by
  let z := (eps l*q r,q l)
  have hz : freq (q w) (p w) z := by rw [he]; exact joined_freq hl r M
  have hf : freq (q w).toNat (p w).toNat z := by
    rw [Int.toNat_of_nonneg (q_pos hw).le, Int.toNat_of_nonneg (bounds hw).1]
    exact hz
  have hq : 0 < (q w:ℝ) := by exact_mod_cast q_pos hw
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sep_sq hw]
    have hs := Int.ofNat_le.mpr ((shortest_R2 _ _).2 z hf)
    have hn : (normSq z:ℤ) = (q l)^2+(q r)^2 := by
      simp [normSq,z,sq_abs,mul_pow,eps_sq,add_comm]
    rw [hn] at hs
    have h : 8 * (R2 (q w).toNat (p w).toNat:ℤ) ≤ 7*q w := by omega
    have h' : 8 * (R2 (q w).toNat (p w).toNat:ℝ) ≤ 7*(q w:ℝ) := by exact_mod_cast h
    field_simp
    linarith
  · obtain ⟨m,hm⟩ := exists_shortest (g := p w) (q_pos hw)
    have hlen : (len z:ℤ) = q l+q r := by
      simp only [z,len,Nat.cast_add,Int.natCast_natAbs,abs_mul,eps_abs,one_mul,
        abs_of_pos (q_pos hl),abs_of_pos (q_pos hr),add_comm]
    have hm' := Int.ofNat_le.mpr (hm.2 z hz)
    rw [hlen] at hm'
    have hh : 8*(m:ℤ)^2 ≤ 13*q w :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' 2) (by norm_num)).trans h2
    have hh' : 8*(m:ℝ)^2 ≤ 13*(q w:ℝ) := by exact_mod_cast hh
    refine (rate_bound (q_pos hw) hp ho hm).2.trans (Real.le_sqrt_of_sq_le ?_)
    rw [div_pow,div_pow,Real.sq_sqrt hq.le]
    field_simp
    linarith

theorem Prefixes.frequent_bounds (h : Prefixes W) (hc : ∀ n, Capped M (W n))
    (hM : 2 ≤ M) (hi : ∀ j, ∃ k ≥ j, W (k+1) = W k ++ [M]) (hp : 0 < ω) (ho : ω < 1) :
    ∃ᶠ m in atTop, sep (W m) ≤ √(7/32) ∧ rateAt ω (W m) ≤ √(13/32) := by
  apply frequently_atTop.mpr
  intro j
  obtain ⟨m,hm,l,r,he,hl,hr,h1,h2⟩ := h.witness hc hM hi j
  exact ⟨m,hm,bounds_at_center (h.good m) hl hr he h1 h2 hp ho⟩

theorem Prefixes.pair_bound (h : Prefixes W) (hc : ∀ n, Capped M (W n))
    (hM : 2 ≤ M) (hi : ∀ j, ∃ k ≥ j, W (k+1) = W k ++ [M]) (hp : 0 < ω) (ho : ω < 1) :
    sepLower W ≤ √(7/32) ∧ rateLower W ω ≤ √(13/32) := by
  have hf := h.frequent_bounds hc hM hi hp ho
  constructor
  · refine liminf_le_of_frequently_le (hf.mono fun m hm => hm.1)
      ⟨0,eventually_map.mpr (Eventually.of_forall fun m => ?_)⟩
    unfold sep q2
    positivity
  · exact liminf_le_of_frequently_le (hf.mono fun m hm => hm.2)
      ⟨-((|Real.log (factor ω)| + 2) / (-Real.log ω)), eventually_map.mpr
        (Eventually.of_forall fun m => rate_lower (q_pos (h.good m)) hp ho)⟩

theorem periodic_pair_bound (hw : Good w) (hne : ∃ c ∈ w, 2 ≤ c)
    (hp : 0 < ω) (ho : ω < 1) :
    sepLower (periodic w) ≤ √(7/32) ∧ rateLower (periodic w) ω ≤ √(13/32) := by
  obtain ⟨c,hc,hc'⟩ := hne
  have hw' := List.length_pos_of_mem hc
  have h0 : w ≠ [] := by intro h; simp [h] at hc
  have hcap : Capped (w.max h0) w := fun _ h => List.le_max_of_mem h
  exact (periodic_prefixes hw hw').pair_bound hcap.periodic (hc'.trans (hcap c hc))
    (periodic_occurs (List.max_mem h0)) hp ho

theorem ones_pair (hw : 0 < w.length) (h1 : ∀ c ∈ w, c = 1)
    (hp : 0 < ω) (ho : ω < 1) :
    sepLower (periodic w) = √2 / (2*√(√5)) ∧ rateLower (periodic w) ω = 1 / √(√5) := by
  have h (m : ℕ) : periodic w m = List.replicate m 1 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨periodic_length hw _,fun c hc => ?_⟩
    obtain ⟨u,hu,hcu⟩ := List.mem_flatten.mp (List.mem_of_mem_take hc)
    rw [(List.mem_replicate.mp hu).2] at hcu
    exact h1 c hcu
  have hs : (fun m => sep (periodic w m)) = Metallic.sep 1 := by
    funext m
    rw [h,sep,(Metallic.repeated_digit ..).1,(Metallic.repeated_digit ..).2]
    rfl
  have hr : (fun m => rateAt ω (periodic w m)) = Metallic.exponent 1 ω := by
    funext m
    rw [h,rateAt,(Metallic.repeated_digit ..).1,(Metallic.repeated_digit ..).2]
    rfl
  rw [sepLower,rateLower,hs,hr,(Metallic.sep_limits (a:=1) (by decide)).1,
    (Metallic.exponent_limits (a:=1) (by decide) hp ho).1,Metallic.oddRate]
  norm_num

theorem strict_gaps :
    √(7/32) < √2 / (2*√(√5)) ∧ √(13/32) < 1 / √(√5) := by
  have h5 : √5 < 9/4 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [Real.sqrt_lt (by norm_num) (by positivity),div_pow,mul_pow,
        Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  · rw [Real.sqrt_lt (by norm_num) (by positivity),div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    linarith

/-- Every pure period containing a digit other than 1 is strictly dominated
in both lower limits, including when the period is not primitive. -/
theorem golden_dominates (hw : Good w) (hne : ∃ c ∈ w, c ≠ 1)
    (hp : 0 < ω) (ho : ω < 1) :
    sepLower (periodic w) < sepLower (periodic [1]) ∧
    rateLower (periodic w) ω < rateLower (periodic [1]) ω ∧
    kappa (periodic w) < kappa (periodic [1]) := by
  obtain ⟨c,hc,hc'⟩ := hne
  have h2 : 2 ≤ c := by have := hw c hc; omega
  have hb := periodic_pair_bound hw ⟨c,hc,h2⟩ hp ho
  have hg := ones_pair (w:=[1]) (by decide) (by simp) hp ho
  have hs := hb.1.trans_lt (strict_gaps.1.trans_eq hg.1.symm)
  have hr := hb.2.trans_lt (strict_gaps.2.trans_eq hg.2.symm)
  refine ⟨hs,hr,?_⟩
  rw [(periodic_prefixes hw (List.length_pos_of_mem hc)).rate_kappa hp ho,
      (periodic_prefixes (w:=[1]) (by simp [Good]) (by decide)).rate_kappa hp ho] at hr
  linarith

end QMC.CF
