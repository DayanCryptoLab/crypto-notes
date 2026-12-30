module

public import QMC.Quadrature
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-! Continuous signed block weights. A continuous difference of two ramps
partitions the vertical scales and avoids boundary exceptions for limiting
ratios of adjacent continuants. -/

noncomputable section

namespace QMC.Window
open QMC.Periodic Finset

def ramp (y : ℝ) := min 1 (max 0 (2*|y|-1))

theorem ramp_bounds (y : ℝ) : 0 ≤ ramp y ∧ ramp y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem ramp_zero {y : ℝ} (hy : |y| ≤ 1/2) : ramp y = 0 := by
  unfold ramp
  rw [max_eq_left (by linarith), min_eq_right (by norm_num)]

theorem ramp_one {y : ℝ} (hy : 1 ≤ |y|) : ramp y = 1 := by
  unfold ramp
  exact min_eq_left ((show 1 ≤ 2*|y|-1 by linarith).trans (le_max_right _ _))

theorem ramp_cont : Continuous ramp := by unfold ramp; fun_prop

theorem interval {y B : ℝ} (hb : 1 ≤ B) (h : ramp y - ramp (y/B) ≠ 0) :
    1/2 < |y| ∧ |y| < B := by
  have hp : 0 < B := by linarith
  have he : |y/B| = |y|/B := by rw [abs_div,abs_of_pos hp]
  constructor
  · by_contra! hy
    have ht : |y/B| ≤ 1/2 := by rw [he,div_le_iff₀ hp]; linarith
    exact h (by rw [ramp_zero hy,ramp_zero ht,sub_self])
  · by_contra! hy
    have ht : 1 ≤ |y/B| := by rw [he, le_div_iff₀ hp]; simpa
    exact h (by rw [ramp_one (hb.trans hy),ramp_one ht,sub_self])

def tile (s c B D : ℝ) (r t : ℤ) : ℝ :=
  let X := (r:ℝ)*B - t
  let Y := (r:ℝ)*D + t
  (ramp Y - ramp (Y/(c+D))) * ((B+D) / (max 1 |X| * max (1/2) |Y|)) ^ s

/-- The arguments after the digit are the backward and forward tails. -/
def observable (s : ℝ) (c : ℤ) (D T : ℝ) : ℝ :=
  ∑' r : ℤ, ∑' t : ℤ, tile s c (c+T) D r t

variable {s : ℝ} {c r t : ℤ} {D T : ℝ}

theorem tile_cont (hs : 1 < s) (hc : 1 ≤ c) (r t : ℤ) :
    ContinuousOn (fun p : ℝ × ℝ => tile s c (c+p.2) p.1 r t)
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  let S := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  let X := fun p : ℝ × ℝ => (r:ℝ)*(c+p.2)-t
  let Y := fun p : ℝ × ℝ => (r:ℝ)*p.1+t
  have hy : ContinuousOn Y S := by unfold Y; fun_prop
  have hz : ContinuousOn (fun p : ℝ × ℝ => (c:ℝ)+p.1) S := by fun_prop
  have hn : ∀ p ∈ S, (c:ℝ)+p.1 ≠ 0 := by
    intro p hp
    linarith [show 0 ≤ p.1 from hp.1.1]
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (c:ℝ)+p.2+p.1) S := by fun_prop
  have h2 : ContinuousOn (fun p => max 1 |X p| * max (1/2) |Y p|) S := by
    unfold X Y
    fun_prop
  have h3 : ∀ p ∈ S, max 1 |X p| * max (1/2) |Y p| ≠ 0 := fun _ _ => by positivity
  exact ((ramp_cont.comp_continuousOn hy).sub
      (ramp_cont.comp_continuousOn (hy.div₀ hz hn))).mul
    ((h1.div₀ h2 h3).rpow_const (p:=s) (fun _ _ => Or.inr (by linarith)))

theorem tile_range (hc : 1 ≤ c) (hd : D ∈ Set.Icc (0:ℝ) 1)
    (h : tile s c (c+T) D r t ≠ 0) : |(r:ℝ)*D+t| < c+1 := by
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hn : ramp (r*D+t) - ramp ((r*D+t)/(c+D)) ≠ 0 := by
    intro he
    apply h
    simp only [tile,he,zero_mul]
  exact (interval (by linarith [hd.1] : (1:ℝ) ≤ c+D) hn).2.trans_le
    (by linarith [hd.2])

theorem tile_bound (hs : 1 < s) (hc : 1 ≤ c) (hd : D ∈ Set.Icc (0:ℝ) 1)
    (ht : T ∈ Set.Icc (0:ℝ) 1) (r t : ℤ) :
    |tile s c (c+T) D r t| ≤ (4*((c:ℝ)+2))^s * weight s r := by
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hd' := hd.1
  have ht' := ht.1
  have hp : 0 < (c:ℝ)+T+D := by linarith
  by_cases h : tile s c (c+T) D r t = 0
  · rw [h,abs_zero]; unfold weight; positivity
  let X := (r:ℝ)*(c+T)-t
  let Y := (r:ℝ)*D+t
  have hy : |Y| < c+D := by
    refine (interval (by linarith : (1:ℝ) ≤ c+D) ?_).2
    intro he
    apply h
    change (ramp Y - ramp (Y/(c+D))) * _ = 0
    rw [he,zero_mul]
  have hr : |(r:ℝ)| ≤ |X| + 1 := by
    have ha := abs_add_le X Y
    rw [show X+Y = (r:ℝ)*(c+T+D) by unfold X Y; ring, abs_mul,abs_of_pos hp] at ha
    apply le_of_mul_le_mul_right _ hp
    nlinarith [abs_nonneg X]
  have hh : ((max 1 r.natAbs : ℕ):ℝ) ≤ 4*(max 1 |X| * max (1/2) |Y|) := by
    rw [Nat.cast_max, Nat.cast_one, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have h1 := le_max_left (1:ℝ) |X|
    have h2 := le_max_right (1:ℝ) |X|
    have h3 := le_max_left (1/2:ℝ) |Y|
    apply max_le <;> nlinarith
  have hw : |ramp Y - ramp (Y/(c+D))| ≤ 1 := by
    have h1 := ramp_bounds Y
    have h2 := ramp_bounds (Y/(c+D))
    rw [abs_le]
    constructor <;> linarith
  have he : (c+T+D) / (max 1 |X| * max (1/2) |Y|) ≤
      4*((c:ℝ)+2) / ((max 1 r.natAbs : ℕ):ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (c+T+D) * (4*(max 1 |X| * max (1/2) |Y|)) :=
        mul_le_mul_of_nonneg_left hh hp.le
      _ = 4*(c+T+D)*(max 1 |X| * max (1/2) |Y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [ht.2,hd.2]) (by positivity)
  rw [weight, mul_one_div, ← Real.div_rpow (by positivity) (by positivity)]
  change |(ramp Y - ramp (Y/(c+D))) *
    ((c+T+D)/(max 1 |X| * max (1/2) |Y|))^s| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((c+T+D)/(max 1 |X| * max (1/2) |Y|))^s)]
  exact (mul_le_of_le_one_left (by positivity) hw).trans
    (Real.rpow_le_rpow (by positivity) he (by linarith))


theorem broad_support (hc : 1 ≤ c) (hd : D ∈ Set.Icc (0:ℝ) 1)
    (h : tile s c (c+T) D r t ≠ 0) :
    t ∈ Icc (-(c+1+|r|)) (c+1+|r|) := by
  have h1 := tile_range hc hd h
  have h2 := mul_le_mul_of_nonneg_left hd.2 (abs_nonneg (r:ℝ))
  have h3 := abs_add_le ((r:ℝ)*D+t) (-(r*D))
  rw [abs_neg,abs_mul,abs_of_nonneg hd.1,show (r:ℝ)*D+t+ -(r*D) = t by ring] at h3
  rw [mem_Icc,← abs_le]
  exact_mod_cast (show |(t:ℝ)| ≤ c+1+|(r:ℝ)| by linarith)

theorem narrow_support (hc : 1 ≤ c) (hd : D ∈ Set.Icc (0:ℝ) 1)
    (h : tile s c (c+T) D r t ≠ 0) :
    t ∈ Icc (-c-2-⌊(r:ℝ)*D⌋) (c+2-⌊(r:ℝ)*D⌋) := by
  have h1 := abs_lt.mp (tile_range hc hd h)
  have h2 := Int.floor_le ((r:ℝ)*D)
  have h3 := Int.lt_floor_add_one ((r:ℝ)*D)
  rw [mem_Icc]
  constructor
  · exact_mod_cast (show -(c:ℝ)-2-⌊(r:ℝ)*D⌋ ≤ t by linarith)
  · exact_mod_cast (show (t:ℝ) ≤ c+2-⌊(r:ℝ)*D⌋ by linarith)

theorem row_bound (hs : 1 < s) (hc : 1 ≤ c) (hd : D ∈ Set.Icc (0:ℝ) 1)
    (ht : T ∈ Set.Icc (0:ℝ) 1) (r : ℤ) :
    ‖∑' t : ℤ, tile s c (c+T) D r t‖ ≤
      (((2*c+5:ℤ).toNat:ℝ)*(4*((c:ℝ)+2))^s) * weight s r := by
  let I := Icc (-c-2-⌊(r:ℝ)*D⌋) (c+2-⌊(r:ℝ)*D⌋)
  have hI : I.card = (2*c+5).toNat := by unfold I; rw [Int.card_Icc]; congr 1; ring
  rw [Real.norm_eq_abs,tsum_eq_sum (s:=I)
    (fun t ht' => by by_contra h; exact ht' (narrow_support hc hd h))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul I (fun t => |tile s c (c+T) D r t|) _
    (fun t _ => tile_bound hs hc hd ht r t)
  rwa [nsmul_eq_mul,hI,← mul_assoc] at h

theorem observable_continuous (hs : 1 < s) (c : ℤ) (hc : 1 ≤ c) :
    ContinuousOn (fun p : ℝ × ℝ => observable s c p.1 p.2)
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  unfold observable
  apply continuousOn_tsum (s:=Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
    (f:=fun r (p : ℝ × ℝ) => ∑' t : ℤ, tile s c (c+p.2) p.1 r t) _
    ((QMC.Quadrature.weight_summable hs).mul_left
       (((2*c+5:ℤ).toNat:ℝ)*(4*((c:ℝ)+2))^s))
    (fun r _ hp => row_bound hs hc hp.1 hp.2 r)
  intro r
  let I := Icc (-(c+1+|r|)) (c+1+|r|)
  apply (continuousOn_finsetSum (f:=fun t (p : ℝ × ℝ) =>
    tile s c (c+p.2) p.1 r t) I (fun t _ => tile_cont hs hc r t)).congr
  intro p hp
  exact tsum_eq_sum (s:=I)
    (fun t ht => by by_contra h; exact ht (broad_support hc hp.1 h))

end QMC.Window
