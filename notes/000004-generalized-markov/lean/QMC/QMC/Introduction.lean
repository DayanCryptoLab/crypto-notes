module

public import QMC.Criterion
public import QMC.Anchored

@[expose] public section

/-! Pointwise estimates, first moments and normalized rates in the introduction. -/

noncomputable section
namespace QMC.Introduction
open Real QMC.Star QMC.Markov Finset
variable {k t x y n g : ℕ} {U W H : ℤ}

/-- The threshold log n >= 160 is unnecessary, even off the Markov tree. -/
theorem variance_lower (hg : 0 < g) (hgn : g < n) (hc : n.Coprime g) :
    log n / 1024 ≤ raw n g - (s g n + 3/4)^2 := by
  have h := Periodic.log_bound_lower hg hgn hc (by norm_num : (1:ℝ) < 2)
  rw [Real.rpow_two, Periodic.V_eq hg hgn hc] at h
  have hpi : 9 ≤ π^2 := by nlinarith [Real.pi_gt_three]
  have hc' : 0 ≤ π^2 * (π^2 - 9) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hpi)
  have hb : 2*log n ≤ 4*π^4*(Periodic.V n g - 5/54) := by linarith only [h,hc']
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hp : 0 ≤ Periodic.V n g - 5/54 :=
    nonneg_of_mul_nonneg_right (by linarith only [hl,hb] :
      0 ≤ 4*π^4*(Periodic.V n g - 5/54)) (by positivity)
  have h4 : π^4 ≤ 256 := by
    have h4' := pow_le_pow_left₀ pi_pos.le pi_lt_four.le 4
    norm_num at h4'
    exact h4'
  have hm := mul_le_mul_of_nonneg_right h4 hp
  rw [raw_eq (hg.trans hgn) hc, V_eq_periodic]
  linarith only [hl,hb,hm,
    show 0 ≤ 1/(72*(n:ℝ)^2) by positivity]

theorem all_raw_lower (hg : 0 < g) (hgn : g < n) (hc : n.Coprime g) :
    log n / 1024 ≤ raw n g :=
  (variance_lower hg hgn hc).trans (sub_le_self _ (sq_nonneg _))

/-- Explicit comparison at every nonroot vertex, with constants independent of the path. -/
theorem full_tree (p : Path k t x y n U W H) (hk : 3 ≤ k)
    (hg : 0 < g) (hgn : g < n) (h : y*g ≡ x [MOD n]) :
    let L := log n
    let T := L + ((k:ℝ)-3)^2 * (H:ℝ)^2
    let R := remainderConst k
    |raw n g - ((k:ℝ)-3)^2 * (H:ℝ)^2 / 36| ≤ 3*R*L ∧
    T ≤ (1060+110592*R)*raw n g ∧ raw n g ≤ (1+3*R)*T ∧
    L/1024 ≤ sym n g ∧ sym n g ≤ 3*(cap (100*k)+3)*L := by
  have hc := (p.generator_coprime h).symm
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hl : 1/2 ≤ log n := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2), log_le_log (by norm_num : (0:ℝ)<2) h₂]
  have hR := remainder_pos k
  have ha := p.star_estimate hk hg hgn h
  rw [amplitude, div_pow, mul_pow, show (6:ℝ)^2 = 36 by norm_num] at ha
  have he := ha.trans (show remainderConst k * (1+log n) ≤ 3*remainderConst k*log n by
    nlinarith only [mul_le_mul_of_nonneg_left hl hR.le,hR])
  have hb := all_raw_lower hg hgn hc
  have hsq := mul_nonneg (sq_nonneg ((k:ℝ)-3)) (sq_nonneg (H:ℝ))
  have hs := sym_order hg hgn hc (p.bounded_digits hk hgn h)
  dsimp only
  refine ⟨he,?_,?_,hs.1,?_⟩
  · linarith only [hb,(abs_le.mp he).1,mul_le_mul_of_nonneg_left hb hR.le]
  · linarith only [(abs_le.mp he).2,hl,hsq,mul_nonneg hR.le hsq]
  · have hd : 0 ≤ cap (100*k)+3 := by linarith [cap_pos (100*k)]
    linarith only [hs.2,mul_le_mul_of_nonneg_left hl hd]

/-- The averaging measure is Lebesgue measure on the unit square. -/
def delta (n g : ℕ) (u v : ℝ) :=
  ∑ i ∈ range n, (hit (point n 1 i) u * hit (point n g i) v - u*v)

theorem count_mean (hn : 0 < n) (hc : n.Coprime g) :
    Avg2 (delta n g) (s g n + 3/4) := by
  have h := Avg2.sum (range n)
    (fun i u v => hit (point n 1 i) u * hit (point n g i) v - u*v)
    (fun i => (1-point n 1 i)*(1-point n g i) - 1/2*(1/2))
    (fun i _ => (Avg2.tensor (avg_hit (point_mem hn 1 i))
      (avg_hit (point_mem hn g i))).sub (Avg2.tensor avg_id avg_id))
  refine h.congr (fun _ _ => rfl) ?_
  have he (i : ℕ) :
      (1-point n 1 i)*(1-point n g i) - 1/2*(1/2) =
      Star.t n 1 i * Star.t n g i + Star.t n 1 i / 2 + Star.t n g i / 2 := by
    unfold Star.t
    ring
  simp_rw [he, sum_add_distrib, ← sum_quot, sum_tt hn (Nat.coprime_one_right _) hc,
    sum_t hn (Nat.coprime_one_right _), sum_t hn hc]
  unfold s
  ring

theorem reflected_mean (hn : 0 < n) (hc : n.Coprime g) :
    Avg2 (fun u v => delta n g u v + delta n (opp n g) u v) (3/2) := by
  refine ((count_mean hn hc).add (count_mean hn (opp_coprime hn hc))).congr
    (fun _ _ => rfl) ?_
  unfold s
  rw [dedekind_neg hn (opp_add hn g) 1]
  ring

theorem example_k4 :
    3*4 ≡ 1 [MOD 11] ∧
    ((List.range 11).filter (fun i => decide (2*i<11 ∧ 2*(4*i%11)<11))) = [0,1,3,4] ∧
    spineA 4 2 = (1,3,11) ∧ spineB 4 2 = (3,11) ∧
    spineA 4 3 = (3,11,131) ∧ spineB 4 3 = (11,41) ∧
    (cycleA 3,cycleB 3,cycleC 3) = (1,-1,1) := by decide

open Filter

/-- The root mean square area error for a rule with m*N entries has the
two-sided optimal rate. Here m is 1 for the plain rule and 2 after reflection. -/
def areaRate (N : ℕ → ℕ) (f : ℕ → ℝ) (m : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in atTop,
    c * √(log (N i)) / N i ≤ √(f i) / (m * N i) ∧
    √(f i) / (m * N i) ≤ C * √(log (N i)) / N i

theorem areaRate_iff {N : ℕ → ℕ} {f : ℕ → ℝ} {m : ℝ}
    (hm : 0 < m) (hn : ∀ i, 0 < N i)
    (hb : ∀ i, log (N i) / 1024 ≤ f i) :
    areaRate N f m ↔ optimal N f := by
  have hl (i : ℕ) : 0 ≤ log (N i) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ N i from hn i))
  have hp (i : ℕ) : 0 < (N i : ℝ) := by exact_mod_cast hn i
  have hf (i : ℕ) : 0 ≤ f i := by linarith only [hl i,hb i]
  have factor (i : ℕ) : √(f i) / (m * N i) = √(f i) / m / N i := by
    simp only [div_eq_mul_inv, mul_inv, mul_assoc]
  constructor
  · rintro ⟨c,C,_,hC,h⟩
    refine ⟨Eventually.of_forall hb,(C*m)^2,by positivity,?_⟩
    filter_upwards [h] with i hi
    have hu := hi.2
    rw [factor i, div_le_div_iff_of_pos_right (hp i), div_le_iff₀ hm] at hu
    have hs := pow_le_pow_left₀ (sqrt_nonneg _) hu 2
    rw [sq_sqrt (hf i), mul_pow, mul_pow, sq_sqrt (hl i)] at hs
    linarith only [hs]
  · rintro ⟨_,K,hK,h⟩
    refine ⟨1/32/m,√K/m,by positivity,by positivity,?_⟩
    filter_upwards [h] with i hi
    have lo := sqrt_le_sqrt (hb i)
    have up := sqrt_le_sqrt hi
    rw [sqrt_div (hl i), show √(1024:ℝ)=32 by
      rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ)<32)]; norm_num] at lo
    rw [sqrt_mul hK.le] at up
    rw [factor i,div_le_div_iff_of_pos_right (hp i),
      div_le_div_iff_of_pos_right (hp i),div_mul_eq_mul_div,div_mul_eq_mul_div (√K) m,
      div_le_div_iff_of_pos_right hm,div_le_div_iff_of_pos_right hm]
    exact ⟨by linarith only [lo],up⟩

/-- The criterion with both the square root and the division by N included. -/
theorem area_criterion (p : Family k) (hk : 4 ≤ k) :
    areaRate p.N (fun i => raw (p.N i) (p.g i)) 1 ↔ small p.N p.H :=
  (areaRate_iff (by norm_num) (fun i => (p.pos i).trans (p.lt i))
    (fun i => all_raw_lower (p.pos i) (p.lt i)
      ((p.path i).generator_coprime (p.gen i)).symm)).trans (p.criterion hk)

theorem area_classical (p : Family 3) :
    areaRate p.N (fun i => raw (p.N i) (p.g i)) 1 :=
  (areaRate_iff (by norm_num) (fun i => (p.pos i).trans (p.lt i))
    (fun i => all_raw_lower (p.pos i) (p.lt i)
      ((p.path i).generator_coprime (p.gen i)).symm)).mpr p.classical_optimal

theorem area_reflected (p : Family k) (hk : 3 ≤ k) :
    areaRate p.N (fun i => sym (p.N i) (p.g i)) 2 :=
  (areaRate_iff (by norm_num) (fun i => (p.pos i).trans (p.lt i))
    (fun i => (full_tree (p.path i) hk (p.pos i) (p.lt i) (p.gen i)).2.2.2.1)).mpr
    (p.reflection hk)

end QMC.Introduction
