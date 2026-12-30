module

public import QMC.Criterion

@[expose] public section

/-! # Discrepancy criteria without any Markov hypothesis -/
noncomputable section
namespace QMC.Star
open QMC.Markov QMC.Periodic Real Filter
variable {n g : ℕ}

def sumSq (n g : ℕ) := powerSum 2 0 (digits n g)

theorem shift_two (h : g ≤ n) : powerSum 2 2 (digits n g) ≤ 9 * sumSq n g := by
  unfold sumSq
  induction g using Nat.strong_induction_on generalizing n with
  | ind g ih =>
    by_cases h0 : g = 0
    · simp [h0,digits,powerSum]
    have hp := Nat.pos_of_ne_zero h0
    have hl := Nat.mod_lt n hp
    have ht := ih (n % g) hl hl.le
    have hq : 1 ≤ n/g := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
    have hq' : 1 ≤ (↑(n/g) : ℝ) := by exact_mod_cast hq
    rw [digits, dite_eq_right h0]
    have hh (a : ℕ) : powerSum 2 a (n/g :: digits g (n%g)) =
        ((n/g:ℕ) + (a:ℝ))^2 + powerSum 2 a (digits g (n%g)) := by
      simp [powerSum]
    rw [hh,hh]
    push_cast
    nlinarith [sq_nonneg ((↑(n/g) : ℝ)-1)]

def digitConst : ℝ := 4 * Z 2 * (10 + Z 2) + 10

theorem digitConst_pos : 10 ≤ digitConst := by
  have hz := Z_nonneg (s := 2)
  unfold digitConst
  exact le_add_of_nonneg_left (by positivity)

theorem V_digits (hg : 0 < g) (hl : g < n) (hc : n.Coprime g) :
    sumSq n g / 512 ≤ V n g ∧
    V n g ≤ (digitConst - 10) * (1 + sumSq n g) + 1/9 := by
  have hs : 1 < (2:ℝ) := by norm_num
  have hp : 0 ≤ sumSq n g :=
    (log_nonneg (by exact_mod_cast hg.trans hl : 1 ≤ (n:ℝ))).trans (log_lower (hg.trans hl) hl.le hc hs)
  have hV := V_lower hg hl hc
  have hv := (div_nonneg (log_nonneg (by exact_mod_cast hg.trans hl : 1 ≤ (n:ℝ)))
    (by norm_num : (0:ℝ) ≤ 512)).trans hV
  obtain ⟨h₁,h₂⟩ := bounds hg hl hc hs
  rw [rpow_two] at h₁ h₂
  rw [V_eq_periodic]
  change 2 * sumSq n g ≤ _ at h₁
  constructor
  · have hpi := pow_le_pow_left₀ pi_pos.le pi_lt_four.le 4
    linarith [V_compare_lower hg hl hc, mul_le_mul_of_nonneg_right hpi hv]
  · have hu : Periodic.V n g - 1/9 ≤ (n:ℝ)^2 * errorSq n g 2 := by
      rcases le_or_gt (Periodic.V n g - 1/9) 0 with h|h
      · linarith
      · have hpi : 1 ≤ (4:ℝ)*π^4 := by
          have h1 : 1 ≤ π^4 := one_le_pow₀ (by linarith [pi_gt_three])
          linarith
        rw [Periodic.V_eq hg hl hc]
        nlinarith [mul_le_mul_of_nonneg_right hpi h.le, sq_nonneg π]
    have hz := Z_nonneg (s := 2)
    have hw : 1 + Z 2 + powerSum 2 2 (digits n g) ≤ (10 + Z 2)*(1 + sumSq n g) := by
      nlinarith [shift_two hl.le]
    unfold digitConst
    linarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4 * Z 2)]

theorem drift_square (hl : g < n) (hc : n.Coprime g) :
    A n g ^ 2 ≤ 288 * (s g n + 3/4)^2 + 338 ∧
    (s g n + 3/4)^2 ≤ (A n g ^ 2 + 169)/72 := by
  have ha := abs_le.mp (alternating_bound hl hc)
  have he : (12 * (s g n + 3/4) + A n g)^2 ≤ (13:ℝ)^2 := by
    apply sq_le_sq' <;> linarith
  constructor
  · nlinarith [sq_nonneg (24*(s g n + 3/4) + A n g)]
  · nlinarith [sq_nonneg (12*(s g n + 3/4) + 2*A n g)]

theorem raw_digits (hg : 0 < g) (hl : g < n) (hc : n.Coprime g)
    (hL : 160 ≤ log n) :
    (sumSq n g + A n g ^ 2) / 5000 ≤ raw n g ∧
    raw n g ≤ digitConst * (sumSq n g + A n g ^ 2) := by
  have hn := hg.trans hl
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : 1 ≤ sumSq n g := by
    have hh : log n ≤ sumSq n g := log_lower hn hl.le hc (by norm_num)
    linarith
  have h3 : 160 ≤ sumSq n g := hL.trans (log_lower hn hl.le hc (by norm_num))
  obtain ⟨h₄,h₅⟩ := V_digits hg hl hc
  obtain ⟨h₆,h₇⟩ := drift_square hl hc
  have hh := digitConst_pos
  rw [raw_eq hn hc]
  constructor
  · linarith [sq_nonneg (s g n+3/4), show 0 ≤ 1/(72*(n:ℝ)^2) by positivity]
  · have h₈ : 1/(72*(n:ℝ)^2) ≤ 1/72 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have ha := mul_le_mul_of_nonneg_left (sq_nonneg (A n g)) (by linarith : 0 ≤ digitConst-1)
    have hb := mul_le_mul_of_nonneg_left (show 3*(1+sumSq n g) ≤ 4*sumSq n g by linarith)
      (by linarith : 0 ≤ digitConst-10)
    linarith [sq_nonneg (A n g)]

end QMC.Star

namespace QMC.Star
open QMC.Markov QMC.Periodic Real Filter

theorem sym_digits {n g : ℕ} (hg : 0 < g) (hl : g < n) (hc : n.Coprime g)
    (hL : 160 ≤ log n) :
    sumSq n g / 1024 ≤ sym n g ∧ sym n g ≤ digitConst * sumSq n g := by
  have hn := hg.trans hl
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : 1 ≤ (n:ℝ)^2 := by nlinarith
  have h3 : 160 ≤ sumSq n g := hL.trans (log_lower hn hl.le hc (by norm_num))
  obtain ⟨h₄,h₅⟩ := V_digits hg hl hc
  have hb := mul_le_mul_of_nonneg_left (show 1+sumSq n g ≤ 2*sumSq n g by linarith)
    (sub_nonneg.mpr digitConst_pos)
  have ha : 0 ≤ 1/(24*(n:ℝ)^2) := by positivity
  have hx : 1/(24*(n:ℝ)^2) ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd : 1/(8*(n:ℝ)^2) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : 0 ≤ 1/(8*(n:ℝ)^2) := by positivity
  rw [sym_eq hn hc]
  split <;> constructor <;> linarith

variable {N G : ℕ → ℕ}
theorem criteria (hg : ∀ i, 0 < G i) (hl : ∀ i, G i < N i) (hc : ∀ i, (N i).Coprime (G i))
    (hGrow : Tendsto (fun i => (N i:ℝ)) atTop atTop) :
    (optimal N (fun i => raw (N i) (G i)) ↔
      logarithmic N (fun i => sumSq (N i) (G i) + A (N i) (G i) ^ 2)) ∧
    (optimal N (fun i => sym (N i) (G i)) ↔
      logarithmic N (fun i => sumSq (N i) (G i))) := by
  have hz : 0 < digitConst := by linarith [digitConst_pos]
  have he : ∀ᶠ i in atTop, 160 ≤ log (N i) :=
    (tendsto_log_atTop.comp hGrow).eventually (eventually_ge_atTop 160)
  have ha (i : ℕ) : log (N i) ≤ sumSq (N i) (G i) :=
    log_lower ((hg i).trans (hl i)) (hl i).le (hc i) (by norm_num)
  constructor
  · constructor
    · rintro ⟨_,K,hK,h⟩
      refine ⟨5000*K, by positivity, ?_⟩
      filter_upwards [he,h] with i hi h₁
      linarith [(raw_digits (hg i) (hl i) (hc i) hi).1]
    · rintro ⟨K,hK,h⟩
      refine ⟨he.mono (fun i hi => raw_lower (hg i) (hl i) (hc i) hi), digitConst*K,
        by positivity, ?_⟩
      filter_upwards [he,h] with i hi h₁
      exact (raw_digits (hg i) (hl i) (hc i) hi).2.trans
        ((mul_le_mul_of_nonneg_left h₁ hz.le).trans_eq (mul_assoc ..).symm)
  · constructor
    · rintro ⟨_,K,hK,h⟩
      refine ⟨1024*K, by positivity, ?_⟩
      filter_upwards [he,h] with i hi h₁
      linarith [(sym_digits (hg i) (hl i) (hc i) hi).1]
    · rintro ⟨K,hK,h⟩
      refine ⟨?_, digitConst*K, by positivity, ?_⟩
      · filter_upwards [he] with i hi
        linarith [ha i,(sym_digits (hg i) (hl i) (hc i) hi).1]
      · filter_upwards [he,h] with i hi h₁
        exact (sym_digits (hg i) (hl i) (hc i) hi).2.trans
          ((mul_le_mul_of_nonneg_left h₁ hz.le).trans_eq (mul_assoc ..).symm)

end QMC.Star
