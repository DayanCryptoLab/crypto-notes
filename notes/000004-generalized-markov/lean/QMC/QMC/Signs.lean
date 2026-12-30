module

public import QMC.DigitCriterion

@[expose] public section

/-! # Effect of changing the generator convention, and finite examples -/
noncomputable section
namespace QMC.Star
open QMC.Markov Real
variable {n g : ℕ}

theorem sign_change (hg : 0 < g) (hl : g < n) (hc : n.Coprime g) :
    V n (n-g) = V n g ∧ sym n (n-g) = sym n g ∧
    raw n g - raw n (n-g) = 3 * s g n := by
  have hn := hg.trans hl
  have hop : n-g = opp n g := by rw [opp,Nat.mod_eq_of_lt hl]
  have hcop := opp_coprime hn hc
  have hV : V n (opp n g) = V n g := by simp [V,P,b_neg hn hc]
  have hs : s (opp n g) n = -s g n := dedekind_neg hn (opp_add hn _) _
  rw [hop,sym_eq hn hcop,sym_eq hn hc,raw_eq hn hc,raw_eq hn hcop,hs,hV]
  refine ⟨rfl,rfl,?_⟩; ring

end QMC.Star

namespace QMC.Markov
open QMC.Star Real
variable {k t x y z g g' : ℕ} {U W H : ℤ}

theorem Path.either_sign (p : Path k t x y z U W H) (hk : 3 ≤ k)
    (hg : 0 < g) (hl : g < z) (h : y*g ≡ x [MOD z]) (h' : g' = g ∨ g' = z-g) :
    |raw z g' - (amplitude k H)^2| ≤ 2 * remainderConst k * (1 + log z) ∧
      sym z g' = sym z g := by
  have hn : 1 ≤ (z:ℝ) := by exact_mod_cast hg.trans hl
  have hr := p.star_estimate hk hg hl h
  have h0 := log_nonneg hn
  have hp := remainder_pos k
  have hh : 0 ≤ remainderConst k * (1+log z) := by positivity
  rcases h' with rfl|rfl
  · exact ⟨hr.trans (by linarith only [hh]), rfl⟩
  obtain ⟨_,hs,hd⟩ := sign_change hg hl (p.generator_coprime h).symm
  have hu := p.score_bound hk
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hv : |3 * s g z| ≤ (k:ℝ) * (1+log z / log 2) := by
    have hab := mul_le_mul_of_nonneg_left hu (show 0 ≤ (k:ℝ)-3 by linarith)
    rw [abs_le] at ⊢
    have hd' := abs_le.mp (p.drift hk h)
    have hn' := (abs_nonneg (H:ℝ)).trans hu
    have hl' := mul_le_mul_of_nonneg_left (abs_le.mp (le_refl |(H:ℝ)|)).1
      (show 0 ≤ (k:ℝ)-3 by linarith)
    have hr' := mul_le_mul_of_nonneg_left (le_abs_self (H:ℝ))
      (show 0 ≤ (k:ℝ)-3 by linarith)
    constructor <;> linarith
  have he : |3 * s g z| ≤ remainderConst k * (1 + log z) := by
    have h2 := log_pos (by norm_num : (1:ℝ) < 2)
    have hb : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    have h1 : 1+log z / log 2 ≤ (1 + 2/log 2)*(1+log z) := by
      have hh' : 0 ≤ (2+log z)/log 2 := by positivity
      simp only [div_eq_mul_inv] at hh' ⊢
      linarith only [hh',h0]
    apply hv.trans
    have hu' := mul_le_mul hb h1 (by positivity) (by positivity)
    rw [← mul_assoc] at hu'
    refine hu'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold remainderConst
    linarith [cap_pos (100*k)]
  refine ⟨?_,hs⟩
  rw [abs_le] at hr he ⊢
  constructor <;> linarith

open QMC.Periodic

theorem example_classical :
    Equation 3 1 2 5 ∧ 2*3 ≡ 1 [MOD 5] ∧ digits 5 3 = [1,1,2] ∧
    alt (digits 5 3) = -2 := by
  have hd : digits 5 3 = [1,1,2] := by norm_num [digits]
  rw [hd]
  norm_num [Equation, Nat.ModEq,alt]

theorem example_spineA :
    spineA 4 3 = (3,11,131) ∧ 4 * 11 - 3 ≠ (131:ℕ) ∧
    11*36 ≡ 3 [MOD 131] ∧ digits 131 36 = [3,1,1,1,3,3] ∧
    alt (digits 131 36) = -2 := by
  have hd : digits 131 36 = [3,1,1,1,3,3] := by norm_num [digits]
  rw [hd]
  norm_num [spineA,Nat.ModEq,alt]

end QMC.Markov
