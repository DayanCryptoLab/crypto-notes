module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import QMC.PeriodicOrder

@[expose] public section

/-! An exact counterexample to the two proposed upper bounds.
The proof uses no quadrature or floating point computation. -/
noncomputable section

namespace QMC.Periodic

open Finset Filter Topology

variable {s : ℝ}

private theorem near_one :
    ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ),
      1 < s ∧ (2:ℝ)^s ≤ 3 ∧ (3:ℝ)^s ≤ 4 ∧ (4:ℝ)^s ≤ 5 ∧ 100 ≤ Z s := by
  have hex : ∃ S : Finset ℕ, 100 < ∑ m ∈ S, pterm 1 m := by
    by_contra! h
    have hs := summable_of_sum_le pterm_nonneg h
    exact Real.not_summable_one_div_natCast (by simpa [show pterm 1 = (fun n : ℕ => 1/(n:ℝ)) by ext; simp [pterm]] using hs)
  obtain ⟨S,hS⟩ := hex
  let T := S.erase 0
  have hT : 100 < ∑ m ∈ T, pterm 1 m := by
    unfold T
    rwa [Finset.sum_erase S (by simp [pterm] : pterm 1 0 = 0)]
  have hcont : ∀ A : Finset ℕ, 0 ∉ A → Continuous (fun s : ℝ => ∑ m ∈ A, pterm s m) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert m A hm ih =>
      intro hn
      have hm' : m ≠ 0 := by intro he; apply hn; simp [he]
      have ha : 0 ∉ A := fun hz => hn (mem_insert_of_mem hz)
      simp_rw [Finset.sum_insert hm]
      refine Continuous.add ?_ (ih ha)
      exact continuous_const.div (Real.continuous_const_rpow (by positivity))
        (fun s => (Real.rpow_pos_of_pos (by exact_mod_cast (Nat.pos_of_ne_zero hm')) _).ne')
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), 1 < s := eventually_mem_nhdsWithin
  have h2 : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), (2:ℝ)^s < 3 :=
    (Real.continuousAt_const_rpow (a:=2) (by norm_num)).eventually_lt continuousAt_const
      (by norm_num)
  have h3 : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), (3:ℝ)^s < 4 :=
    (Real.continuousAt_const_rpow (a:=3) (by norm_num)).eventually_lt continuousAt_const
      (by norm_num)
  have h4 : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), (4:ℝ)^s < 5 :=
    (Real.continuousAt_const_rpow (a:=4) (by norm_num)).eventually_lt continuousAt_const
      (by norm_num)
  have ht : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), 100 < ∑ m ∈ T, pterm s m :=
    continuousAt_const.eventually_lt (hcont T (by simp [T])).continuousAt hT
  apply (h1.and ((h2.and (h3.and (h4.and ht))).filter_mono nhdsWithin_le_nhds)).mono
  rintro s ⟨hs,he,hf,hg,ht⟩
  exact ⟨hs,he.le,hf.le,hg.le,ht.le.trans
    ((pterm_summable hs).sum_le_tsum T (fun i _ => pterm_nonneg i))⟩

/-- For each sign and residue there is exactly one position in a
three-element block. -/
private def place (r : Fin 3) (e : Bool) (m : ℕ) : ℤ :=
  if e then 3*(m:ℤ) + (if r.val = 0 then 3 else r.val)
  else -3*(m:ℤ)-3+r.val

private theorem place_nonzero (r : Fin 3) (e : Bool) (m : ℕ) : place r e m ≠ 0 := by
  unfold place
  split_ifs <;> omega

private theorem place_bound (r : Fin 3) (e : Bool) (m : ℕ) :
    (place r e m).natAbs ≤ 3*(m+1) := by
  unfold place
  split_ifs <;> omega

private theorem place_inj {r t : Fin 3} {e f : Bool} {m n : ℕ}
    (h : place r e m = place t f n) : r = t ∧ e = f ∧ m = n := by
  cases e <;> cases f <;> simp only [place, Bool.false_eq_true, ite_true, ite_false] at h
    <;> (try split_ifs at h) <;> simp <;> omega

private abbrev Choices := Fin 3 × Bool × Bool

private def pair (p : Choices × ℕ × ℕ) : Point :=
  (place p.1.1 p.1.2.1 p.2.1, place p.1.1 p.1.2.2 p.2.2)

private theorem pair_inj : Function.Injective pair := by
  rintro ⟨⟨r,e,f⟩,m,n⟩ ⟨⟨r',e',f'⟩,m',n'⟩ he
  obtain ⟨hr,he',hm⟩ := place_inj (r:=r) (t:=r') (e:=e) (f:=e') (m:=m) (n:=m')
    (congrArg Prod.fst he)
  obtain ⟨_,hf,hn⟩ := place_inj (r:=r) (t:=r') (e:=f) (f:=f') (m:=n) (n:=n')
    (congrArg Prod.snd he)
  simp only [hr,he',hm,hf,hn]

private theorem pair_dual (p : Choices × ℕ × ℕ) :
    dual 3 2 (pair p) ∧ pair p ≠ 0 := by
  refine ⟨?_,fun h => place_nonzero p.1.1 p.1.2.1 p.2.1 (congrArg Prod.fst h)⟩
  simp only [dual,pair,place,Nat.cast_ofNat]
  split_ifs <;> omega

private theorem place_weight (hs : 1 < s) (h3 : (3:ℝ)^s ≤ 4)
    (r : Fin 3) (e : Bool) (m : ℕ) :
    pterm s (m+1)/5 ≤ altWeight s (place r e m) := by
  have h0 : (1:ℝ) ≤ ((↑(m+1:ℕ):ℝ)^s) :=
    Real.one_le_rpow (by exact_mod_cast (Nat.le_add_left 1 m)) (by linarith)
  have h := Real.rpow_le_rpow (show (0:ℝ) ≤ ((place r e m).natAbs:ℝ) by positivity)
    (show ((place r e m).natAbs:ℝ) ≤ 3 * (↑(m+1:ℕ):ℝ) by exact_mod_cast place_bound r e m)
    (show 0 ≤ s by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h
  rw [pterm, altWeight, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

private theorem lower_three (hs : 1 < s) (h3 : (3:ℝ)^s ≤ 4) :
    12/25 * (Z s)^2 ≤ altErrorSq 3 2 s := by
  have hsum := (compare_errors (N:=3) (g:=2) (by decide) (by decide) (by decide) hs).1
  let f := fun m : ℕ => pterm s (m+1)
  have hf : HasSum f (Z s) := by
    apply (hasSum_nat_add_iff (f:=pterm s) 1).mpr
    have h0 : pterm s 0 = 0 := by simp [pterm, Real.zero_rpow (by linarith : s ≠ 0)]
    simpa [sum_range_one,h0,Z] using (pterm_summable hs).hasSum
  have hf0 : 0 ≤ f := fun i => pterm_nonneg (s:=s) (i+1)
  have hf2 := hf.summable.mul_of_nonneg hf.summable hf0 hf0
  have hts := hf.mul hf hf2
  rw [pow_two, ← hts.tsum_eq, ← tsum_mul_left]
  apply (hf2.mul_left _).tsum_le_of_sum_le
  intro S
  let T := (univ : Finset Choices) ×ˢ S
  have h := hsum.sum_le_tsum (T.image pair)
    (fun z _ => (compare_mass (N:=3) (g:=2) hs z).1)
  rw [sum_image pair_inj.injOn] at h
  refine le_trans ?_ h
  calc
    _ = ∑ p ∈ T, f p.2.1/5 * (f p.2.2/5) := by
      rw [show T = _ from rfl, sum_product]
      simp only [sum_const,card_univ,nsmul_eq_mul,Choices,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_bool]
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      push_cast
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      rw [altMass, ite_eq_left (pair_dual p)]
      exact mul_le_mul (place_weight hs h3 ..) (place_weight hs h3 ..)
        (div_nonneg (hf0 _) (by norm_num)) (by unfold altWeight; positivity)

/-- Right-hand side of the proposed bound after multiplication by 3^s.
The factor is either 9^(s/2) or 4^s, for the digits [1,2]. -/
def rejected (s F : ℝ) : ℝ :=
  2*F*Z s * powerSum s 0 (digits 3 2) + 2*Z s + (Z s)^2

private theorem rejected_lt (hs : 1 < s) (h2 : (2:ℝ)^s ≤ 3)
    (h3 : (3:ℝ)^s ≤ 4) (hz : 100 ≤ Z s) {F : ℝ} (hF : F ≤ 5) :
    rejected s F < (3:ℝ)^s * altErrorSq 3 2 s := by
  have hd : digits 3 2 = [1,2] := by
    rw [digits,dite_eq_right (by decide : 2 ≠ (0:ℕ))]
    change 1 :: digits 2 1 = [1,2]
    rw [digits,dite_eq_right (by decide : 1 ≠ (0:ℕ))]
    change 1 :: 2 :: digits 1 0 = [1,2]
    rw [digits,dite_eq_left rfl]
  have he : powerSum s 0 (digits 3 2) = 1+(2:ℝ)^s := by simp [hd,powerSum]
  have hz0 : 0 ≤ Z s := Z_nonneg
  have hu : 2*F*Z s * powerSum s 0 (digits 3 2) ≤ 2*5*Z s * 4 := by
    rw [he]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hF (by norm_num : (0:ℝ) ≤ 2)) hz0)
      (by linarith) (by positivity) (by positivity)
  have h3' : 3 ≤ (3:ℝ)^s := Real.self_le_rpow_of_one_le (by norm_num) hs.le
  have hl : 3 * (12/25 * (Z s)^2) ≤ (3:ℝ)^s * altErrorSq 3 2 s :=
    mul_le_mul h3' (lower_three hs h3) (by positivity) (by positivity)
  unfold rejected
  nlinarith

/-- Both candidate bounds from the draft fail for both choices of weights at
the fixed reduced fraction 2/3, throughout some interval to the right of 1. -/
theorem counterexample :
    ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), 1 < s ∧
      ∀ F ∈ ({(9:ℝ)^(s/2), (4:ℝ)^s} : Set ℝ),
        rejected s F < (3:ℝ)^s * altErrorSq 3 2 s ∧
        rejected s F < (3:ℝ)^s * errorSq 3 2 s := by
  apply near_one.mono
  rintro s ⟨hs,h2,h3,h4,hz⟩
  refine ⟨hs, ?_⟩
  intro F hF
  have h9 : (9:ℝ)^(s/2) = (3:ℝ)^s := by
    rw [show (9:ℝ) = (3:ℝ)^2 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hfp : F ≤ 5 := by
    rcases hF with h|h
    · change F = _ at h
      rw [h,h9]
      linarith
    · change F = _ at h
      rw [h]
      exact h4
  have hl := rejected_lt hs h2 h3 hz hfp
  exact ⟨hl, hl.trans_le (mul_le_mul_of_nonneg_left
    (compare_errors (N:=3) (g:=2) (by decide) (by decide) (by decide) hs).2.1
    (by positivity))⟩

end QMC.Periodic
