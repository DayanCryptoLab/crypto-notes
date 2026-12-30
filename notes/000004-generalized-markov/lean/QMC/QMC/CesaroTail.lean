module

public import QMC.CesaroBasic

@[expose] public section

/-! A uniform tail estimate, fixed points, and the mean cost of a period. -/
namespace QMC.CF
noncomputable section

variable {u v w : List ℤ} {D E : ℝ}

theorem act_mem (hw : Good w) (hE : E ∈ Set.Icc (0:ℝ) 1) :
    act w E ∈ Set.Icc (0:ℝ) 1 := by
  induction w with
  | nil => exact hE
  | cons c w ih =>
    have hc : 1 ≤ (c:ℝ) := by exact_mod_cast hw _ List.mem_cons_self
    have h : 1 ≤ (c:ℝ) + act w E := by linarith [(ih hw.tail).1]
    rw [act]
    exact ⟨by have : 0 < (c:ℝ)+act w E := by linarith
              positivity, (div_le_one (by linarith)).mpr h⟩

theorem act_continuous (hw : Good w) : ContinuousOn (act w) (Set.Icc (0:ℝ) 1) := by
  induction w with
  | nil => exact continuousOn_id
  | cons c w ih =>
    have hc : 1 ≤ (c:ℝ) := by exact_mod_cast hw _ List.mem_cons_self
    exact continuousOn_const.div₀ (continuousOn_const.add (ih hw.tail))
      (fun E hE => by linarith [(act_mem hw.tail hE).1])

/-- One extra digit improves a bound 1/L to 1/(L+1), even for strings of ones. -/
private theorem one_step {a x y L : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hL : 0 < L) (h : |x-y| ≤ 1/L) :
    |1/(a+x) - 1/(a+y)| ≤ 1/(L+1) := by
  have hx' : 0 < a+x := by linarith
  have hy' : 0 < a+y := by linarith
  have hxy : 1 + |x-y| ≤ (a+x)*(a+y) := by
    have h' := mul_le_mul (show 1+x ≤ a+x by linarith)
      (show 1+y ≤ a+y by linarith) (by linarith) hx'.le
    have h'' := abs_sub x y
    rw [abs_of_nonneg hx,abs_of_nonneg hy] at h''
    nlinarith
  rw [div_sub_div _ _ hx'.ne' hy'.ne', one_mul, mul_one, add_sub_add_left_eq_sub,
    abs_div, abs_sub_comm y x, abs_of_pos (mul_pos hx' hy'),
    div_le_div_iff₀ (mul_pos hx' hy') (by positivity)]
  rw [le_div_iff₀ hL] at h
  nlinarith

theorem act_shrink (hw : Good w) (hD : D ∈ Set.Icc (0:ℝ) 1)
    (hE : E ∈ Set.Icc (0:ℝ) 1) :
    |act w D - act w E| ≤ 1/((w.length:ℝ)+1) := by
  induction w with
  | nil =>
    simp only [act,List.length_nil,Nat.cast_zero,zero_add,div_one,abs_le]
    constructor <;> linarith [hD.1,hD.2,hE.1,hE.2]
  | cons c w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,act,act]
    exact one_step (by exact_mod_cast hw _ List.mem_cons_self)
      (act_mem hw.tail hD).1 (act_mem hw.tail hE).1 (by positivity) (ih hw.tail)

theorem exists_tail (hw : Good w) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, act w x = x := by
  have h := intermediate_value_Icc' zero_le_one ((act_continuous hw).sub continuousOn_id)
  have h0 := act_mem hw (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have h1 := act_mem hw (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  obtain ⟨x,hx,he⟩ := h (show (0:ℝ) ∈ Set.Icc (act w 1 - 1) (act w 0 - 0) from
    ⟨sub_nonpos.mpr h1.2, sub_nonneg.mpr h0.1⟩)
  exact ⟨x,hx,sub_eq_zero.mp he⟩

/-- Fixed point of a positive continued-fraction period. -/
def alpha (w : List ℤ) : ℝ := by
  classical
  exact if h : Good w then (exists_tail h).choose else 0

theorem alpha_mem (hw : Good w) : alpha w ∈ Set.Icc (0:ℝ) 1 := by
  rw [alpha, dite_eq_left hw]
  exact (exists_tail hw).choose_spec.1

theorem alpha_fixed (hw : Good w) : act w (alpha w) = alpha w := by
  rw [alpha, dite_eq_left hw]
  exact (exists_tail hw).choose_spec.2

theorem act_copies {x : ℝ} (h : act w x = x) (n : ℕ) : act (copies w n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,act_append,h,ih]

theorem act_converges (hw : Good w) (hl : 0 < w.length)
    (hE : E ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    |act (copies w n) E - alpha w| ≤ 1/((n:ℝ)+1) := by
  have h := act_shrink (hw.copies_good n) hE (alpha_mem hw)
  rw [act_copies (alpha_fixed hw),copies_length] at h
  exact h.trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right (Nat.le_mul_of_pos_right n hl) 1))

theorem alpha_unique (hw : Good w) (hl : 0 < w.length)
    (hE : E ∈ Set.Icc (0:ℝ) 1) (h : act w E = E) : alpha w = E := by
  by_contra hn
  obtain ⟨n,h₁⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
  have h₂ := act_converges hw hl hE n
  rw [act_copies h] at h₂
  exact (not_lt_of_ge h₂) h₁

theorem alpha_rotate (hu : Good u) (hv : Good v) (hl : 0 < (u ++ v).length) :
    alpha (u ++ v) = act u (alpha (v ++ u)) := by
  refine alpha_unique (hu.append hv) hl (act_mem hu (alpha_mem (hv.append hu))) ?_
  rw [act_append,← act_append v u,alpha_fixed (hv.append hu)]

/-- One-period cost at the two infinite tails, divided by the period length. -/
def mean (f : ℤ → ℝ → ℝ → ℝ) (w : List ℤ) : ℝ :=
  cost f w (alpha w.reverse) (alpha w) / w.length

theorem mean_rotate (f : ℤ → ℝ → ℝ → ℝ) (u v : List ℤ) (hu : Good u) (hv : Good v)
    (hl : 0 < (u ++ v).length) : mean f (u ++ v) = mean f (v ++ u) := by
  have hr : 0 < (v.reverse ++ u.reverse).length := by simpa [Nat.add_comm] using hl
  have hq : 0 < (u.reverse ++ v.reverse).length := by simpa [Nat.add_comm] using hl
  have ht : 0 < (v ++ u).length := by simpa [Nat.add_comm] using hl
  unfold mean
  rw [List.reverse_append,List.reverse_append,cost_append,cost_append,
    ← alpha_rotate hv hu ht,← alpha_rotate hu.reverse hv.reverse hq,← alpha_rotate hu hv hl,
    ← alpha_rotate hv.reverse hu.reverse hr, List.length_append,List.length_append,
    Nat.add_comm, add_comm]

end
end QMC.CF
