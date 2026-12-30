module

public import QMC.Reversal

@[expose] public section

/-! Tail maps and the additive observable of a finite continued fraction. -/

open Filter Topology
namespace QMC.CF
noncomputable section

/-- The continued fraction determined by a word and a right tail. -/
def act : List ℤ → ℝ → ℝ
  | [], E => E
  | c :: w, E => 1 / ((c:ℝ) + act w E)

/-- Total cost of the word with prescribed exterior left and right tails. -/
def cost (f : ℤ → ℝ → ℝ → ℝ) : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: w, D, E => f c D (act w E) + cost f w (1/((c:ℝ)+D)) E

variable (f : ℤ → ℝ → ℝ → ℝ) (u v : List ℤ) (D E : ℝ)

theorem act_zero : act u 0 = value u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [act, ih, value]

theorem act_append : act (u ++ v) E = act u (act v E) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, act, ih, act]

theorem cost_append : cost f (u ++ v) D E =
    cost f u D (act v E) + cost f v (act u.reverse D) E := by
  induction u generalizing D with
  | nil => simp [cost, act]
  | cons a u ih =>
    rw [List.cons_append, cost, act_append, ih, cost, List.reverse_cons, act_append,
      act, act, add_assoc]

theorem periodic_split (w : List ℤ) (n : ℕ) (hw : 0 < w.length) :
    periodic w n = copies w (n/w.length) ++ w.take (n%w.length) := by
  have h := Nat.mod_add_div n w.length
  rw [Nat.mul_comm] at h
  have hle : n/w.length+1 ≤ n+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have hlen : n ≤ (n/w.length+1)*w.length := by
    rw [Nat.add_mul,one_mul]
    have := Nat.mod_lt n hw
    omega
  rw [periodic_take hle hlen, copies_succ, List.take_append, copies_length,
    List.take_of_length_le (by rw [copies_length]; omega),
    show n - n/w.length*w.length = n%w.length by omega]

end
end QMC.CF
