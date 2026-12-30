module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Order.Basic

@[expose] public section

/-!
# Exact dual minima for a constant partial quotient

All vectors, including points on the axes, occur in the quantifier in
`Shortest`.  A dual vector is an integer pair satisfying the indicated
divisibility condition. No optimality of an arbitrary basis is assumed.
-/
namespace QMC.Metallic

/-- Continuant recurrence with a shifted initial index. -/
def F (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * F a (n + 1) + F a n

/-- Denominator of the finite continued fraction with k digits a. -/
def Q (a : ℤ) (k : ℕ) := F a (k+1)

/-- Numerator of the finite continued fraction with k digits a. -/
abbrev P := F

@[simp] theorem P_zero (a : ℤ) : P a 0 = 0 := rfl
@[simp] theorem Q_zero (a : ℤ) : Q a 0 = 1 := rfl
theorem P_next (a : ℤ) (k : ℕ) : P a (k+1) = Q a k := rfl
theorem Q_next (a : ℤ) (k : ℕ) : Q a (k+1) = a * Q a k + P a k := rfl

variable {a : ℤ}

theorem bounds (ha : 1 ≤ a) (k : ℕ) :
    0 ≤ P a k ∧ P a k ≤ Q a k ∧ 0 < Q a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [P_next, Q_next]
    have ha' := mul_le_mul_of_nonneg_right ha ih.2.2.le
    omega

theorem Q_pos (ha : 1 ≤ a) (k : ℕ) : 0 < Q a k := (bounds ha k).2.2

theorem P_nonneg (ha : 1 ≤ a) (k : ℕ) : 0 ≤ P a k := (bounds ha k).1

theorem Q_growth (ha : 1 ≤ a) (k : ℕ) : (k : ℤ) ≤ Q a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Q_next]
    have h := mul_le_mul_of_nonneg_right ha (Q_pos ha k).le
    cases k with
    | zero => simp_all
    | succ n =>
      rw [P_next]
      have := Q_pos ha n
      omega

/-- The sign in Cassini is essential for the dual congruences. -/
theorem cassini (a : ℤ) (k : ℕ) :
    (Q a k)^2 - a * Q a k * P a k - (P a k)^2 = (-1 : ℤ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [P_next, Q_next, pow_succ (-1 : ℤ) k, ← ih]
    ring

theorem doubling (a : ℤ) (k : ℕ) :
    Q a (2*k) = (Q a k)^2 + (P a k)^2 ∧
    P a (2*k) = P a k * (2 * Q a k - a * P a k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    simp only [Q_next, P_next, ih.1, ih.2]
    constructor <;> ring

/-- S = Q_{k+1} + Q_{k-1}. -/
def S (a : ℤ) (k : ℕ) := a * Q a k + 2 * P a k

theorem doubling_odd (a : ℤ) (k : ℕ) :
    Q a (2*k+1) = Q a k * S a k ∧
    P a (2*k+1) = P a k * S a k + (-1 : ℤ)^k := by
  rw [Q_next, P_next, (doubling a k).1, (doubling a k).2, ← cassini a k]
  unfold S
  constructor <;> ring

theorem S_lower (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) : 2 * Q a k ≤ S a k := by
  unfold S
  by_cases h : a = 1
  · subst a
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hp := (bounds (a:=1) le_rfl j).2.1
    rw [P_next, Q_next]
    omega
  · have := mul_le_mul_of_nonneg_right (show 2 ≤ a by omega) (Q_pos ha k).le
    have := P_nonneg ha k
    omega

def Shortest (N g L : ℤ) : Prop :=
  (∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ N ∣ x + g*y ∧ |x| + |y| = L) ∧
  ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → N ∣ x + g*y → L ≤ |x| + |y|

/-- For a square basis, any combination with two nonzero integer
coefficients has squared Euclidean norm at least twice the determinant. -/
theorem square_minimum {q b s t : ℤ} (hq : 0 < q)
    (hn : q*s - b*t ≠ 0 ∨ b*s + q*t ≠ 0) :
    q + |b| ≤ |q*s - b*t| + |b*s + q*t| := by
  by_cases hs : s = 0
  · subst s
    have ht : t ≠ 0 := by intro h; subst t; simp at hn
    simp only [mul_zero, zero_sub, abs_neg, zero_add, abs_mul, abs_of_pos hq]
    nlinarith [mul_nonneg (add_nonneg hq.le (abs_nonneg b))
      (sub_nonneg.mpr (Int.one_le_abs ht))]
  by_cases ht : t = 0
  · subst t
    simp only [mul_zero, sub_zero, add_zero, abs_mul, abs_of_pos hq]
    nlinarith [mul_nonneg (add_nonneg hq.le (abs_nonneg b))
      (sub_nonneg.mpr (Int.one_le_abs hs))]
  have hst : 2 ≤ s^2 + t^2 := by
    have hs' := Int.one_le_abs hs
    have ht' := Int.one_le_abs ht
    nlinarith [sq_abs s, sq_abs t]
  have hx := abs_nonneg (q*s - b*t)
  have hy := abs_nonneg (b*s + q*t)
  have norm : (q*s - b*t)^2 + (b*s + q*t)^2 = (q^2+b^2)*(s^2+t^2) := by ring
  have big : (q + |b|)^2 ≤ (|q*s - b*t| + |b*s + q*t|)^2 := by
    calc
      _ ≤ (q^2 + b^2) * 2 := by nlinarith [sq_nonneg (q - |b|), sq_abs b]
      _ ≤ (q^2 + b^2) * (s^2+t^2) :=
        mul_le_mul_of_nonneg_left hst (add_nonneg (sq_nonneg q) (sq_nonneg b))
      _ = (q*s - b*t)^2 + (b*s + q*t)^2 := norm.symm
      _ ≤ _ := by nlinarith [mul_nonneg hx hy, sq_abs (q*s - b*t), sq_abs (b*s + q*t)]
  nlinarith

private theorem sign_abs (k : ℕ) : |(-1 : ℤ)^k| = 1 := by simp [abs_pow]

private theorem sign_sq (k : ℕ) : ((-1 : ℤ)^k)^2 = 1 := by
  rw [← sq_abs, sign_abs, one_pow]

/-- Every dual vector at an even index is a linear combination of
(q, c*p) and (-c*p, q), where c=(-1)^k, q=Q_k and p=P_k. -/
theorem even_coordinates (a : ℤ) (k : ℕ) (x y : ℤ)
    (h : Q a (2*k) ∣ x + P a (2*k) * y) :
    ∃ s t : ℤ, x = Q a k * s - ((-1 : ℤ)^k * P a k) * t ∧
               y = ((-1 : ℤ)^k * P a k) * s + Q a k * t := by
  rw [(doubling a k).1, (doubling a k).2] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨Q a k*z - P a k*y, (-1 : ℤ)^k*((Q a k-a*P a k)*y-P a k*z), ?_, ?_⟩
  · linear_combination hz + P a k*((Q a k-a*P a k)*y-P a k*z) * sign_sq k
  · linear_combination -((-1 : ℤ)^k*y) * cassini a k - y * sign_sq k

theorem shortest_even (ha : 1 ≤ a) (k : ℕ) :
    Shortest (Q a (2*k)) (P a (2*k)) (Q a k + P a k) := by
  have hq := Q_pos ha k
  have hp := P_nonneg ha k
  constructor
  · refine ⟨-((-1 : ℤ)^k * P a k), Q a k, Or.inr hq.ne', ?_, ?_⟩
    · refine ⟨P a k, ?_⟩
      rw [(doubling a k).1, (doubling a k).2]
      linear_combination P a k * cassini a k
    · rw [abs_neg, abs_mul, sign_abs, one_mul, abs_of_nonneg hp, abs_of_pos hq, add_comm]
  · intro x y hn hd
    obtain ⟨s,t,rfl,rfl⟩ := even_coordinates a k x y hd
    have hlo := square_minimum hq hn
    rwa [abs_mul, sign_abs, one_mul, abs_of_nonneg hp] at hlo

/-- If x+c*y is nonzero it is a multiple of S, hence its size is at least
2Q_k. If it vanishes, Cassini forces Q_k to divide y. -/
theorem shortest_odd (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    Shortest (Q a (2*k+1)) (P a (2*k+1)) (2*Q a k) := by
  have hq := Q_pos ha k
  rw [(doubling_odd a k).1, (doubling_odd a k).2]
  constructor
  · refine ⟨-((-1 : ℤ)^k * Q a k), Q a k, Or.inr hq.ne', ?_, ?_⟩
    · refine ⟨P a k, ?_⟩
      ring
    · rw [abs_neg, abs_mul, sign_abs, one_mul, abs_of_pos hq, two_mul]
  · intro x y hn hd
    obtain ⟨z, hz⟩ := hd
    have he : x + (-1 : ℤ)^k * y = S a k * (Q a k * z - P a k * y) := by
      linear_combination hz
    have hs := S_lower ha hk
    by_cases h : x + (-1 : ℤ)^k * y = 0
    · have hd' : Q a k * z - P a k * y = 0 :=
        (mul_eq_zero.mp (he.symm.trans h)).resolve_left (by omega)
      have hc : Q a k ∣ (-1 : ℤ)^k * y := by
        refine ⟨(Q a k - a*P a k)*y - P a k*z, ?_⟩
        linear_combination P a k * hd' - y * cassini a k
      have hy : y ≠ 0 := by
        intro hy
        subst y
        simp at h hn
        contradiction
      have habs : |(-1 : ℤ)^k * y| = |y| := by rw [abs_mul, sign_abs, one_mul]
      have hq' : Q a k ≤ |y| := Int.le_of_dvd (abs_pos.mpr hy)
        (habs ▸ (dvd_abs _ _).mpr hc)
      have hx : |x| = |y| := by rw [eq_neg_of_add_eq_zero_left h,abs_neg,habs]
      omega
    · have hle := Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs (S a k) _).mpr
        ⟨Q a k*z - P a k*y, he⟩)
      have habs := abs_add_le x ((-1 : ℤ)^k * y)
      rw [abs_mul, sign_abs, one_mul] at habs
      omega

end QMC.Metallic
