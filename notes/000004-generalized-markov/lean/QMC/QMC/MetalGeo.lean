module

public import QMC.Geometry
public import QMC.MetalLimit
public import QMC.Reversal

@[expose] public section

/-! # Separation radii of metallic lattices

Here the ratio is normalized by multiplying by the square root of the
denominator. Geometric interpretations via `Geometry.separation_radius`
are valid at every index at least two.
-/

noncomputable section
namespace QMC.Metallic
open Filter Topology Geometry Analytic
variable {a : ℤ}

theorem repeated_digit (a : ℤ) (m : ℕ) :
    CF.p (List.replicate m a) = P a m ∧ CF.q (List.replicate m a) = Q a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, (CF.prepend ..).1, (CF.prepend ..).2,
      ih.1, ih.2, P_next, Q_next, add_comm]
    exact ⟨rfl,rfl⟩

theorem valid_grid (ha : 1 ≤ a) {m : ℕ} (hm : 2 ≤ m) :
    1 < (Q a m).toNat ∧ (P a m).toNat < (Q a m).toNat := by
  constructor
  · have := Q_growth ha m
    omega
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hp : 0 < P a n := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      exact Q_pos ha j
    rw [P_next, Q_next]
    have hq := Q_pos ha n
    have := mul_le_mul_of_nonneg_right ha hq.le
    omega

private theorem zsq (z : Point) : (normSq z : ℤ) = z.1^2 + z.2^2 := by
  simp [normSq,sq_abs]

private theorem R2_eq {N g R x y : ℤ} (hN : 0 ≤ N) (hg : 0 ≤ g)
    (hn : x ≠ 0 ∨ y ≠ 0) (hd : N ∣ x + g*y) (he : x^2 + y^2 = R)
    (hl : ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → N ∣ u + g*v → R ≤ u^2 + v^2) :
    (R2 N.toNat g.toNat : ℤ) = R := by
  obtain ⟨⟨z,hz,hz'⟩,hm⟩ := shortest_R2 N.toNat g.toNat
  rw [Int.toNat_of_nonneg hN, Int.toNat_of_nonneg hg] at hz hm
  refine le_antisymm ?_ ?_
  · have h := Int.ofNat_le.mpr (hm (x,y) ⟨hn,hd⟩)
    rw [zsq] at h
    exact h.trans_eq he
  · rw [← hz', zsq]
    exact hl z.1 z.2 hz.1 hz.2

theorem unit_sq (k : ℕ) : ((-1 : ℤ)^k)^2 = 1 := by
  rw [← sq_abs]
  simp [abs_pow]

theorem R2_even (ha : 1 ≤ a) (k : ℕ) :
    (R2 (Q a (2*k)).toNat (P a (2*k)).toNat : ℤ) = Q a (2*k) := by
  refine R2_eq (Q_pos ha _).le (P_nonneg ha _) (x := -((-1 : ℤ)^k * P a k))
    (Or.inr (Q_pos ha k).ne') ?_ ?_ ?_
  · refine ⟨P a k, ?_⟩
    rw [(doubling a k).1, (doubling a k).2]
    linear_combination P a k * cassini a k
  · rw [neg_sq, mul_pow, unit_sq, one_mul, (doubling a k).1, add_comm]
  · intro x y hn hd
    obtain ⟨s,t,rfl,rfl⟩ := even_coordinates a k x y hd
    have hst : 1 ≤ s^2 + t^2 := by
      by_cases hs : s = 0
      · have ht : t ≠ 0 := by intro ht; simp [hs,ht] at hn
        nlinarith [Int.one_le_abs ht, sq_abs t]
      · nlinarith [Int.one_le_abs hs, sq_abs s, sq_nonneg t]
    calc
      _ ≤ Q a (2*k) * (s^2+t^2) := le_mul_of_one_le_right (Q_pos ha _).le hst
      _ = _ := by
        rw [(doubling a k).1]
        linear_combination -(P a k)^2*(s^2+t^2)*unit_sq k

theorem R2_odd (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    (R2 (Q a (2*k+1)).toNat (P a (2*k+1)).toNat : ℤ) = 2*(Q a k)^2 := by
  refine R2_eq (Q_pos ha _).le (P_nonneg ha _) (x := -((-1 : ℤ)^k * Q a k))
    (Or.inr (Q_pos ha k).ne') ?_ ?_ ?_
  · refine ⟨P a k, ?_⟩
    rw [(doubling_odd a k).1, (doubling_odd a k).2]
    ring
  · rw [neg_sq, mul_pow, unit_sq, one_mul, two_mul]
  · intro x y hn hd
    have h := (shortest_odd ha hk).2 x y hn hd
    have h' := pow_le_pow_left₀ (by have := Q_pos ha k; omega) h 2
    nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

def sep (a : ℤ) (m : ℕ) := q2 (Q a m).toNat (P a m).toNat * √(Q a m : ℝ)

private theorem sep_eq (ha : 1 ≤ a) (m : ℕ) :
    sep a m = √((R2 (Q a m).toNat (P a m).toNat : ℤ) : ℝ) / (2 * √(Q a m : ℝ)) := by
  have hq : 0 < (Q a m : ℝ) := by exact_mod_cast Q_pos ha m
  unfold sep q2
  rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (Q_pos ha m).le,
      Int.cast_natCast]
  field_simp
  rw [Real.sq_sqrt hq.le]

theorem sep_even (ha : 1 ≤ a) (k : ℕ) : sep a (2*k) = 1/2 := by
  rw [sep_eq ha, R2_even ha]
  have hq : 0 < (Q a (2*k) : ℝ) := by exact_mod_cast Q_pos ha _
  field_simp

theorem sep_odd (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    sep a (2*k+1) = √2 * (Q a k : ℝ) / (2 * √(Q a (2*k+1) : ℝ)) := by
  rw [sep_eq ha, R2_odd ha hk]
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (by exact_mod_cast (Q_pos ha k).le)]

theorem sep_odd_limit (ha : 1 ≤ a) :
    Tendsto (fun k : ℕ => sep a (2*k+1)) atTop (𝓝 (√2 / (2*√(√((a:ℝ)^2+4))))) := by
  rw [show √2 / (2*√(√((a:ℝ)^2+4))) = √2/4 * (2 / √(√((a:ℝ)^2+4))) by ring]
  apply ((limit_odd ha).const_mul (√2/4)).congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [sep_odd ha hk]
  push_cast
  ring

theorem sep_limits (ha : 1 ≤ a) :
    liminf (sep a) atTop = √2 / (2*√(√((a:ℝ)^2+4))) ∧
    limsup (sep a) atTop = 1/2 ∧ ¬ ∃ L : ℝ, Tendsto (sep a) atTop (𝓝 L) := by
  have he : Tendsto (fun k : ℕ => sep a (2*k)) atTop (𝓝 (1/2)) := by
    simp only [sep_even ha]
    exact tendsto_const_nhds
  have ho := sep_odd_limit ha
  have h : √2 / (2*√(√((a:ℝ)^2+4))) < 1/2 := by
    have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
    have hd : 2 < √((a : ℝ)^2+4) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have h' := Real.sqrt_lt_sqrt (by norm_num) hd
    field_simp
    linarith
  exact ⟨liminf_of_parities he ho h.le, limsup_of_parities he ho h.le,
    no_limit_of_parities he ho h⟩

end QMC.Metallic
