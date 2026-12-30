module

public import QMC.Analytic
public import QMC.MetalLimit

@[expose] public section

/-! # The limits concern the error, not its square. -/
noncomputable section
namespace QMC.Metallic
open Real Filter Topology Analytic

theorem Shortest.nat {N g L : ℤ} (h : Shortest N g L) :
    shortest N g L.toNat := by
  obtain ⟨⟨x,y,hz,hc,he⟩,lo⟩ := h
  have hL : 0 ≤ L := he ▸ add_nonneg (abs_nonneg x) (abs_nonneg y)
  refine ⟨⟨(x,y), ⟨hz,hc⟩, ?_⟩, ?_⟩
  · rw [← Int.natCast_inj, len, Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs, Int.toNat_of_nonneg hL]
    exact he
  · rintro ⟨i,j⟩ ⟨hi,hj⟩
    have := lo i j hi hj
    rw [← Int.ofNat_le, len, Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs, Int.toNat_of_nonneg hL]
    exact this

def exponent (a : ℤ) (q : ℝ) (m : ℕ) := rate (Q a m) (P a m) q

def evenRate (a : ℤ) := √(1 + 2 / √((a : ℝ)^2 + 4)) / 2
def oddRate (a : ℤ) := 1 / √(√((a : ℝ)^2 + 4))

variable {a b : ℤ} {q : ℝ}

theorem even_limit (ha : 1 ≤ a) (hq : 0 < q) (h' : q < 1) :
    Tendsto (fun k : ℕ => exponent a q (2*k)) atTop (𝓝 (evenRate a)) := by
  have h (k : ℕ) : 0 ≤ Q a k + P a k := add_nonneg (Q_pos ha _).le (P_nonneg ha _)
  apply rate_limit (m := fun k => (Q a k + P a k).toNat) hq h'
    ((Q_tendsto ha).comp even_index_atTop)
    (Eventually.of_forall fun k => (shortest_even ha k).nat)
  refine (limit_even ha).congr ?_
  intro k
  rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (h k)]

theorem odd_limit (ha : 1 ≤ a) (hq : 0 < q) (h' : q < 1) :
    Tendsto (fun k : ℕ => exponent a q (2*k+1)) atTop (𝓝 (oddRate a)) := by
  rw [oddRate, show 1 / √(√((a : ℝ)^2+4)) = 2 / √(√((a : ℝ)^2+4)) / 2 by ring]
  have h (k : ℕ) : 0 ≤ 2 * Q a k := mul_nonneg (by decide) (Q_pos ha _).le
  apply rate_limit (m := fun k => (2 * Q a k).toNat) hq h'
    ((Q_tendsto ha).comp odd_index_atTop)
    ((eventually_ge_atTop 1).mono fun _ hk => (shortest_odd ha hk).nat)
  refine (limit_odd ha).congr ?_
  intro k
  rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (h k)]

theorem parity_gap (ha : 1 ≤ a) : oddRate a < evenRate a := by
  unfold oddRate evenRate
  rw [show 1 / √(√((a : ℝ)^2+4)) = 2 / √(√((a : ℝ)^2+4)) / 2 by ring]
  exact div_lt_div_of_pos_right (odd_lt_even ha) (by norm_num)

theorem exponent_limits (ha : 1 ≤ a) (hq : 0 < q) (h' : q < 1) :
    liminf (exponent a q) atTop = oddRate a ∧
    limsup (exponent a q) atTop = evenRate a ∧
    ¬ ∃ L : ℝ, Tendsto (exponent a q) atTop (𝓝 L) := by
  have e := even_limit ha hq h'
  have o := odd_limit ha hq h'
  have h := parity_gap ha
  exact ⟨liminf_of_parities e o h.le, limsup_of_parities e o h.le,
    no_limit_of_parities e o h⟩

theorem monotone_rates (ha : 1 ≤ a) (hab : a < b) :
    oddRate b < oddRate a ∧ evenRate b < evenRate a := by
  obtain ⟨h₁,h₂⟩ := both_decrease ha hab
  unfold oddRate evenRate
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

theorem golden_faster (hq : 0 < q) (h' : q < 1) :
    liminf (exponent 2 q) atTop < liminf (exponent 1 q) atTop ∧
    limsup (exponent 2 q) atTop < limsup (exponent 1 q) atTop := by
  have g := exponent_limits (a := 1) (by decide) hq h'
  have s := exponent_limits (a := 2) (by decide) hq h'
  rw [s.1,g.1,s.2.1,g.2.1]
  exact monotone_rates (by decide) (by decide)

end QMC.Metallic
