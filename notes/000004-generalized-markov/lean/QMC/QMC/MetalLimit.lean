module

public import QMC.Metallic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# The two asymptotic constants for the normalized dual minimum

The calculation only needs Cassini's identity and growth of the denominators.
Write q = Q_k, p = P_k, s = a q + 2p and c = (-1)^k.
Then s² = (a²+4)q² - 4c and p s = Q_{2k} - c.
-/

open Filter Topology
namespace QMC.Metallic

variable {a : ℤ}

theorem Q_tendsto (ha : 1 ≤ a) :
    Tendsto (fun k : ℕ => (Q a k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro k
  exact_mod_cast Q_growth ha k

theorem even_index_atTop : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun k => by change k ≤ 2*k; omega) tendsto_id

theorem odd_index_atTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun k => by change k ≤ 2*k+1; omega) tendsto_id

private theorem sign_div_zero {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (hp : ∀ k, 0 < f k) :
    Tendsto (fun k : ℕ => (-1 : ℝ)^k / f k) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine (hf.const_div_atTop 1).congr ?_
  intro k
  simp [abs_div, abs_pow, abs_of_pos (hp k)]

theorem S_pos (ha : 1 ≤ a) (k : ℕ) : 0 < S a k := by
  have hp := P_nonneg ha k
  have hq := Q_pos ha k
  unfold S
  nlinarith

theorem S_sq (a : ℤ) (k : ℕ) :
    (S a k)^2 = (a^2+4) * (Q a k)^2 - 4 * (-1 : ℤ)^k := by
  unfold S
  linear_combination -4 * cassini a k

theorem limit_ratio (ha : 1 ≤ a) :
    Tendsto (fun k : ℕ => (S a k : ℝ) / (Q a k : ℝ)) atTop (𝓝 √((a : ℝ)^2+4)) := by
  have hq (k : ℕ) : 0 < (Q a k : ℝ) := by exact_mod_cast Q_pos ha k
  have ht : Tendsto (fun k : ℕ => (Q a k : ℝ)^2) atTop atTop := by
    simpa only [sq] using (Q_tendsto ha).atTop_mul_atTop₀ (Q_tendsto ha)
  have hz := sign_div_zero ht (fun k => pow_pos (hq k) 2)
  have h := ((hz.const_mul 4).const_sub ((a : ℝ)^2+4)).sqrt
  rw [mul_zero,sub_zero] at h
  refine h.congr ?_
  intro k
  have hq' := hq k
  have hs : 0 < (S a k : ℝ) := by exact_mod_cast S_pos ha k
  have hsq : (S a k : ℝ)^2 = ((a : ℝ)^2+4) * (Q a k : ℝ)^2 - 4 * (-1 : ℝ)^k := by
    exact_mod_cast S_sq a k
  rw [← Real.sqrt_sq (div_pos hs hq').le,div_pow,hsq]
  congr 1
  field_simp

private theorem even_identity {p q n s c : ℝ} (hq : 0 < q) (hp : 0 ≤ p)
    (hn : 0 < n) (hs : 0 < s) (he : n = q^2+p^2) (he' : p*s = n-c) :
    √(1 + 2*(1-c/n)/(s/q)) = (q+p)/√n := by
  have heq : 1-c/n = p*s/n := by
    rw [he']
    field_simp
  rw [heq, ← Real.sqrt_sq (add_nonneg hq.le hp), ← Real.sqrt_div (sq_nonneg _)]
  congr 1
  field_simp
  nlinarith

/-- Even index geometric limit. -/
theorem limit_even (ha : 1 ≤ a) :
    Tendsto (fun k : ℕ => ((Q a k + P a k : ℤ) : ℝ) / Real.sqrt (Q a (2*k) : ℝ))
      atTop (𝓝 (Real.sqrt (1 + 2 / Real.sqrt ((a : ℝ)^2+4)))) := by
  have hq (k : ℕ) : 0 < (Q a k : ℝ) := by exact_mod_cast Q_pos ha k
  have ht : Tendsto (fun k : ℕ => (Q a (2*k) : ℝ)) atTop atTop :=
    (Q_tendsto ha).comp even_index_atTop
  have hz := sign_div_zero ht (fun k => hq (2*k))
  have h := ((((hz.const_sub 1).const_mul 2).div (limit_ratio ha)
    (by positivity)).const_add 1).sqrt
  rw [sub_zero,mul_one] at h
  refine h.congr ?_
  intro k
  simp only [Pi.div_apply, Int.cast_add]
  refine even_identity (hq k) (by exact_mod_cast P_nonneg ha k) (hq (2*k))
    (by exact_mod_cast S_pos ha k) (by exact_mod_cast (doubling a k).1) ?_
  have h' := (doubling_odd a k).2
  rw [P_next] at h'
  exact_mod_cast (eq_sub_of_add_eq h'.symm)

/-- Odd index geometric limit. -/
theorem limit_odd (ha : 1 ≤ a) :
    Tendsto (fun k : ℕ => ((2 * Q a k : ℤ) : ℝ) / Real.sqrt (Q a (2*k+1) : ℝ))
      atTop (𝓝 (2 / Real.sqrt (Real.sqrt ((a : ℝ)^2+4)))) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div (limit_ratio ha).sqrt (by positivity)
  refine h.congr ?_
  intro k
  have hq : 0 < (Q a k : ℝ) := by exact_mod_cast Q_pos ha k
  have hs : 0 < (S a k : ℝ) := by exact_mod_cast S_pos ha k
  simp only [Pi.div_apply, (doubling_odd a k).1, Int.cast_mul, Int.cast_ofNat]
  rw [Real.sqrt_div hs.le, Real.sqrt_mul hq.le]
  field_simp
  nlinarith [Real.sq_sqrt hq.le]

/-- The odd geometric constant is strictly smaller. -/
theorem odd_lt_even (ha : 1 ≤ a) :
    2 / √(√((a : ℝ)^2+4)) < √(1 + 2 / √((a : ℝ)^2+4)) := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hd : 2 < √((a : ℝ)^2+4) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  apply Real.lt_sqrt_of_sq_lt
  rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  field_simp
  linarith

/-- Larger digits decrease both constants, even before dividing by two. -/
theorem both_decrease {b : ℤ} (ha : 1 ≤ a) (hab : a < b) :
    2 / √(√((b : ℝ)^2+4)) < 2 / √(√((a : ℝ)^2+4)) ∧
    √(1 + 2 / √((b : ℝ)^2+4)) < √(1 + 2 / √((a : ℝ)^2+4)) := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have h : √((a : ℝ)^2+4) < √((b : ℝ)^2+4) := Real.sqrt_lt_sqrt (by positivity)
    (by nlinarith)
  constructor
  · exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (Real.sqrt_lt_sqrt (by positivity) h)
  · exact Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right
      (div_lt_div_of_pos_left (by positivity) (by positivity) h) _)

theorem eventually_of_parities {p : ℕ → Prop}
    (he : ∀ᶠ k in atTop, p (2*k)) (ho : ∀ᶠ k in atTop, p (2*k+1)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and ho)
  refine eventually_atTop.mpr ⟨2*N, fun n hn => ?_⟩
  have h := hN (n/2) (by omega)
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h' | h'
  · exact h'.symm ▸ h.1
  · exact h'.symm ▸ h.2

section
variable {f : ℕ → ℝ} {e o : ℝ}
  (he : Tendsto (fun k : ℕ => f (2*k)) atTop (𝓝 e))
  (ho : Tendsto (fun k : ℕ => f (2*k+1)) atTop (𝓝 o))
  (hoe : o ≤ e)

include he ho hoe

private theorem eventual_lower {b : ℝ} (hb : b < o) :
    ∀ᶠ n in atTop, b ≤ f n :=
  eventually_of_parities ((tendsto_order.mp he).1 b (hb.trans_le hoe) |>.mono
    fun _ hx => hx.le) ((tendsto_order.mp ho).1 b hb |>.mono fun _ hx => hx.le)

private theorem eventual_upper {b : ℝ} (hb : e < b) :
    ∀ᶠ n in atTop, f n ≤ b :=
  eventually_of_parities ((tendsto_order.mp he).2 b hb |>.mono fun _ hx => hx.le)
    ((tendsto_order.mp ho).2 b (hoe.trans_lt hb) |>.mono fun _ hx => hx.le)

theorem liminf_of_parities : liminf f atTop = o := by
  have hub : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨e+1, eventually_map.mpr (eventual_upper he ho hoe (by linarith))⟩
  have hlb : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨o-1, eventually_map.mpr (eventual_lower he ho hoe (by linarith))⟩
  exact le_antisymm
    (liminf_le_of_le hlb fun _ hb => ge_of_tendsto ho (odd_index_atTop.eventually hb))
    (le_of_forall_lt_imp_le_of_dense fun _ hb =>
      le_liminf_of_le hub.isCoboundedUnder_ge (eventual_lower he ho hoe hb))

theorem limsup_of_parities : limsup f atTop = e := by
  have hub : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨e+1, eventually_map.mpr (eventual_upper he ho hoe (by linarith))⟩
  have hlb : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨o-1, eventually_map.mpr (eventual_lower he ho hoe (by linarith))⟩
  exact le_antisymm
    (le_of_forall_gt_imp_ge_of_dense fun _ hb =>
      limsup_le_of_le hlb.isCoboundedUnder_le (eventual_upper he ho hoe hb))
    (le_limsup_of_le hub fun _ hb => le_of_tendsto he (even_index_atTop.eventually hb))

end

theorem no_limit_of_parities {f : ℕ → ℝ} {e o : ℝ}
    (he : Tendsto (fun k : ℕ => f (2*k)) atTop (𝓝 e))
    (ho : Tendsto (fun k : ℕ => f (2*k+1)) atTop (𝓝 o))
    (hoe : o < e) : ¬∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L,h⟩
  have h1 := tendsto_nhds_unique he (h.comp even_index_atTop)
  have h2 := tendsto_nhds_unique ho (h.comp odd_index_atTop)
  exact hoe.ne (h2.trans h1.symm)

end QMC.Metallic
