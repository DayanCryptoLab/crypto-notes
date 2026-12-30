module

public import QMC.Periodic

@[expose] public section

/-! Logarithmic order, and comparison to the alternative product weights
used in the manuscript's original equation (13). -/

noncomputable section

namespace QMC.Periodic

variable {N g M u v : ℕ} {s : ℝ}

theorem log_lower (hu : 0 < u) (hv : v ≤ u) (hc : u.Coprime v) (hs : 1 < s) :
    Real.log u ≤ powerSum s 0 (digits u v) := by
  induction v using Nat.strong_induction_on generalizing u with
  | ind v ih =>
    by_cases hv0 : v = 0
    · subst v
      rw [digits, dite_eq_left rfl, (Nat.coprime_zero_right _).mp hc]
      simp [powerSum]
    have hp := Nat.pos_of_ne_zero hv0
    have hlt := Nat.mod_lt u hp
    have hq : 1 ≤ u/v := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
    have hq' : 1 ≤ (↑(u/v) : ℝ) := by exact_mod_cast hq
    have hln : Real.log ((↑(u/v) : ℝ) + 1) ≤ (↑(u/v) : ℝ)^s := by
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans
        (by simpa using Real.self_le_rpow_of_one_le hq' hs.le)
    have ih' := ih (u%v) hlt hp hlt.le (coprime_step hc)
    rw [digits, dite_eq_right hv0, show powerSum s 0 (u/v :: digits v (u%v)) =
       (↑(u/v) : ℝ)^s + powerSum s 0 (digits v (u%v)) by simp [powerSum]]
    have hu' : (u:ℝ) ≤ ((↑(u/v) : ℝ) + 1)*v := by
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ u hp).le
    apply (Real.log_le_log (by positivity) hu').trans
    rw [Real.log_mul (by positivity) (by positivity)]
    exact add_le_add hln ih'

/-- Potential (2u+v)/2 decreases by a factor of at least 3/2. -/
theorem length_le (hu : 0 < u) (hv : v ≤ u) (hc : u.Coprime v) :
    ((digits u v).length:ℝ) * Real.log (3/2) ≤ Real.log ((2 * (u:ℝ)+v)/2) := by
  induction v using Nat.strong_induction_on generalizing u with
  | ind v ih =>
    by_cases hv0 : v = 0
    · subst v
      rw [digits, dite_eq_left rfl, (Nat.coprime_zero_right _).mp hc]
      simp
    have hp := Nat.pos_of_ne_zero hv0
    have hlt := Nat.mod_lt u hp
    have hq : 1 ≤ u/v := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
    have hrem : v + (u%v) ≤ u := by
      have h1 := Nat.mul_le_mul_left v hq
      have h2 := Nat.mod_add_div u v
      omega
    have hrem' : (v:ℝ) + ↑(u%v) ≤ u := by exact_mod_cast hrem
    have hpot : 3/2 * ((2 * (v:ℝ)+↑(u%v))/2) ≤ (2 * (u:ℝ)+v)/2 := by
      linarith [Nat.cast_nonneg (α:=ℝ) (u%v)]
    have hl := Real.log_le_log (by positivity) hpot
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    have ih' := ih (u%v) hlt hp hlt.le (coprime_step hc)
    rw [digits, dite_eq_right hv0, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem length_bound (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) :
    ((digits N g).length:ℝ) ≤ 1 + Real.log N / Real.log (3/2) := by
  have hN := hg.trans hgN
  have h := length_le hN hgN.le hc
  have h' : (2*(N:ℝ) + g)/2 ≤ 3/2 * (N:ℝ) := by
    have : (g:ℝ) < N := by exact_mod_cast hgN
    linarith
  have hl := h.trans (Real.log_le_log (by positivity) h')
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  rw [← sub_le_iff_le_add', le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem digits_upper {L : List ℕ} (hM : ∀ c ∈ L, c ≤ M) (hs : 1 < s) :
    powerSum s 2 L ≤ ((M:ℝ)+2)^s * L.length := by
  induction L with
  | nil => simp [powerSum]
  | cons c L ih =>
    have h1 : (c:ℝ) ≤ M := by exact_mod_cast hM c (List.mem_cons_self ..)
    have h2 := Real.rpow_le_rpow (show (0:ℝ) ≤ c + 2 by positivity)
      (show (c:ℝ)+2 ≤ M+2 by linarith) (show 0 ≤ s by linarith)
    have h3 := ih (fun k hk => hM k (List.mem_cons_of_mem c hk))
    rw [show powerSum s 2 (c :: L) = ((c:ℝ)+2)^s + powerSum s 2 L by simp [powerSum],
        List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Universal lower bound. -/
theorem log_bound_lower (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) (hs : 1 < s) :
    2 * Real.log N ≤ (N : ℝ)^s * errorSq N g s := by
  exact (mul_le_mul_of_nonneg_left (log_lower (hg.trans hgN) hgN.le hc hs)
    (by norm_num : (0:ℝ) ≤ 2)).trans (bounds hg hgN hc hs).1

/-- Upper bound with no additive term hidden in the constant. -/
theorem log_bound_upper (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) (hs : 1 < s)
    (hM : ∀ c ∈ digits N g, c ≤ M) :
    (N : ℝ)^s * errorSq N g s ≤ 4 * Z s * (1 + Z s +
      ((M:ℝ)+2)^s * (1 + Real.log N / Real.log (3/2))) := by
  have hp := (digits_upper hM hs).trans
    (mul_le_mul_of_nonneg_left (length_bound hg hgN hc) (by positivity))
  exact (bounds hg hgN hc hs).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hp _) (mul_nonneg (by norm_num) Z_nonneg))

/-- Alternative weights, distinct from those of the periodic kernel. -/
def altWeight (s : ℝ) (k : ℤ) : ℝ := 1 / (1 + (k.natAbs:ℝ)^s)

def altMass (N g : ℕ) (s : ℝ) (z : Point) : ℝ :=
  if dual N g z ∧ z ≠ 0 then altWeight s z.1 * altWeight s z.2 else 0

def altErrorSq (N g : ℕ) (s : ℝ) : ℝ := ∑' z : Point, altMass N g s z

theorem compare_weight (hs : 1 < s) (k : ℤ) :
    altWeight s k ≤ weight s k ∧ weight s k ≤ 2 * altWeight s k := by
  by_cases hk : k = 0
  · subst k
    simp [altWeight, weight, Real.zero_rpow (by linarith : s ≠ 0)]
  have hp : 1 ≤ k.natAbs := by omega
  have h1 := Real.one_le_rpow (show (1:ℝ) ≤ k.natAbs by exact_mod_cast hp)
    (show 0 ≤ s by linarith)
  unfold altWeight weight
  rw [max_eq_right hp]
  have h0 : 0 < (k.natAbs:ℝ)^s := by linarith
  constructor
  · exact one_div_le_one_div_of_le h0 (by linarith)
  · rw [mul_one_div, div_le_div_iff₀ h0 (by positivity)]
    linarith

theorem compare_mass (hs : 1 < s) (z : Point) :
    0 ≤ altMass N g s z ∧ altMass N g s z ≤ mass N g s z ∧
      mass N g s z ≤ 4 * altMass N g s z := by
  unfold altMass mass
  split
  · obtain ⟨hl,hu⟩ := compare_weight hs z.1
    obtain ⟨hl',hu'⟩ := compare_weight hs z.2
    have h0 : 0 ≤ altWeight s z.1 := by unfold altWeight; positivity
    have h0' : 0 ≤ altWeight s z.2 := by unfold altWeight; positivity
    refine ⟨mul_nonneg h0 h0', mul_le_mul hl hl' h0' (h0.trans hl), ?_⟩
    apply (mul_le_mul hu hu' (h0'.trans hl') (by positivity)).trans
    exact le_of_eq (by ring)
  · simp

theorem compare_errors (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) (hs : 1 < s) :
    Summable (altMass N g s) ∧ altErrorSq N g s ≤ errorSq N g s ∧
      errorSq N g s ≤ 4 * altErrorSq N g s := by
  have h := summable_mass hg hgN hc hs
  have ha := h.of_nonneg_of_le (fun z => (compare_mass (N:=N) (g:=g) hs z).1)
    (fun z => (compare_mass hs z).2.1)
  refine ⟨ha, ha.tsum_le_tsum (fun z => (compare_mass hs z).2.1) h, ?_⟩
  unfold altErrorSq
  rw [← tsum_mul_left]
  exact h.tsum_le_tsum (fun z => (compare_mass hs z).2.2) (ha.mul_left _)

theorem alt_bounds (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g) (hs : 1 < s) :
    1/2 * powerSum s 0 (digits N g) ≤ (N : ℝ)^s * altErrorSq N g s ∧
    (N : ℝ)^s * altErrorSq N g s ≤ 4 * Z s * (1 + Z s + powerSum s 2 (digits N g)) := by
  obtain ⟨_, hl, hu⟩ := compare_errors hg hgN hc hs
  obtain ⟨hl',hu'⟩ := bounds hg hgN hc hs
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ (N:ℝ)^s)]
  · exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hu'

end QMC.Periodic
