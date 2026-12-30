module

public import QMC.PeriodicCF

@[expose] public section

/-! Finite-set majorants for the Fourier expansion. Each statement below
bounds *every* finite subset, including arbitrary truncations. -/
noncomputable section

namespace QMC.Periodic

abbrev Point := ℤ × ℤ

def pterm (s : ℝ) (n : ℕ) : ℝ := 1 / (n : ℝ) ^ s
def Z (s : ℝ) : ℝ := ∑' n : ℕ, pterm s n

def powerSum (s : ℝ) (d : ℕ) (L : List ℕ) : ℝ :=
  (L.map (fun c => ((c+d:ℕ):ℝ)^s)).sum

def weight (s : ℝ) (k : ℤ) : ℝ := 1 / ((max 1 k.natAbs : ℕ):ℝ)^s

def mass (N g : ℕ) (s : ℝ) (z : Point) : ℝ :=
  if dual N g z ∧ z ≠ 0 then weight s z.1 * weight s z.2 else 0

def errorSq (N g : ℕ) (s : ℝ) : ℝ := ∑' z : Point, mass N g s z

def height (z : Point) : ℕ := max 1 z.1.natAbs * max 1 z.2.natAbs
def score (N : ℕ) (s : ℝ) (z : Point) : ℝ := ((N:ℝ) / height z) ^ s

def Major (N : ℕ) (s : ℝ) (P : Point → Prop) (C : ℝ) : Prop :=
  ∀ S : Finset Point, (∀ z ∈ S, P z) → ∑ z ∈ S, score N s z ≤ C

variable {N g u v a b : ℕ} {s : ℝ} {P Q : Point → Prop} {C D : ℝ}

theorem pterm_nonneg : 0 ≤ pterm s := by
  intro i
  simp only [Pi.zero_apply, pterm]
  positivity

theorem pterm_summable (hs : 1 < s) : Summable (pterm s) :=
  Real.summable_one_div_nat_rpow.mpr hs

theorem Z_nonneg : 0 ≤ Z s := tsum_nonneg (fun i => pterm_nonneg i)

theorem height_pos (z : Point) : 0 < height z := by
  unfold height
  positivity

theorem score_nonneg (N : ℕ) (s : ℝ) (z : Point) : 0 ≤ score N s z := by
  unfold score
  positivity

theorem mass_nonneg (N g : ℕ) (s : ℝ) : 0 ≤ mass N g s := by
  intro z
  simp only [Pi.zero_apply, mass, weight]
  split <;> positivity

theorem score_eq (N : ℕ) (s : ℝ) (z : Point) :
    score N s z = (N : ℝ)^s * (weight s z.1 * weight s z.2) := by
  unfold score weight height
  rw [Nat.cast_mul, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  rw [one_div_mul_one_div, mul_one_div]

theorem score_upper {A d : ℕ} {z : Point} (hs : 1 < s) (hd : 0 < d)
    (h : N*d ≤ A*height z) : score N s z ≤ (A:ℝ)^s * pterm s d := by
  have hh := height_pos z
  unfold score pterm
  rw [mul_one_div, ← Real.div_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- Partition the index set, without summability assumptions. -/
theorem Major.split (T : Point → Prop) (h : Major N s (fun z => P z ∧ T z) C)
    (h' : Major N s (fun z => P z ∧ ¬ T z) D) : Major N s P (C + D) := by
  classical
  intro S hS
  rw [← Finset.sum_filter_add_sum_filter_not S T]
  refine add_le_add (h _ ?_) (h' _ ?_)
  · intro z hz
    exact ⟨hS z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
  · intro z hz
    exact ⟨hS z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩

theorem Major.mono (h : Major N s P C) (hPQ : ∀ z, Q z → P z) :
    Major N s Q C := fun S hS => h S (fun z hz => hPQ z (hS z hz))

theorem Major.bySign (I : Point → ℤ)
    (h : ∀ d : Bool, Major N s (fun z => P z ∧ decide (0 < I z) = d) C) :
    Major N s P (2*C) := by
  rw [two_mul]
  apply Major.split (fun z => 0 < I z)
  · exact (h true).mono (fun z hz => ⟨hz.1, decide_eq_true hz.2⟩)
  · exact (h false).mono (fun z hz => ⟨hz.1, decide_eq_false hz.2⟩)

theorem Major.quadrants
    (h : ∀ d e : Bool, Major N s
      (fun z => P z ∧ decide (0 < z.1) = d ∧ decide (0 < z.2) = e) C) :
    Major N s P (4*C) := by
  rw [show 4*C = 2*(2*C) by ring]
  apply Major.bySign Prod.fst
  intro d
  apply Major.bySign Prod.snd
  intro e
  exact (h d e).mono (fun z hz => ⟨hz.1.1,hz.1.2,hz.2⟩)

/-- Majorize by any summable sequence via an injective bin assignment. -/
theorem Major.inject {α : Type} (f : α → ℝ) (hf : 0 ≤ f) (hfs : Summable f)
    (i : Point → α) (hC : 0 ≤ C) (hi : Set.InjOn i {z | P z})
    (bound : ∀ z, P z → score N s z ≤ C * f (i z)) :
    Major N s P (C * ∑' j, f j) := by
  classical
  intro S hS
  calc
    _ ≤ ∑ z ∈ S, C * f (i z) := Finset.sum_le_sum (fun z hz => bound z (hS z hz))
    _ = C * ∑ j ∈ S.image i, f j := by
      rw [Finset.sum_image (hi.mono (by exact fun z hz => hS z hz)), Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hfs.sum_le_tsum _ (fun j _ => hf j)) hC

theorem same_sign_diff {x y : ℤ} (hs : decide (0 < x) = decide (0 < y))
    {m : ℕ} (hm : x.natAbs < m) (hn : y.natAbs < m) : (x-y).natAbs < m := by
  have hh : 0 < x ↔ 0 < y := by simpa using hs
  omega

theorem same_bin {x y : ℤ} (hs : decide (0 < x) = decide (0 < y))
    (hv : 0 < v) (h : x.natAbs / v = y.natAbs / v) :
    (x-y).natAbs < v := by
  have hh : 0 < x ↔ 0 < y := by simpa using hs
  have h1 := Nat.div_mul_le_self x.natAbs v
  have h2 := Nat.div_mul_le_self y.natAbs v
  have h3 := Nat.lt_mul_div_succ x.natAbs hv
  have h4 := Nat.lt_mul_div_succ y.natAbs hv
  rw [h] at h1 h3
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm v] at h3 h4
  omega

/-- Each open quadrant in a Euclidean strip is charged to bins numbered
⌊|x|/v⌋ ≥ 1. Distinct points never share a bin. -/
theorem Frame.strip (h : Frame N g u v a b) (hv : 0 < v) (hs : 1 < s) :
    Major N s (fun z => dual N g z ∧ b ≤ z.2.natAbs ∧
      z.2.natAbs < a + u/v*b) (4 * (((u / v + 2 : ℕ):ℝ)^s * Z s)) := by
  have hb := h.pos
  apply Major.quadrants
  intro d e
  refine Major.inject (pterm s) pterm_nonneg (pterm_summable hs)
    (fun z => z.1.natAbs / v) (by positivity) ?_ ?_
  · intro z hz w hw eq
    obtain ⟨⟨hz, _, hzy⟩, hx, hy⟩ := hz
    obtain ⟨⟨hw, _, hwy⟩, hx', hy'⟩ := hw
    by_contra hn
    have hxlt := same_bin (hx.trans hx'.symm) hv eq
    have hylt := same_sign_diff (hy.trans hy'.symm) hzy hwy
    have hgap := h.gap hv (dual_sub hz hw) (sub_ne_zero.mpr hn) hylt
    exact (not_lt_of_ge hgap) hxlt
  · rintro z ⟨⟨hz, hy, hy'⟩,_,_⟩
    have hn : z ≠ 0 := by intro he; subst z; simp at hy; omega
    have hvx := h.gap hv hz hn hy'
    have hd : 1 ≤ z.1.natAbs / v := (Nat.le_div_iff_mul_le hv).mpr (by simpa using hvx)
    apply score_upper hs hd
    have hx : z.1.natAbs / v * v ≤ max 1 z.1.natAbs :=
      le_trans (Nat.div_mul_le_self _ _) (le_max_right _ _)
    have hb' : b ≤ max 1 z.2.natAbs := le_trans hy (le_max_right _ _)
    calc
      _ ≤ v * b * (u/v+2) * (z.1.natAbs / v) :=
          Nat.mul_le_mul_right _ (h.limits hv).2
      _ = (u/v+2) * ((z.1.natAbs / v * v) * b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hb')

end QMC.Periodic
