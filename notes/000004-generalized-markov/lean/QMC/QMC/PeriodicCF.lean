module

public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Euclidean algorithm for a rank-one dual lattice. The gap estimate is proved
by integral coordinates in the basis of consecutive Euclidean vectors. -/

namespace QMC.Periodic

/-- The canonical partial quotients of g/N after the initial zero. -/
def digits (N g : ℕ) : List ℕ :=
  if _hg : g = 0 then [] else N / g :: digits g (N % g)
termination_by g
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hg)

/-- Rank-one dual congruence, including the origin. -/
def dual (N g : ℕ) (z : ℤ × ℤ) : Prop := (N : ℤ) ∣ z.1 + (g : ℤ) * z.2

instance (N g : ℕ) (z : ℤ × ℤ) : Decidable (dual N g z) :=
  inferInstanceAs (Decidable ((N : ℤ) ∣ z.1 + (g : ℤ) * z.2))

variable {N g u v a b : ℕ}

theorem dual_neg {z : ℤ × ℤ} (hz : dual N g z) : dual N g (-z) := by
  unfold dual at *
  simp only [Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add]
  exact dvd_neg.mpr hz

theorem dual_sub {z w : ℤ × ℤ} (hz : dual N g z) (hw : dual N g w) :
    dual N g (z - w) := by
  unfold dual at *
  simp only [Prod.fst_sub, Prod.snd_sub, mul_sub]
  rw [show z.1 - w.1 + ((g : ℤ) * z.2 - g * w.2) =
      z.1 + g * z.2 - (w.1 + g * w.2) by ring] ; exact dvd_sub hz hw

/-- Consecutive remainders u,v and corresponding convergent denominators a,b.
The horizontal orientation flips at every step. -/
structure Frame (N g u v a b : ℕ) : Prop where
  pos : 0 < b
  den : a ≤ b
  rem : v ≤ u
  det : N = u*b + v*a
  orient : ∃ e : ℤ, e.natAbs = 1 ∧ dual N g (e*u, a) ∧ dual N g (-e*v, b)

theorem init (hg : g ≤ N) : Frame N g N g 0 1 := by
  refine ⟨by decide, by decide, hg, by simp, 1, by decide, ?_, ?_⟩ <;> simp [dual]

theorem Frame.step (h : Frame N g u v a b) (hv : 0 < v) :
    Frame N g v (u % v) b (a + (u/v)*b) := by
  have hc : 1 ≤ u/v := (Nat.le_div_iff_mul_le hv).mpr (by simpa using h.rem)
  have hd : b ≤ a + (u/v)*b := by
    have := Nat.mul_le_mul_right b hc
    omega
  refine ⟨lt_of_lt_of_le h.pos hd, hd, (Nat.mod_lt _ hv).le, ?_, ?_⟩
  · rw [h.det]
    linear_combination (b : ℕ) * (Nat.mod_add_div u v).symm
  · obtain ⟨e, he, h1, h2⟩ := h.orient
    refine ⟨-e, by simpa using he, h2, ?_⟩
    unfold dual at *
    simp only [Nat.cast_add, Nat.cast_mul, neg_neg] at *
    have hm : (↑(u%v) : ℤ) + (v : ℤ) * ↑(u/v) = u := by exact_mod_cast Nat.mod_add_div u v
    have h3 := dvd_add h1 (dvd_mul_of_dvd_right h2 (↑(u/v) : ℤ))
    conv at h3 => rhs; lhs; lhs; rhs; rw [← hm]
    convert h3 using 1
    ring

/-- The last denominator is N for a reduced fraction. -/
theorem Frame.terminal (h : Frame N g u 0 a b) (hcop : u.Coprime 0) : b = N := by
  have hu := (Nat.coprime_zero_right u).mp hcop
  simpa [hu] using h.det.symm

theorem Frame.limits (h : Frame N g u v a b) (hv : 0 < v) :
    v * b * (u / v) ≤ N ∧ N ≤ v * b * (u / v + 2) := by
  have h1 := Nat.div_mul_le_self u v
  have h2 := Nat.mod_lt u hv
  have h3 := Nat.mod_add_div u v
  have h4 := Nat.mul_le_mul_left v h.den
  rw [h.det]
  constructor
  · nlinarith [Nat.mul_le_mul_right b h1]
  · have h5 : u ≤ v*(u/v) + v := by omega
    nlinarith [Nat.mul_le_mul_right b h5]

theorem det_dvd {z w : ℤ × ℤ} (hz : dual N g z) (hw : dual N g w) :
    (N : ℤ) ∣ z.1 * w.2 - w.1 * z.2 := by
  have hd := dvd_sub (dvd_mul_of_dvd_left hz w.2) (dvd_mul_of_dvd_left hw z.2)
  unfold dual at hz hw
  convert hd using 1
  ring

theorem Frame.coords (h : Frame N g u v a b) (hN : 0 < N)
    {z : ℤ × ℤ} (hz : dual N g z) :
    ∃ r t : ℤ, z.1.natAbs = (r*u - t*v).natAbs ∧ z.2 = r*a + t*b := by
  obtain ⟨e, he, h1, h2⟩ := h.orient
  have he' : e * e = 1 := by
    have : e = 1 ∨ e = -1 := by omega
    rcases this with h' | h' <;> rw [h'] <;> decide
  have hd : (N : ℤ) = (u : ℤ) * b + (v : ℤ) * a := by exact_mod_cast h.det
  have hd' : (N : ℤ) ≠ 0 := by omega
  have d1 : (N : ℤ) ∣ e*z.1*b + (v : ℤ)*z.2 := by
    have h' := dvd_mul_of_dvd_right (det_dvd hz h2) e
    convert h' using 1
    linear_combination -(v : ℤ)*z.2*he'
  have d2 : (N : ℤ) ∣ (u : ℤ)*z.2 - e*z.1*a := by
    have h' := dvd_mul_of_dvd_right (det_dvd h1 hz) e
    convert h' using 1
    linear_combination -(u : ℤ)*z.2*he'
  obtain ⟨r, hr⟩ := d1
  obtain ⟨t, ht⟩ := d2
  refine ⟨r,t,?_,?_⟩
  · have hx : e * z.1 = r*u-t*v := by
      apply mul_left_cancel₀ hd'
      linear_combination (u:ℤ) * hr - (v:ℤ)*ht + e*z.1*hd
    rw [← hx, Int.natAbs_mul, he, one_mul]
  · apply mul_left_cancel₀ hd'
    linear_combination (a:ℤ)*hr + (b:ℤ)*ht + z.2*hd

private theorem first_gap {u v a b c : ℤ} (ha : 0 ≤ a) (hb : 0 < b)
    (hv : 0 < v) (hc : 0 ≤ c) (hu : c * v ≤ u) (r t : ℤ)
    (hy : 0 < r*a + t*b)
    (hsmall : r*a + t*b < a + c*b) :
    v ≤ |r*u - t*v| := by
  have hu' : 0 ≤ u := by nlinarith
  rcases le_or_gt r 0 with hr | hr
  · have ht : 1 ≤ t := by
      by_contra! ht
      have : t ≤ 0 := by omega
      nlinarith
    exact le_trans (by nlinarith : v ≤ -(r*u - t*v)) (neg_le_abs _)
  · have hr' : 1 ≤ r := hr
    have ht : t < c := by
      by_contra! ht
      nlinarith
    have : t+1 ≤ c := ht
    exact le_trans (by nlinarith : v ≤ r*u - t*v) (le_abs_self _)

/-- Best approximation in a whole strip; the y=0 case is included. -/
theorem Frame.gap (h : Frame N g u v a b) (hv : 0 < v)
    {z : ℤ × ℤ} (hz : dual N g z) (hn : z ≠ 0)
    (hy : z.2.natAbs < a + (u / v) * b) :
    v ≤ z.1.natAbs := by
  have hvN : v ≤ N := by
    have : u ≤ u*b := Nat.le_mul_of_pos_right u h.pos
    have := h.det
    have := h.rem
    omega
  have hN : 0 < N := by omega
  by_cases hy0 : z.2 = 0
  · have hx : (N : ℤ) ∣ z.1 := by simpa [dual, hy0] using hz
    by_contra! ht
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hx (by omega)
    exact hn (Prod.ext he hy0)
  have hu : (↑(u/v) : ℤ) * v ≤ (u:ℤ) := by exact_mod_cast Nat.div_mul_le_self u v
  have H : ∀ w : ℤ × ℤ, dual N g w → 0 < w.2 →
      w.2 < a + (↑(u/v) : ℤ)*b → v ≤ w.1.natAbs := by
    intro w hw hpos hlt
    obtain ⟨r,t,hx,hy'⟩ := h.coords hN hw
    rw [hy'] at hpos hlt
    rw [hx]
    have := first_gap (Int.natCast_nonneg a) (by exact_mod_cast h.pos : (0:ℤ) < b)
      (by omega : (0:ℤ) < v) (Int.natCast_nonneg (u/v)) hu r t hpos hlt
    rw [← Int.natCast_natAbs] at this; exact_mod_cast this
  have hi : (↑z.2.natAbs : ℤ) < a + (↑(u/v) : ℤ)*b := by exact_mod_cast hy
  rcases lt_or_gt_of_ne hy0 with hz' | hz'
  · simpa using H (-z) (dual_neg hz) (by simp [hz']) (by simp only [Prod.snd_neg]; omega)
  · exact H z hz hz' (by omega)

end QMC.Periodic
