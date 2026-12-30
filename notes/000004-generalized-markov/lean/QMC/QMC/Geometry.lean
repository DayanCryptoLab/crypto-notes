module

public import QMC.Analytic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Exact separation radius on the two-dimensional torus, expressed via
integer lifts of differences. No shortest-vector oracle is required. -/

noncomputable section
namespace QMC.Geometry
open QMC.Analytic Real

abbrev Point := ℤ × ℤ

def normSq (z : Point) := z.1.natAbs ^ 2 + z.2.natAbs ^ 2

def rotate (z : Point) : Point := (z.2,-z.1)

/-- Nontrivial lifts of grid-point differences, scaled by N. -/
def lift (N g : ℕ) (w : Point) : Prop :=
  ¬(N:ℤ) ∣ w.1 ∧ (N:ℤ) ∣ w.2 - g*w.1

variable {N g m : ℕ}

theorem lift_iff (hN : 1 < N) (w : Point) :
    lift N g w ↔ ∃ i j : ℕ, i < N ∧ j < N ∧ i ≠ j ∧
       ∃ a b : ℤ, w.1 = (i:ℤ) - j + N*a ∧ w.2 = (g:ℤ)*((i:ℤ)-j) + N*b := by
  have hn : (0:ℤ) < N := by omega
  constructor
  · rintro ⟨hw, c, hc⟩
    let r := w.1 % N
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hn.ne'
    have hrn : r < N := Int.emod_lt_of_pos _ hn
    have hr : r ≠ 0 := mt Int.dvd_iff_emod_eq_zero.mpr hw
    have hr' : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hx : w.1 = (r.toNat:ℤ) - (↑(0:ℕ):ℤ) + N * (w.1 / N) := by
      rw [hr', Nat.cast_zero, sub_zero]
      exact (Int.emod_add_mul_ediv ..).symm
    refine ⟨r.toNat,0, by omega, by omega, by omega, w.1 / N,
      c + (g:ℤ)*(w.1 / N), hx, ?_⟩
    linear_combination hc + (g:ℤ)*hx
  · rintro ⟨i,j,hi,hj,hij,a,b,hx,hy⟩
    constructor
    · intro hd
      rw [hx] at hd
      have h : (N:ℤ) ∣ (i:ℤ)-j := by
        simpa using dvd_sub hd (dvd_mul_right (N:ℤ) a)
      have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
    · rw [hx,hy]
      exact ⟨b - (g:ℤ)*a, by ring⟩

private theorem any_freq (N g : ℤ) : ∃ z, freq N g z := by
  refine ⟨(-g,1),Or.inr one_ne_zero,?_⟩
  simp

theorem minimum_exists (N g : ℤ) (L : Point → ℕ) :
    ∃ n, ∃ z, freq N g z ∧ L z = n := by
  obtain ⟨z,hz⟩ := any_freq N g
  exact ⟨L z,z,hz,rfl⟩

def minValue (N g : ℤ) (L : Point → ℕ) : ℕ := by
  classical
  exact Nat.find (minimum_exists N g L)

theorem minValue_spec (N g : ℤ) (L : Point → ℕ) :
    (∃ z, freq N g z ∧ L z = minValue N g L) ∧
    (∀ z, freq N g z → minValue N g L ≤ L z) := by
  classical
  exact ⟨Nat.find_spec (minimum_exists N g L),
    fun z hz => Nat.find_min' (minimum_exists N g L) ⟨z,hz,rfl⟩⟩

def M1 (N g : ℕ) := minValue N g len
def R2 (N g : ℕ) := minValue N g normSq
def q2 (N g : ℕ) : ℝ := √(R2 N g : ℝ) / (2*N)

theorem shortest_M1 (N g : ℕ) : shortest N g (M1 N g) :=
  minValue_spec N g len

theorem shortest_R2 (N g : ℕ) :
    (∃ z, freq N g z ∧ normSq z = R2 N g) ∧
    (∀ z, freq N g z → R2 N g ≤ normSq z) :=
  minValue_spec N g normSq

theorem rotation (hN : 1 < N) (hg : g < N) :
    (∃ w, lift N g w ∧ normSq w = R2 N g) ∧
    (∀ w, lift N g w → R2 N g ≤ normSq w) := by
  obtain ⟨⟨z,hz,hz'⟩,hmin⟩ := shortest_R2 N g
  have hu : R2 N g < N^2 := by
    have h' : freq N g (-(g:ℤ),1) := ⟨Or.inr one_ne_zero, by simp⟩
    apply (hmin _ h').trans_lt
    simp [normSq]
    nlinarith
  constructor
  · refine ⟨rotate z, ⟨?_, ?_⟩, by simpa [rotate, normSq, add_comm] using hz'⟩
    · change ¬(N:ℤ) ∣ z.2
      intro hd
      have ha : (N:ℤ) ∣ z.1 := by
        simpa using dvd_sub hz.2 (dvd_mul_of_dvd_right hd (g:ℤ))
      have hb : normSq z < N^2 := hz'.trans_lt hu
      unfold normSq at hb
      have x : z.1 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ha (by
        rw [Int.natAbs_natCast]
        by_contra! h
        nlinarith)
      have y : z.2 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
        rw [Int.natAbs_natCast]
        by_contra! h
        nlinarith)
      exact hz.1.elim (fun e => e x) (fun e => e y)
    · change (N:ℤ) ∣ -z.1 - g * z.2
      rw [← neg_add']
      exact dvd_neg.mpr hz.2
  · rintro w ⟨hw,hc⟩
    have hf : freq N g (rotate w) := by
      refine ⟨Or.inr ?_,?_⟩
      · change -w.1 ≠ 0
        intro h
        exact hw (by rw [neg_eq_zero.mp h]; simp)
      · change (N:ℤ) ∣ w.2 + g * -w.1
        rwa [mul_neg, ← sub_eq_add_neg]
    simpa [rotate, normSq, add_comm] using hmin _ hf

/-- q₂ really is half the shortest distance between distinct points:
the lift indexed by a,b includes all integer translates. -/
theorem separation_radius (hN : 1 < N) (hg : g < N) :
    IsLeast {d : ℝ | ∃ w, lift N g w ∧ d = √(normSq w : ℝ) / (2*N)} (q2 N g) := by
  obtain ⟨⟨w,hw,hx⟩,hl⟩ := rotation hN hg
  refine ⟨⟨w,hw,by rw [hx]; rfl⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hl z hz)) (by positivity)

theorem l1_l2 (z : Point) :
    normSq z ≤ (len z)^2 ∧ (len z)^2 ≤ 2 * normSq z ∧
    ((len z)^2 = 2 * normSq z ↔ z.1.natAbs = z.2.natAbs) := by
  unfold normSq len
  have H (a b : ℕ) : a^2+b^2 ≤ (a+b)^2 ∧ (a+b)^2 ≤ 2*(a^2+b^2) := by
    have hl : (a:ℤ)^2+(b:ℤ)^2 ≤ ((a:ℤ)+b)^2 := by
      nlinarith [Nat.cast_nonneg (α:=ℤ) a, Nat.cast_nonneg (α:=ℤ) b]
    have hu : ((a:ℤ)+b)^2 ≤ 2*((a:ℤ)^2+(b:ℤ)^2) := by
      nlinarith [sq_nonneg ((a:ℤ) - b)]
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  refine ⟨(H ..).1, (H ..).2, ?_⟩
  constructor
  · intro h
    have h' : ((↑z.1.natAbs:ℤ) + ↑z.2.natAbs)^2 =
        2 * ((↑z.1.natAbs:ℤ)^2 + (↑z.2.natAbs:ℤ)^2) := by exact_mod_cast h
    have : ((↑z.1.natAbs:ℤ) - ↑z.2.natAbs)^2 = 0 := by nlinarith
    exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  · intro h
    rw [h]
    ring

theorem squared_band (N g : ℕ) :
    R2 N g ≤ (M1 N g)^2 ∧ (M1 N g)^2 ≤ 2 * R2 N g := by
  obtain ⟨⟨x,hx,hx'⟩,hl⟩ := shortest_M1 N g
  obtain ⟨⟨y,hy,hy'⟩,hr⟩ := shortest_R2 N g
  constructor
  · rw [← hx']
    exact (hr x hx).trans (l1_l2 x).1
  · rw [← hy']
    exact (Nat.pow_le_pow_left (hl y hy) 2).trans (l1_l2 y).2.1

private theorem upper_eq_sq (N g : ℕ) :
    (M1 N g)^2 = 2 * R2 N g ↔
      ∃ z, freq N g z ∧ len z = M1 N g ∧ normSq z = R2 N g ∧ z.1.natAbs = z.2.natAbs := by
  constructor
  · intro he
    obtain ⟨x,hx,hx'⟩ := (shortest_R2 N g).1
    have hmin := (shortest_M1 N g).2 x hx
    have hu := (l1_l2 x).2.1
    rw [hx', ← he] at hu
    have hlen : len x = M1 N g := by nlinarith
    exact ⟨x,hx,hlen,hx',(l1_l2 x).2.2.mp (by rw [hlen,hx',he])⟩
  · rintro ⟨z,_,hl,hr,he⟩
    rw [← hl,← hr]
    exact (l1_l2 z).2.2.mpr he

private theorem sep_norm (hn : 0 < N) (g : ℕ) :
    2 * q2 N g * √(N:ℝ) = √(R2 N g : ℝ) / √(N:ℝ) := by
  have hs : (√(N:ℝ))^2 = N := Real.sq_sqrt (by positivity)
  have hp : 0 < √(N:ℝ) := by positivity
  unfold q2
  field_simp
  rw [hs]

theorem band (hn : 0 < N) (g : ℕ) :
    2 * q2 N g * √(N:ℝ) ≤ (M1 N g:ℝ) / √(N:ℝ) ∧
    (M1 N g:ℝ) / √(N:ℝ) ≤ 2*√2 * q2 N g * √(N:ℝ) := by
  obtain ⟨hl,hu⟩ := squared_band N g
  rw [sep_norm hn, show 2*√2 * q2 N g * √(N:ℝ) = √2 * (2 * q2 N g * √(N:ℝ)) by ring,
      sep_norm hn, ← mul_div_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hl⟩)
      (by positivity)
  · exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by exact_mod_cast hu)) (by positivity)

theorem upper_eq_iff (hn : 0 < N) (g : ℕ) :
    (M1 N g:ℝ) / √(N:ℝ) = 2*√2 * q2 N g * √(N:ℝ) ↔
      ∃ z, freq N g z ∧ len z = M1 N g ∧ normSq z = R2 N g ∧ z.1.natAbs = z.2.natAbs := by
  have hp : 0 < √(N:ℝ) := by positivity
  rw [show 2*√2 * q2 N g * √(N:ℝ) = √2 * (2 * q2 N g * √(N:ℝ)) by ring,
      sep_norm hn, ← mul_div_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      div_left_inj₀ hp.ne', ← upper_eq_sq]
  constructor
  · intro h
    have he := congrArg (fun x : ℝ => x^2) h
    simp only [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*R2 N g)] at he
    exact_mod_cast he
  · intro h
    have he : (M1 N g : ℝ)^2 = 2*R2 N g := by exact_mod_cast h
    rw [← he, Real.sqrt_sq (by positivity)]

end QMC.Geometry
