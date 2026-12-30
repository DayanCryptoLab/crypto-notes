module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Exact covering by triangles of a reduced planar basis

The Gram coefficients are real. Both the upper bound by triangular
interpolation and the lower bound at the circumcenter are proved in
the coordinates of the given basis.
-/

noncomputable section
namespace QMC.Covering

def form (A B C x y : ℝ) := A*x^2 + 2*B*x*y + C*y^2

def circumSq (A B C : ℝ) := A*C*(A+C-2*B)/(4*(A*C-B^2))

def Covers (A B C R : ℝ) : Prop :=
  ∀ x y : ℝ, ∃ m n : ℤ, form A B C (x-m) (y-n) ≤ R

structure Reduced (A B C : ℝ) : Prop where
  pos : 0 < A
  nn : 0 ≤ B
  small : 2*B ≤ A
  order : A ≤ C

variable {A B C : ℝ}

theorem Reduced.det_pos (h : Reduced A B C) : 0 < A*C-B^2 := by
  obtain ⟨hA,hB,hAB,hAC⟩ := h
  nlinarith

theorem Reduced.form_nn (h : Reduced A B C) (x y : ℝ) : 0 ≤ form A B C x y := by
  obtain ⟨hA,hB,hAB,hAC⟩ := h
  rw [form, show A*x^2+2*B*x*y+C*y^2 =
    (A-B)*x^2+(C-B)*y^2+B*(x+y)^2 by ring]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _))) (mul_nonneg hB (sq_nonneg _))

private theorem integer_gap (m : ℤ) : 0 ≤ (m:ℝ)*((m:ℝ)-1) := by
  rcases (show m ≤ 0 ∨ 1 ≤ m by omega) with h | h
  · have : (m:ℝ) ≤ 0 := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos this (by linarith)
  · have : 1 ≤ (m:ℝ) := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

private theorem offset (h : Reduced A B C) (m n : ℤ) :
    A*m+C*n ≤ form A B C m n := by
  obtain ⟨hA,hB,hAB,hAC⟩ := h
  have h1 := mul_nonneg (show 0 ≤ A-B by linarith) (integer_gap m)
  have h2 := mul_nonneg (show 0 ≤ C-B by linarith) (integer_gap n)
  have h3 := mul_nonneg hB (integer_gap (m+n))
  push_cast at h3
  unfold form
  linarith

private theorem center (h : Reduced A B C) :
    ∃ X Y : ℝ, 2*(A*X+B*Y) = A ∧ 2*(B*X+C*Y) = C ∧
      form A B C X Y = circumSq A B C := by
  have hh := h.det_pos
  refine ⟨C*(A-B)/(2*(A*C-B^2)), A*(C-B)/(2*(A*C-B^2)), ?_, ?_, ?_⟩
  · field_simp
    ring
  · have hh' : 0 < C*A-B^2 := by rwa [mul_comm C]
    field_simp
    ring
  · unfold form circumSq
    field_simp
    ring

theorem hole (h : Reduced A B C) :
    ∃ X Y : ℝ, ∀ m n : ℤ, circumSq A B C ≤ form A B C (X-m) (Y-n) := by
  obtain ⟨X,Y,hX,hY,hF⟩ := center h
  refine ⟨X,Y,fun m n => ?_⟩
  have hm := offset h m n
  unfold form at hF hm ⊢
  linear_combination -hF + hm + (m:ℝ)*hX + (n:ℝ)*hY

private theorem triangle (h : Reduced A B C) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    form A B C x y ≤ circumSq A B C ∨
    form A B C (x-1) y ≤ circumSq A B C ∨
    form A B C x (y-1) ≤ circumSq A B C := by
  obtain ⟨X,Y,hX,hY,hF⟩ := center h
  have hb : (1-x-y)*form A B C x y + x*form A B C (x-1) y + y*form A B C x (y-1)
      ≤ circumSq A B C := by
    have hn := h.form_nn (x-X) (y-Y)
    unfold form at hn hF ⊢
    linear_combination hn + hF - x*hX - y*hY
  by_contra! H
  obtain ⟨h1,h2,h3⟩ := H
  have h1' := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1-x-y by linarith)
  have h2' := mul_le_mul_of_nonneg_left h2.le hx
  have h3' := mul_le_mul_of_nonneg_left h3.le hy
  rcases hx.eq_or_lt with h0 | hx'
  · rcases hy.eq_or_lt with h0' | hy'
    · subst x y
      simpa using (not_lt_of_ge (by simpa using hb : form A B C 0 0 ≤ circumSq A B C) h1)
    · linarith [mul_lt_mul_of_pos_left h3 hy']
  · linarith [mul_lt_mul_of_pos_left h2 hx']

private theorem reflect (A B C x y : ℝ) :
    form A B C (-x) (-y) = form A B C x y := by unfold form; ring

theorem covering_bound (h : Reduced A B C) : Covers A B C (circumSq A B C) := by
  intro x y
  let u := x - ⌊x⌋
  let v := y - ⌊y⌋
  have hu : 0 ≤ u := Int.fract_nonneg x
  have hv : 0 ≤ v := Int.fract_nonneg y
  have hu' : u < 1 := Int.fract_lt_one x
  have hv' : v < 1 := Int.fract_lt_one y
  have ex : x - (↑(⌊x⌋+1 : ℤ) : ℝ) = u-1 := by dsimp only [u]; push_cast; ring
  have ey : y - (↑(⌊y⌋+1 : ℤ) : ℝ) = v-1 := by dsimp only [v]; push_cast; ring
  rcases le_total (u+v) 1 with hs | hs
  · rcases triangle h hu hv hs with h0 | h1 | h2
    · exact ⟨⌊x⌋,⌊y⌋,h0⟩
    · exact ⟨⌊x⌋+1,⌊y⌋,by rw [ex]; exact h1⟩
    · exact ⟨⌊x⌋,⌊y⌋+1,by rw [ey]; exact h2⟩
  · have ht := triangle h (x := -(u-1)) (y := -(v-1))
      (by linarith) (by linarith) (by linarith)
    rw [show -(u-1)-1 = -u by ring, show -(v-1)-1 = -v by ring,
      reflect, reflect, reflect] at ht
    rcases ht with h0 | h1 | h2
    · exact ⟨⌊x⌋+1,⌊y⌋+1,by rw [ex,ey]; exact h0⟩
    · exact ⟨⌊x⌋,⌊y⌋+1,by rw [ey]; exact h1⟩
    · exact ⟨⌊x⌋+1,⌊y⌋,by rw [ex]; exact h2⟩

theorem circumcenter (h : Reduced A B C) :
    IsLeast {r | Covers A B C r} (circumSq A B C) := by
  obtain ⟨X,Y,hxy⟩ := hole h
  refine ⟨covering_bound h, ?_⟩
  intro r hr
  obtain ⟨m,n,h'⟩ := hr X Y
  exact (hxy m n).trans h'

theorem shortest (h : Reduced A B C) {m n : ℤ} (hne : m ≠ 0 ∨ n ≠ 0) :
    A ≤ form A B C m n := by
  obtain ⟨hA,hB,hAB,hAC⟩ := h
  have one (i : ℤ) (hi : i ≠ 0) : (1:ℝ) ≤ (i:ℝ)^2 := by
    have : (1:ℤ) ≤ i^2 := by nlinarith [Int.one_le_abs hi,sq_abs i]
    exact_mod_cast this
  by_cases hm : m = 0
  · simp only [hm,Int.cast_zero,form,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
       mul_zero, zero_mul,add_zero,zero_add]
    exact hAC.trans (le_mul_of_one_le_right (by linarith) (one _ (hne.resolve_left (by simp [hm]))))
  by_cases hn : n = 0
  · simp only [hn,Int.cast_zero,form,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
       mul_zero, add_zero]
    exact le_mul_of_one_le_right hA.le (one _ hm)
  have h1 := le_mul_of_one_le_right (show 0 ≤ A-B by linarith) (one _ hm)
  have h2 := le_mul_of_one_le_right (show 0 ≤ C-B by linarith) (one _ hn)
  have h3 := mul_nonneg hB (sq_nonneg ((m:ℝ)+n))
  unfold form
  linarith

theorem hex_bound (h : Reduced A B C) :
    4/3 ≤ C*(A+C-2*B)/(A*C-B^2) := by
  rw [le_div_iff₀ h.det_pos]
  obtain ⟨hA,hB,hAB,hAC⟩ := h
  have he : 3*C*(A+C-2*B)-4*(A*C-B^2) =
      C*(C-A)+(C-2*B)*(2*C-2*B) := by ring
  have hx := mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ C-A by linarith)
  have hy := mul_nonneg (show 0 ≤ C-2*B by linarith) (show 0 ≤ 2*C-2*B by linarith)
  linarith

theorem hex_eq (h : Reduced A B C) :
    C*(A+C-2*B)/(A*C-B^2) = 4/3 ↔ A = C ∧ 2*B = A := by
  rw [div_eq_iff h.det_pos.ne']
  obtain ⟨hA,hB,hAB,hAC⟩ := h
  have hp : 0 < 2*C-2*B := by linarith
  constructor
  · intro he
    have hx := mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ C-A by linarith)
    have hy : C ≤ 2*B := le_of_not_gt fun h' => by
      have hz := mul_pos (sub_pos.mpr h') hp
      linarith
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    rw [← h, ← h']
    ring

end QMC.Covering
