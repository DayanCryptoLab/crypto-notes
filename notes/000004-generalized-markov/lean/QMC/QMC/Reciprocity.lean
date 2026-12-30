module

public import QMC.Grid
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Rademacher's three-term reciprocity by discrete differentiation

Write Fₙ(j) = (j mod n)/n - 1/2. Its jump at j is 1/n - [n ∣ j],
and its midpoint value at that jump is saw n j - 1/(2n). Telescope
F_{yz} F_{zx} F_{xy} along a complete period xyz, using the centered
product rule and the finite grid identities from QMC.Grid.
-/
namespace QMC.Markov
open Finset

noncomputable section

private def pulse (n j : ℕ) : ℝ := if j%n = 0 then 1 else 0
private def jump (n j : ℕ) : ℝ := 1/(n:ℝ) - pulse n j
private def midpoint (n j : ℕ) : ℝ := saw n j - 1/(2*(n:ℝ))
private def ramp (n j : ℕ) : ℝ := ((j%n:ℕ):ℝ)/n - 1/2
private def tri (a b c j : ℕ) : ℝ := jump a j * midpoint b j * midpoint c j

variable {n m x y z a b c : ℕ}

private theorem right_val (n j : ℕ) :
    midpoint n j + jump n j/2 = ramp n j := by
  unfold midpoint jump pulse ramp saw
  split
  · rename_i h
    rw [h, Nat.cast_zero]
    ring
  · ring

private theorem left_val (hn : 0 < n) (j : ℕ) :
    midpoint n (j+1) - jump n (j+1)/2 = ramp n j := by
  have he : (j+1)%n=(j%n+1)%n := by rw [Nat.mod_add_mod]
  have hlt := Nat.mod_lt j hn
  unfold midpoint jump pulse ramp saw
  rw [he]
  by_cases hl : j%n+1 < n
  · rw [Nat.mod_eq_of_lt hl, ite_eq_right (Nat.succ_ne_zero _),
      ite_eq_right (Nat.succ_ne_zero _), Nat.cast_add, Nat.cast_one]
    ring
  · have he' : j%n+1=n := by omega
    have he'' : ((j%n:ℕ):ℝ)+1=n := by exact_mod_cast he'
    rw [he', Nat.mod_self, ite_eq_left rfl, ite_eq_left rfl]
    field_simp
    linarith

private theorem product_rule (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (j : ℕ) :
    ramp a (j+1)*ramp b (j+1)*ramp c (j+1)-ramp a j*ramp b j*ramp c j =
    tri a b c (j+1) + tri b c a (j+1) + tri c a b (j+1) +
      jump a (j+1)*jump b (j+1)*jump c (j+1)/4 := by
  rw [← left_val ha j, ← left_val hb j, ← left_val hc j,
      ← right_val a (j+1), ← right_val b (j+1), ← right_val c (j+1)]
  unfold tri
  ring

private theorem telescope (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a ∣ n) (h2 : b ∣ n) (h3 : c ∣ n) :
    (∑ j ∈ range n, tri a b c j) + (∑ j ∈ range n, tri b c a j) +
    (∑ j ∈ range n, tri c a b j) + (∑ j ∈ range n, jump a j*jump b j*jump c j)/4 = 0 := by
  let F := fun j => ramp a j*ramp b j*ramp c j
  let G := fun j => tri a b c j + tri b c a j + tri c a b j + jump a j*jump b j*jump c j/4
  have hF : F n = F 0 := by
    simp only [F, ramp, Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2,
      Nat.mod_eq_zero_of_dvd h3, Nat.zero_mod]
  have hG : G n = G 0 := by
    simp only [G, tri, midpoint, jump, pulse, saw, Nat.mod_eq_zero_of_dvd h1,
      Nat.mod_eq_zero_of_dvd h2, Nat.mod_eq_zero_of_dvd h3, Nat.zero_mod]
  have h : ∑ j ∈ range n, G j = 0 := by
    have h' := sum_range_succ G n
    rw [sum_range_succ' G, hG] at h'
    rw [← add_right_cancel h']
    have hp (j : ℕ) : G (j+1) = F (j+1)-F j := (product_rule ha hb hc j).symm
    simp only [hp, sum_sub_distrib]
    have hf := sum_range_succ F n
    rw [sum_range_succ' F, hF] at hf
    exact sub_eq_zero.mpr (add_right_cancel hf)
  simpa only [G, sum_add_distrib, div_eq_mul_inv, ← sum_mul] using h

private theorem pulse_total (hn : 0 < n) (m : ℕ) :
    (∑ j ∈ range (n*m), pulse n j) = (m:ℝ) := by
  simpa only [pulse, mul_one, sum_const, card_range, nsmul_eq_mul]
    using jumps hn m (fun _ => 1)

private theorem pulse_zero (hn : 0 < n) :
    (∑ j ∈ range n, pulse n j) = 1 := by simpa using pulse_total hn 1

private theorem jump_sum (hn : 0 < n) (m : ℕ) :
    (∑ j ∈ range (n*m), jump n j) = 0 := by
  unfold jump
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, pulse_total hn]
  push_cast
  field_simp
  ring

private theorem jump_first (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : Nat.Coprime x z) :
    (∑ j ∈ range (x*y*z), jump (y*z) j * saw (x*y) j) = 0 := by
  unfold jump
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, saw_mean_repeated (Nat.mul_pos hx hy),
    mul_zero, zero_sub, neg_eq_zero]
  unfold pulse; rw [show x*y*z = y*z*x by ring, jumps (Nat.mul_pos hy hz) x (saw (x*y)), mul_comm x y]
  simp only [mul_assoc, saw_scale hy, saw_mean_mul hx hc]

private theorem jump_second (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : Nat.Coprime y z) :
    (∑ j ∈ range (x*y*z), jump (y*z) j * (saw (x*y) j * saw (x*z) j)) =
    ((x:ℝ)-1)*(x-2)/(12*x*y*z) - dedekind x y z := by
  unfold jump
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, saw_cross hx hy hz hc]
  congr 1
  · push_cast
    field_simp
  · unfold pulse; rw [show x*y*z = y*z*x by ring, jumps (Nat.mul_pos hy hz) x
      (fun j => saw (x*y) j * saw (x*z) j)]
    unfold dedekind
    apply sum_congr rfl
    intro i _
    rw [mul_comm x y, mul_comm x z, mul_assoc, saw_scale hy, mul_left_comm y z, saw_scale hz,
      mul_comm]

private theorem tri_sum (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z) :
    (∑ j ∈ range (x*y*z), tri (y*z) (z*x) (x*y) j) =
    ((x:ℝ)-1)*(x-2)/(12*x*y*z) - dedekind x y z := by
  have h0 : (∑ j ∈ range (x*y*z), jump (y*z) j) = 0 := by
    rw [show x*y*z = y*z*x by ring, jump_sum (Nat.mul_pos hy hz)]
  have h1 := jump_first hx hy hz hxz
  have h2 : (∑ j ∈ range (x*y*z), jump (y*z) j * saw (x*z) j) = 0 := by
    rw [mul_comm y z, show x*y*z = x*z*y by ring, jump_first hx hz hy hxy]
  have step (j : ℕ) : tri (y*z) (z*x) (x*y) j =
      jump (y*z) j * (saw (x*y) j * saw (x*z) j) -
      jump (y*z) j * saw (x*y) j * (1/(2*(↑(z*x:ℕ):ℝ))) -
      jump (y*z) j * saw (x*z) j * (1/(2*(↑(x*y:ℕ):ℝ))) +
      jump (y*z) j * ((1/(2*(↑(z*x:ℕ):ℝ))) * (1/(2*(↑(x*y:ℕ):ℝ)))) := by
    unfold tri midpoint
    rw [mul_comm z x]
    ring
  simp only [step, sum_add_distrib, sum_sub_distrib, ← sum_mul, h0, h1, h2,
    zero_mul, sub_zero, add_zero]
  exact jump_second hx hy hz hyz


private theorem pulse_pair (hx : 0 < x) (hc : Nat.Coprime y z) (j : ℕ) :
    pulse (x*y) j * pulse (x*z) j = pulse (x*y*z) j := by
  have he : x*y*z ∣ j ↔ x*y ∣ j ∧ x*z ∣ j := by
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right _ _) h,
        dvd_trans (by rw [show x*y*z = x*z*y by ring]; exact dvd_mul_right _ _) h⟩
    · rintro ⟨h1,h2⟩
      obtain ⟨a,rfl⟩ := dvd_trans (dvd_mul_right x y) h1
      rw [mul_assoc]
      rw [mul_dvd_mul_iff_left hx.ne'] at h1 h2 ⊢
      exact hc.mul_dvd_of_dvd_of_dvd h1 h2
  unfold pulse
  simp only [← Nat.dvd_iff_mod_eq_zero, he]
  split <;> simp_all

private theorem jump_product (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z) (j : ℕ) :
    jump (y*z) j * jump (z*x) j * jump (x*y) j =
    1/((x:ℝ)*y*z)^2 -
    pulse (y*z) j * (1/((z:ℝ)*x*(x*y))) -
    pulse (z*x) j * (1/((x:ℝ)*y*(y*z))) -
    pulse (x*y) j * (1/((y:ℝ)*z*(z*x))) +
    pulse (x*y*z) j * (1/((x:ℝ)*y)+1/((y:ℝ)*z)+1/((z:ℝ)*x)-1) := by
  have h₁ : pulse (y*z) j * pulse (z*x) j = pulse (x*y*z) j := by
    rw [mul_comm y z, pulse_pair hz hxy.symm, show z*y*x = x*y*z by ring]
  have h₂ : pulse (z*x) j * pulse (x*y) j = pulse (x*y*z) j := by
    rw [mul_comm z x, pulse_pair hx hyz.symm, show x*z*y = x*y*z by ring]
  have h₃ : pulse (y*z) j * pulse (x*y) j = pulse (x*y*z) j := by
    rw [mul_comm x y, pulse_pair hy hxz.symm, show y*z*x = y*x*z by ring]
  have h₄ : pulse (y*z) j * pulse (z*x) j * pulse (x*y) j = pulse (x*y*z) j := by
    have hl : pulse (x*y) j * pulse (x*y) j = pulse (x*y) j := by
      unfold pulse
      split <;> norm_num
    rw [h₁, ← h₂, mul_assoc, hl, h₂]
  unfold jump
  push_cast
  have h5 : (1:ℝ)/(y*z)*(1/(z*x))*(1/(x*y)) = 1/((x:ℝ)*y*z)^2 := by ring
  rw [← h5]
  linear_combination (1/((x:ℝ)*y)) * h₁ + (1/((y:ℝ)*z)) * h₂ +
      (1/((z:ℝ)*x)) * h₃ - h₄

private theorem jump_triple (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z) :
    (∑ j ∈ range (x*y*z), jump (y*z) j * jump (z*x) j * jump (x*y) j) =
      ((x:ℝ)+y+z-2)/(x*y*z)-1 := by
  have h₁ : (∑ j ∈ range (x*y*z), pulse (y*z) j) = (x:ℝ) := by
    rw [show x*y*z = y*z*x by ring, pulse_total (Nat.mul_pos hy hz)]
  have h₂ : (∑ j ∈ range (x*y*z), pulse (z*x) j) = (y:ℝ) := by
    rw [show x*y*z = z*x*y by ring, pulse_total (Nat.mul_pos hz hx)]
  have h₃ := pulse_total (Nat.mul_pos hx hy) z
  have h₄ := pulse_zero (Nat.mul_pos (Nat.mul_pos hx hy) hz)
  simp only [jump_product hx hy hz hxy hxz hyz, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, sum_const, card_range, nsmul_eq_mul, h₁, h₂, h₃, h₄]
  push_cast
  field_simp
  ring

/-- Rademacher reciprocity, including the cases with one or more moduli 1. -/
theorem reciprocity (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z) :
    12 * (dedekind x y z + dedekind y z x + dedekind z x y) =
    ((x:ℝ)^2 + (y:ℝ)^2 + (z:ℝ)^2) / (x*y*z) - 3 := by
  have h₁ := tri_sum hx hy hz hxy hxz hyz
  have h₂ := tri_sum hy hz hx hyz hxy.symm hxz.symm
  have h₃ := tri_sum hz hx hy hxz.symm hyz.symm hxy
  rw [show y*z*x = x*y*z by ring] at h₂
  rw [show z*x*y = x*y*z by ring] at h₃
  have h := telescope (n := x*y*z) (Nat.mul_pos hy hz) (Nat.mul_pos hz hx)
    (Nat.mul_pos hx hy) (by rw [show x*y*z = y*z*x by ring]; exact dvd_mul_right _ _)
    (by rw [show x*y*z = z*x*y by ring]; exact dvd_mul_right _ _) (dvd_mul_right _ _)
  rw [h₁, h₂, h₃, jump_triple hx hy hz hxy hxz hyz] at h
  field_simp at h ⊢
  linarith only [h]

end
end QMC.Markov

