module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The generalized Markov tree

Coordinates are in increasing order. Each step replaces the smallest (`left`)
or middle (`right`) coordinate; the integer scores move with their coordinates.
The score of a coordinate is the signed count of steps on that coordinate,
with each sign reversed whenever a new step is taken.
-/

namespace QMC.Markov

/-- The Diophantine equation in a form without truncated subtraction. -/
def Equation (k x y z : ℕ) : Prop :=
  x^2 + y^2 + z^2 + k = k*x*y*z + 3

/-- An increasing path, its sorted endpoint, and the three signed counts. -/
inductive Path (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → Prop
| root : Path k 0 1 1 1 0 0 0
| left {t x y z w A B C} (p : Path k t x y z A B C) (hv : x + w = k*y*z) :
    Path k (t+1) y z w (-B) (-C) (1-A)
| right {t x y z w A B C} (p : Path k t x y z A B C) (hv : y + w = k*x*z) :
    Path k (t+1) x z w (-A) (-C) (1-B)

variable {k t x y z w : ℕ} {A B C : ℤ}

theorem Equation.swap (h : Equation k x y z) : Equation k y x z := by
  unfold Equation at *
  linarith only [h]

theorem Equation.rotate (h : Equation k x y z) : Equation k y z x := by
  unfold Equation at *
  linarith only [h]

theorem Equation.vieta (h : Equation k x y z) (hv : x + w = k*y*z) :
    Equation k y z w := by
  unfold Equation at *
  nlinarith only [h, congrArg (· * x) hv, congrArg (· * w) hv]

theorem Path.equation (p : Path k t x y z A B C) : Equation k x y z := by
  induction p with
  | root => unfold Equation; ring
  | left _ hv ih => exact ih.vieta hv
  | right _ hv ih => exact ih.swap.vieta hv

/-- Both possible forward moves grow at least as fast as multiplication by k−1. -/
theorem growth (hy : 0 < y) (hxz : x ≤ z) (hv : x + w = k*y*z) :
    (k-1)*z ≤ w := by
  have m := Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left z hy)
  rw [← Nat.mul_assoc, ← hv] at m
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem step_strict (hk : 3 ≤ k) (hy : 0 < y) (hz : 0 < z) (hxz : x ≤ z)
    (hv : x + w = k*y*z) : z < w := by
  have h := growth hy hxz hv
  have h' := Nat.mul_le_mul_right z (show 2 ≤ k-1 by omega)
  omega

theorem Path.sorted (p : Path k t x y z A B C) (hk : 3 ≤ k) :
    0 < x ∧ x ≤ y ∧ y ≤ z ∧ (t ≠ 0 → y < z) := by
  induction p with
  | root => norm_num
  | left _ hv ih =>
    obtain ⟨hx, hxy, hyz, _⟩ := ih
    have hw := step_strict hk (lt_of_lt_of_le hx hxy) (lt_of_lt_of_le hx (hxy.trans hyz))
      (hxy.trans hyz) hv
    exact ⟨lt_of_lt_of_le hx hxy, hyz, hw.le, fun _ => hw⟩
  | right _ hv ih =>
    obtain ⟨hx, hxy, hyz, _⟩ := ih
    have hw := step_strict hk hx (lt_of_lt_of_le hx (hxy.trans hyz)) hyz hv
    exact ⟨hx, hxy.trans hyz, hw.le, fun _ => hw⟩

theorem Path.height (p : Path k t x y z A B C) (hk : 3 ≤ k) : (k-1)^t ≤ z := by
  induction p with
  | root => simp
  | left p hv ih =>
    obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans
      (growth (lt_of_lt_of_le hx hxy) (hxy.trans hyz) hv)
  | right p hv ih =>
    obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (growth hx hyz hv)

theorem Path.count (p : Path k t x y z A B C) :
    |A| ≤ (t : ℤ) ∧ |B| ≤ (t : ℤ) ∧ |C| ≤ (t : ℤ) := by
  induction p with
  | root => simp
  | left _ _ ih | right _ _ ih => simp only [abs_le] at *; omega

theorem coprime_mutate (hx : Nat.Coprime x y) (hm : y ∣ x + w) : Nat.Coprime y w := by
  have hd : Nat.gcd y w ∣ x + w := dvd_trans (Nat.gcd_dvd_left _ _) hm
  have he : Nat.gcd y w ∣ x := by simpa using Nat.dvd_sub hd (Nat.gcd_dvd_right y w)
  exact (hx.of_dvd_left he).eq_one_of_dvd (Nat.gcd_dvd_left _ _)

theorem Path.coprime (p : Path k t x y z A B C) :
    Nat.Coprime x y ∧ Nat.Coprime x z ∧ Nat.Coprime y z := by
  induction p with
  | root => simp
  | left _ hv ih =>
    obtain ⟨hxy,hxz,hyz⟩ := ih
    exact ⟨hyz, coprime_mutate hxy (by rw [hv]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
      coprime_mutate hxz (by rw [hv]; exact dvd_mul_left _ _)⟩
  | right _ hv ih =>
    obtain ⟨hxy,hxz,hyz⟩ := ih
    exact ⟨hxz, coprime_mutate hxy.symm (by rw [hv]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
      coprime_mutate hyz (by rw [hv]; exact dvd_mul_left _ _)⟩


/-- The Vieta partner of a non-root largest coordinate is positive, no larger
than the middle coordinate, and the latter was strictly smaller than z. -/
theorem descent (hk : 3 ≤ k) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : 1 < z) (he : Equation k x y z) :
    ∃ w : ℕ, 0 < w ∧ w ≤ y ∧ y < z ∧ z + w = k*x*y ∧ Equation k x y w := by
  have hlt : z < k*x*y := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_right z hn
    unfold Equation at he
    nlinarith only [he, hmul, hk, hx]
  let w := k*x*y-z
  have hw : 0 < w := Nat.sub_pos_of_lt hlt
  have hv : z + w = k*x*y := Nat.add_sub_of_le hlt.le
  refine ⟨w, hw, ?_, ?_, hv, he.rotate.rotate.vieta hv⟩
  all_goals
    by_cases hy : y = 1
    · have hx1 : x = 1 := by omega
      simp only [hy, hx1, mul_one] at he hv
      unfold Equation at he
      nlinarith only [he, hv, hw, hz, hy, congrArg (· * z) hv]
    · have hy' : 1 < y := by omega
      have hlt' : x^2 + y^2 + y^2 + k < k*x*y*y + 3 := by
        have hmul : y*y ≤ x*y*y :=
          Nat.mul_le_mul_right y (Nat.le_mul_of_pos_left y hx)
        have hk' := Nat.mul_le_mul_right (x*y*y-1) hk
        have hk'' : 3*(x*y*y) + k ≤ k*(x*y*y) + 3 := by
          rw [Nat.mul_sub, Nat.mul_sub] at hk'
          have hvar : 1 ≤ x*y*y := show 0 < x*y*y by positivity
          have hk1 : k ≤ k*(x*y*y) := by simpa using Nat.mul_le_mul_left k hvar
          omega
        by_cases hx1 : x = 1
        · subst x; nlinarith only [hy', hk'']
        · have hxx := Nat.mul_le_mul_right (y*y) (show 2 ≤ x by omega)
          have hxy2 := Nat.pow_le_pow_left hxy 2
          nlinarith only [hxx, hxy2, hk'', hy']
      have hneg : z*w+y*y < z*y + w*y := by
        unfold Equation at he
        nlinarith only [he, hlt', congrArg (· * z) hv, congrArg (· * y) hv]
      by_contra! hn; nlinarith only [hneg, hn, hyz]


/-- Every sorted positive solution can be generated by an increasing path. -/
theorem reachable (hk : 3 ≤ k) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (he : Equation k x y z) : ∃ t A B C, Path k t x y z A B C := by
  induction z using Nat.strong_induction_on generalizing x y with
  | ind z ih =>
    by_cases hz : 1 < z
    · obtain ⟨w,hw,hwy,hyz',hv,he'⟩ := descent hk hx hxy hyz hz he
      rcases le_total w x with hwx | hxw
      · obtain ⟨t,A,B,C,p⟩ := ih y hyz' hw hwx hxy he'.rotate.rotate
        exact ⟨_,_,_,_,p.left (w := z) (by rw [add_comm]; exact hv)⟩
      · obtain ⟨t,A,B,C,p⟩ := ih y hyz' hx hxw hwy he'.rotate.rotate.swap
        exact ⟨_,_,_,_,p.right (w := z) (by rw [add_comm]; exact hv)⟩
    · obtain ⟨rfl,rfl,rfl⟩ : x = 1 ∧ y = 1 ∧ z = 1 := by omega
      exact ⟨_,_,_,_,Path.root⟩

theorem Equation.coprime (he : Equation k x y z) (hk : 3 ≤ k) (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    Nat.Coprime x y ∧ Nat.Coprime x z ∧ Nat.Coprime y z := by
  obtain ⟨_,_,_,_,p⟩ := reachable hk hx hxy hyz he
  exact p.coprime



/-- The two-coordinate alternating branch: repeated replacement of the middle
coordinate after re-sorting. The smallest coordinate stays equal to one. -/
theorem alternating_branch (hk : 3 ≤ k) (t : ℕ) :
    ∃ y z : ℕ, Path k t 1 y z 0 (-(t / 2 : ℕ) : ℤ) (((t+1)/2 : ℕ) : ℤ) ∧ z ≤ k^t := by
  induction t with
  | zero => exact ⟨1,1,Path.root, by simp⟩
  | succ t ih =>
    obtain ⟨y,z,p,hz⟩ := ih
    obtain ⟨_,_,hyz,_⟩ := p.sorted hk
    have hz' : z ≤ k*z := Nat.le_mul_of_pos_left z (by omega)
    have hv : y + (k*z-y) = k*1*z := by rw [Nat.mul_one]; omega
    have p' := p.right hv
    rw [neg_zero, show (1 : ℤ)-(-(t / 2 : ℕ) : ℤ) = ((((t+1)+1)/2 : ℕ) : ℤ) by omega] at p'
    refine ⟨z,k*z-y,p',?_⟩
    rw [pow_succ']
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hz)

/-- The three-coordinate cyclic branch: replacing the smallest coordinate
rotates the labels and exchanges the parities of successive visits. -/
theorem cyclic_branch (hk : 3 ≤ k) (t : ℕ) :
    ∃ x y z A B C, Path k t x y z A B C ∧
      0 ≤ A ∧ A ≤ 1 ∧ -1 ≤ B ∧ B ≤ 0 ∧ 0 ≤ C ∧ C ≤ 1 := by
  induction t with
  | zero => exact ⟨1,1,1,0,0,0,Path.root,by norm_num⟩
  | succ t ih =>
    obtain ⟨x,y,z,A,B,C,p,hs⟩ := ih
    obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
    have hy : 0 < k*y := Nat.mul_pos (by omega) (by omega)
    have hx' : x ≤ k*y*z := (hxy.trans hyz).trans (Nat.le_mul_of_pos_left _ hy)
    exact ⟨_,_,_,_,_,_,p.left (Nat.add_sub_of_le hx'), by omega⟩

end QMC.Markov

