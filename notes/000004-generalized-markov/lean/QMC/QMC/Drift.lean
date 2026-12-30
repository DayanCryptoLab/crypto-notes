module

public import QMC.Markov
public import QMC.Reciprocity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Uniform Dedekind drift on all increasing Markov paths
-/
namespace QMC.Markov

noncomputable section

variable {x y z w k t g : ℕ} {A B C : ℤ}

/-- The scaled three-coordinate sum as a function of the product. -/
private def total (k P : ℕ) : ℝ := ((k:ℝ)-3)*(1-1/(P:ℝ))

private theorem total_eq (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (he : Equation k x y z) :
    12 * (dedekind x y z + dedekind y z x + dedekind z x y) = total k (x*y*z) := by
  rw [reciprocity hx hy hz hxy hxz hyz]
  unfold Equation at he
  have hr : (x:ℝ)^2+(y:ℝ)^2+(z:ℝ)^2+k=k*(x:ℝ)*y*z+3 := by exact_mod_cast he
  unfold total
  push_cast
  field_simp
  linarith only [hr]

private theorem positive_step (hk : 3 ≤ k) (hy : 0 < y) (hz : 0 < z) (hxz : x ≤ z)
    (hv : x+w=k*y*z) : 0 < w := lt_trans hz (step_strict hk hy hz hxz hv)

private theorem flips (hy : 0 < y) (hz : 0 < z) (hv : x+w=k*y*z) :
    dedekind y z w = -dedekind y z x ∧ dedekind z w y = -dedekind z x y := by
  have h₁ : y ∣ x+w := by rw [hv]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h₂ : z ∣ x+w := by rw [hv]; exact dvd_mul_left _ _
  rw [dedekind_swap z w y, dedekind_swap z x y]
  exact ⟨dedekind_neg hy h₁ _, dedekind_neg hz h₂ _⟩

/-- Vieta involution of a coordinate; the other two entries reverse sign. -/
theorem dedekind_move (hk : 3 ≤ k) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxz : x ≤ z) (hxy : Nat.Coprime x y) (hXz : Nat.Coprime x z)
    (hyz : Nat.Coprime y z) (he : Equation k x y z) (hv : x+w=k*y*z) :
    12 * dedekind w y z = -12 * dedekind x y z +
    ((k:ℝ)-3)*(2 - (1/((x:ℝ)*y*z) + 1/((y:ℝ)*z*w))) := by
  have hw := positive_step hk hy hz hxz hv
  have hw₁ : Nat.Coprime y w := by
    have hd : y ∣ x+w := by rw [hv]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact coprime_mutate hxy hd
  have hw₂ : Nat.Coprime z w := by
    have hd : z ∣ x+w := by rw [hv]; exact dvd_mul_left _ _
    exact coprime_mutate hXz hd
  have h₁ := total_eq hx hy hz hxy hXz hyz he
  have h₂ := total_eq hy hz hw hyz hw₁ hw₂ (he.vieta hv)
  obtain ⟨h₃,h₄⟩ := flips hy hz hv
  rw [h₃,h₄] at h₂
  unfold total at h₁ h₂
  push_cast at h₁ h₂
  linear_combination h₁ + h₂

/-- A telescoping error budget. -/
def budget (k z : ℕ) : ℝ := ((k:ℝ)-3) * (k/((k:ℝ)-2)) * (1-1/(z:ℝ))

private theorem budget_step (hk : 3 ≤ k) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxz : x ≤ z) (hv : x+w=k*y*z) :
    ((k:ℝ)-3)*(1/((x:ℝ)*y*z)+1/((y:ℝ)*z*w)) ≤ budget k w - budget k z := by
  have hw := positive_step hk hy hz hxz hv
  have hr : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hxy : 1 ≤ (x:ℝ)*y := by exact_mod_cast (show 1 ≤ x*y from Nat.mul_pos hx hy)
  have hyz : 1 ≤ (y:ℝ)*z := by exact_mod_cast (show 1 ≤ y*z from Nat.mul_pos hy hz)
  have hg : ((k:ℝ)-1)*z ≤ w := by
    have h := growth hy hxz hv
    have h' : (↑(k-1:ℕ):ℝ)*z ≤ w := by exact_mod_cast h
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h'
  have hu : 1/((x:ℝ)*y*z) ≤ 1/(z:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hxy)
  have hv' : 1/((y:ℝ)*z*w) ≤ 1/(w:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hyz)
  have hc : (0:ℝ) < (k:ℝ)-2 := by linarith
  have he : 1/(z:ℝ)+1/(w:ℝ) ≤
      ((k:ℝ)/((k:ℝ)-2)) * ((1-1/(w:ℝ))-(1-1/(z:ℝ))) := by
    field_simp
    linarith only [hg]
  unfold budget
  rw [← mul_sub, mul_assoc ((k:ℝ)-3) ((k:ℝ)/((k:ℝ)-2))]
  exact mul_le_mul_of_nonneg_left ((add_le_add hu hv').trans he) (by linarith)


private def Costs (k x y z : ℕ) (A B C : ℤ) : Prop :=
    |12*dedekind x y z - 2*((k:ℝ)-3)*A| ≤ budget k z ∧
    |12*dedekind y z x - 2*((k:ℝ)-3)*B| ≤ budget k z ∧
    |12*dedekind z x y - 2*((k:ℝ)-3)*C| ≤ budget k z

private theorem Costs.swap (h : Costs k x y z A B C) : Costs k y x z B A C := by
  unfold Costs
  rw [dedekind_swap y x z, dedekind_swap x z y, dedekind_swap z y x]
  exact ⟨h.2.1, h.1, h.2.2⟩

private theorem Costs.move (hc : Costs k x y z A B C) (hk : 3 ≤ k) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hxz : x ≤ z) (hxy : Nat.Coprime x y)
    (hXz : Nat.Coprime x z) (hyz : Nat.Coprime y z) (he : Equation k x y z)
    (hv : x+w=k*y*z) : Costs k y z w (-B) (-C) (1-A) := by
  have h := dedekind_move hk hx hy hz hxz hxy hXz hyz he hv
  have hstep := budget_step hk hx hy hz hxz hv
  have hkn : 0 ≤ (k:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hu : 0 ≤ ((k:ℝ)-3)*(1/((x:ℝ)*y*z)+1/((y:ℝ)*z*w)) := by positivity
  have hle : budget k z ≤ budget k w := sub_nonneg.mp (hu.trans hstep)
  obtain ⟨h₁,h₂,h₃⟩ := hc
  obtain ⟨h₄,h₅⟩ := flips hy hz hv
  unfold Costs
  rw [h₄,h₅,h]
  push_cast
  simp only [abs_le] at h₁ h₂ h₃ ⊢
  refine ⟨?_,?_,?_⟩
  · constructor <;> linarith only [hle,h₂]
  · constructor <;> linarith only [hle,h₃]
  · constructor <;> linarith only [hle,hu,hstep,h₁]

private theorem Path.costs (p : Path k t x y z A B C) (hk : 3 ≤ k) : Costs k x y z A B C := by
  induction p with
  | root => simp [Costs, dedekind, budget]
  | left p hv ih =>
    obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
    obtain ⟨ha,hb,hc⟩ := p.coprime
    have hy := lt_of_lt_of_le hx hxy
    exact ih.move hk hx hy (hy.trans_le hyz) (hxy.trans hyz) ha hb hc p.equation hv
  | right p hv ih =>
    obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
    obtain ⟨ha,hb,hc⟩ := p.coprime
    have hy := lt_of_lt_of_le hx hxy
    exact ih.swap.move hk hy hx (hy.trans_le hyz) hyz ha.symm hc hb p.equation.swap hv

/-- The exact finite error budget for the largest coordinate of a path. -/
theorem Path.drift_budget (p : Path k t x y z A B C) (hk : 3 ≤ k)
    (hg : y*g ≡ x [MOD z]) :
    |12 * s g z - 2*((k:ℝ)-3)*C| ≤ budget k z := by
  obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
  have hz := (hx.trans_le hxy).trans_le hyz
  rw [← dedekind_eq_s hz p.coprime.2.2.symm hg, dedekind_swap z y x]
  exact (p.costs hk).2.2

/-- A convenient uniform version, using k/(k−2) ≤ 3. -/
theorem Path.drift (p : Path k t x y z A B C) (hk : 3 ≤ k)
    (hg : y*g ≡ x [MOD z]) :
    |s g z - ((k:ℝ)-3)*C/6| ≤ ((k:ℝ)-3)/4 := by
  have h := p.drift_budget hk hg
  have hkr : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hle : budget k z ≤ ((k:ℝ)-3)*3 := by
    have hk' : (0:ℝ) < (k:ℝ)-2 := by linarith
    have hk'' : (k:ℝ)/((k:ℝ)-2) ≤ 3 := (div_le_iff₀ hk').mpr (by linarith)
    have hkn := sub_nonneg.mpr hkr
    unfold budget
    refine le_trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))) ?_
    exact mul_le_mul_of_nonneg_left hk'' hkn
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h,hle]

/-- An unconditional all-solutions theorem, including k=3 where the sum
vanishes identically. The witness C is the score of the final maximum. -/
theorem Equation.drift (he : Equation k x y z) (hk : 3 ≤ k)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hg : y*g ≡ x [MOD z]) :
    ∃ t A B C, Path k t x y z A B C ∧ (k-1)^t ≤ z ∧ |C| ≤ (t:ℤ) ∧
      |s g z - ((k:ℝ)-3)*C/6| ≤ ((k:ℝ)-3)/4 := by
  obtain ⟨t,A,B,C,p⟩ := reachable hk hx hxy hyz he
  exact ⟨t,A,B,C,p,p.height hk,p.count.2.2,p.drift hk hg⟩

theorem Path.classical (p : Path 3 t x y z A B C) (hg : y*g ≡ x [MOD z]) : s g z = 0 := by
  simpa using p.drift (by decide) hg

end
end QMC.Markov

