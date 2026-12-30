module

public import QMC.MetalGeo
public import QMC.Covering

@[expose] public section

/-! # Exact mesh ratios of metallic grids at all nontrivial indices -/

noncomputable section
namespace QMC.Metallic
open QMC.Geometry QMC.Covering Filter Topology

variable {a : ℤ} {k : ℕ}

def ratio (a : ℤ) (m : ℕ) := mesh (Q a m).toNat (P a m).toNat

def evenU (a : ℤ) (k : ℕ) : Point := (Q a k,(-1:ℤ)^k*P a k)
def evenV (a : ℤ) (k : ℕ) : Point := (-((-1:ℤ)^k*P a k),Q a k)

theorem even_basis (a : ℤ) (k : ℕ) :
    Basis (Q a (2*k)) (P a (2*k)) (evenU a k) (evenV a k) := by
  rw [(doubling a k).1,(doubling a k).2]
  constructor
  · refine ⟨(-1:ℤ)^k*(Q a k-a*P a k),?_⟩
    simp only [evenU]
    linear_combination -((-1:ℤ)^k*Q a k)*cassini a k - Q a k*unit_sq k
  · refine ⟨P a k,?_⟩
    simp only [evenV]
    linear_combination P a k*cassini a k
  · congr 1
    simp only [det,evenU,evenV]
    linear_combination (P a k)^2 * unit_sq k

theorem even_gram (a : ℤ) (k : ℕ) :
    dot (evenU a k) (evenU a k) = Q a (2*k) ∧
    dot (evenU a k) (evenV a k) = 0 ∧ dot (evenV a k) (evenV a k) = Q a (2*k) := by
  rw [(doubling a k).1]
  simp only [dot,evenU,evenV]
  refine ⟨?_,by ring,?_⟩ <;> linear_combination (P a k)^2 * unit_sq k

private theorem grid_mesh_sq (ha : 1 ≤ a) {m : ℕ} {u v : Point}
    (hb : Basis (Q a m) (P a m) u v) (hr : Gram u v) :
    ratio a m ^ 2 = (dot v v:ℝ)*(dot u u+dot v v-2*(dot u v:ℝ)) / (Q a m:ℝ)^2 := by
  have h : Basis (Q a m).toNat (P a m).toNat u v := by
    rw [Int.toNat_of_nonneg (Q_pos ha _).le,Int.toNat_of_nonneg (P_nonneg ha _)]
    exact hb
  have hn := Q_pos ha m
  rw [ratio,h.mesh_sq (by omega) hr,hb.area_real]

theorem ratio_pos (ha : 1 ≤ a) (m : ℕ) : 0 < ratio a m := by
  have hn := Q_pos ha m
  exact lt_trans (by positivity) (strict_mesh (by omega : 0 < (Q a m).toNat) (P a m).toNat)

theorem ratio_even (ha : 1 ≤ a) (k : ℕ) : ratio a (2*k) = √2 := by
  obtain ⟨h1,h2,h3⟩ := even_gram a k
  have hp : 0 < (Q a (2*k):ℝ) := by exact_mod_cast Q_pos ha _
  have hr : Gram (evenU a k) (evenV a k) := by
    rw [Gram,h1,h2,h3,Int.cast_zero]
    exact ⟨hp,le_rfl,by linarith,le_rfl⟩
  rw [← Real.sqrt_sq (ratio_pos ha _).le,grid_mesh_sq ha (even_basis a k) hr,
      h1,h2,h3,Int.cast_zero]
  congr 1
  field_simp
  ring

def shift (a : ℤ) := (a+1)/2
def parity (a : ℤ) := 2*shift a-a

theorem parity_cases (a : ℤ) : parity a = 0 ∨ parity a = 1 := by
  unfold parity shift
  omega

def oddU (a : ℤ) (k : ℕ) : Point := (-((-1:ℤ)^k*Q a k),Q a k)

def oddV (a : ℤ) (k : ℕ) : Point :=
  ((-1:ℤ)^k*((a-shift a)*Q a k+P a k),shift a*Q a k+P a k)

theorem odd_basis (a : ℤ) (k : ℕ) :
    Basis (Q a (2*k+1)) (P a (2*k+1)) (oddU a k) (oddV a k) := by
  rw [(doubling_odd a k).1,(doubling_odd a k).2]
  constructor
  · refine ⟨P a k,?_⟩
    simp only [oddU]
    ring
  · refine ⟨Q a k-a*P a k+shift a*P a k,?_⟩
    simp only [oddV,S]
    linear_combination -(a*Q a k+2*P a k)*cassini a k
  · have he : det (oddU a k) (oddV a k) = -((-1:ℤ)^k*(Q a k*S a k)) := by
      simp only [det,oddU,oddV,S]
      ring
    rw [he,neg_sq,mul_pow,unit_sq,one_mul]

theorem odd_gram (a : ℤ) (k : ℕ) :
    dot (oddU a k) (oddU a k) = 2*(Q a k)^2 ∧
    dot (oddU a k) (oddV a k) = parity a*(Q a k)^2 ∧
    2*dot (oddV a k) (oddV a k) = (S a k)^2+(parity a)^2*(Q a k)^2 := by
  simp only [dot,oddU,oddV,S,parity]
  refine ⟨?_,?_,?_⟩
  · linear_combination (Q a k)^2 * unit_sq k
  · linear_combination -Q a k*((a-shift a)*Q a k+P a k)*unit_sq k
  · linear_combination 2*((a-shift a)*Q a k+P a k)^2*unit_sq k

theorem odd_reduced (ha : 1 ≤ a) (hk : 1 ≤ k) : Gram (oddU a k) (oddV a k) := by
  obtain ⟨h1,h2,h3⟩ := odd_gram a k
  have hq := Q_pos ha k
  have hs := S_lower ha hk
  have hA : 0 < 2*(Q a k)^2 := by positivity
  have hB : 0 ≤ parity a*(Q a k)^2 ∧ 2*(parity a*(Q a k)^2) ≤ 2*(Q a k)^2 := by
    rcases parity_cases a with h | h <;> rw [h] <;> constructor <;> nlinarith
  have hC : 2*(Q a k)^2 ≤ dot (oddV a k) (oddV a k) := by
    nlinarith [mul_nonneg (sq_nonneg (parity a)) (sq_nonneg (Q a k))]
  rw [Gram,h1,h2]
  exact ⟨by exact_mod_cast hA,by exact_mod_cast hB.1,
    by exact_mod_cast hB.2,by exact_mod_cast hC⟩

theorem ratio_odd (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ratio a (2*k+1) =
      if parity a = 0 then √(1+((S a k:ℝ)/Q a k)^2/4)
      else ((S a k:ℝ)/Q a k+1/((S a k:ℝ)/Q a k))/2 := by
  obtain ⟨h1,h2,h3⟩ := odd_gram a k
  have hc : (dot (oddV a k) (oddV a k):ℝ) =
      ((S a k:ℝ)^2+(parity a:ℝ)^2*(Q a k:ℝ)^2)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm]
    exact_mod_cast h3
  have hq : 0 < (Q a k : ℝ) := by exact_mod_cast Q_pos ha k
  have hs : 0 < (S a k : ℝ) := by exact_mod_cast S_pos ha k
  rw [← Real.sqrt_sq (ratio_pos ha _).le,grid_mesh_sq ha (odd_basis a k) (odd_reduced ha hk),
      h1,h2,hc,(doubling_odd a k).1]
  rcases parity_cases a with h | h
  · rw [ite_eq_left h, h]
    push_cast
    congr 1
    field_simp
    ring
  · rw [ite_eq_right (by omega), h]
    push_cast
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ((S a k:ℝ)/Q a k+1/((S a k:ℝ)/Q a k))/2)]
    congr 1
    field_simp
    ring

theorem ratio_odd_limit (ha : 1 ≤ a) :
    Tendsto (fun k : ℕ => ratio a (2*k+1)) atTop
      (𝓝 (if parity a = 0 then √(2+(a:ℝ)^2/4) else
        (√((a:ℝ)^2+4)+1/√((a:ℝ)^2+4))/2)) := by
  have h := limit_ratio ha
  by_cases hp : parity a = 0
  · rw [ite_eq_left hp,show 2+(a:ℝ)^2/4 = 1 + (√((a:ℝ)^2+4))^2/4 by
        rw [Real.sq_sqrt (by positivity)]; ring]
    apply ((((h.pow 2).div_const 4).const_add 1).sqrt).congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [ratio_odd ha hk,ite_eq_left hp]
  · rw [ite_eq_right hp]
    apply ((h.add (tendsto_const_nhds.div h (by positivity))).div_const 2).congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [ratio_odd ha hk,ite_eq_right hp]
    rfl

theorem silver_counterexample : ratio 2 3 ^2 = 13/4 := by
  change ratio 2 (2*1+1) ^2 = 13/4
  rw [ratio_odd (by decide) (by decide), ite_eq_left (by decide),
    Real.sq_sqrt (by positivity)]
  norm_num [S, Q, P, F]

end QMC.Metallic
