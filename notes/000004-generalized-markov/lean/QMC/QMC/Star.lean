module

public import QMC.Expansion
public import QMC.Cross
public import QMC.StarIntegral

@[expose] public section

/-! # Exact identities for ordinary and symmetrized star discrepancy -/
namespace QMC.Star
open Finset QMC.Markov
noncomputable section
variable {n g : ℕ}

def raw (n g : ℕ) : ℝ := D2 (range n) (point n 1) (point n g)

def sym (n g : ℕ) : ℝ := D2 (range n ×ˢ (univ : Finset Bool))
  (fun i => point n 1 i.1) (fun i => if i.2 then point n g i.1 else point n (opp n g) i.1)

theorem raw_eq (hn : 0<n) (hg : n.Coprime g) :
    raw n g = 3/4 * V n g + (s g n + 3/4)^2 - 5/72 + 1/(72*(n:ℝ)^2) := by
  rw [raw, D2_eq _ _ _ (fun i _ => point_mem hn 1 i) (fun i _ => point_mem hn g i),
    ← lattice_model hn hg]
  simp only [model,mu,gram,bd,kernel_eq hn,moment_eq]

theorem refl_neg (hn : 0<n) (g i j : ℕ) :
    refl n g i (opp n j) = refl n g i j := by
  have ho : opp n (opp n j) ≡ j [MOD n] := by
    apply Nat.ModEq.add_left_cancel' (opp n j)
    rw [Nat.add_comm (opp n j) j]
    exact (Nat.modEq_zero_iff_dvd.mpr (opp_add hn _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (opp_add hn _)).symm
  unfold refl bd diff
  rw [b_congr g (ho.add_left i),add_comm (b n g (i+j))]

theorem refl_mod (n g i j : ℕ) :
    refl n g i (j%n) = refl n g i j := by
  unfold refl bd diff
  rw [b_congr g (show i + j%n ≡ i+j [MOD n] from Nat.add_mod_mod ..)]
  simp [opp]

theorem refl_corr (hn : 0<n) (hg : n.Coprime g) :
    (∑ i ∈ range n, ∑ j ∈ range n, refl n g i j * (t n 1 i * t n 1 j)) = 1/24 := by
  have h (i : ℕ) : (∑ j ∈ range n, refl n g i j * (t n 1 i * t n 1 j)) =
      t n 1 i * b n g i / 2 := by
    have neg := neg_perm hn (fun j => refl n g i j * (t n 1 i * t n 1 j))
    simp only [refl_mod,t_mod,refl_neg hn,t_opp hn] at neg
    have he (j : ℕ) (hj : j ∈ range n) :
        refl n g i j * (t n 1 i * t n (opp n 1) j) =
        e j * (2 * t n 1 i * refl n g i j) - refl n g i j * (t n 1 i * t n 1 j) := by
      rw [t_neg hn (Nat.coprime_one_right _) (mem_range.mp hj)]
      ring
    have h0 : refl n g i 0 = b n g i := by
      unfold refl bd diff opp
      simp only [Nat.zero_mod, Nat.sub_zero, add_zero]
      rw [b_congr g (show i+n ≡ i [MOD n] from Nat.add_mod_right ..)]
      ring
    rw [sum_congr rfl he, sum_sub_distrib, sum_e_mul hn, h0] at neg
    linarith
  simp_rw [h, ← sum_quot]
  have hb : (∑ i ∈ range n, t n 1 i * b n g i) = 1/12 := by
    exact sum_tb hn (Nat.coprime_one_right _) hg
  rw [hb]; ring

theorem e_corr (hn : 0<n) :
    (∑ i ∈ range n, ∑ j ∈ range n, bd n 1 i j * (e i * e j)) = 1/24 := by
  have h (i j : ℕ) : bd n 1 i j * (e i * e j) = e i * (e j * bd n 1 i j) := by ring
  simp_rw [h, ← mul_sum, sum_e_mul hn]
  have h0 : bd n 1 0 0 = 1/6 := by
    simp only [bd,diff,opp,Nat.zero_mod, Nat.sub_zero, zero_add]
    rw [b_congr 1 (show n ≡ 0 [MOD n] from Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)),b_zero]
  rw [h0]; ring

theorem refl_pair (hn : 0<n) (hg : n.Coprime g) :
    (∑ i ∈ range n, ∑ j ∈ range n, bd n 1 i j * refl n g i j) =
      ((n:ℝ)*P n 1 g + (1/(36*(n:ℝ)^2) +
        (if 2 ∣ n then 1/(4*(n:ℝ)^2) else 0)))/2 := by
  simp only [refl, bd, ← mul_div_assoc, mul_add, ← sum_quot, sum_add_distrib]
  rw [b_pair hn, cross hn hg]

theorem sym_model (hn : 0<n) (hg : n.Coprime g) :
    4 * model n (t n 1) (b n 1) e (b n g) (bd n 1) (refl n g) =
      V n g / 2 + 29/12 - 1/(24*(n:ℝ)^2) + if 2 ∣ n then 1/(8*(n:ℝ)^2) else 0 := by
  have h1 := Nat.coprime_one_right n
  have h (f : ℕ → ℝ) : (∑ i ∈ range n, f i * e i) = f 0 / 2 := by
    exact (sum_congr rfl fun i _ => mul_comm _ _).trans (sum_e_mul hn f)
  have h2 : (∑ i ∈ range n, b n g i * t n 1 i) = 1/12 :=
    (sum_congr rfl fun i _ => mul_comm _ _).trans (sum_tb hn h1 hg)
  rw [expansion hn (ordinary hn h1) (reflected hn hg) (by rw [h,b_zero]; ring) h2,
    e_corr hn, refl_corr hn hg, refl_pair hn hg,h,t_zero,V]
  split <;> ring

lemma neg_point (hn : 0<n) (g j : ℕ) : point n (opp n g) j = point n g (opp n j) := by
  unfold point
  rw [show g * opp n j % n = opp n g * j % n from mul_opp hn g j]

lemma kernel_cross (hn : 0<n) (g i j : ℕ) :
    kernel (point n g i) (point n (opp n g) j) =
      t n g i * t n (opp n g) j + b n g (i+j)/2 := by
  rw [neg_point hn,kernel_eq hn,t_opp hn]
  have h : diff n i (opp n j) ≡ i+j [MOD n] := by
    apply Nat.ModEq.add_right_cancel' (opp n j)
    exact (add_diff hn _ _).trans (by rw [add_assoc]; simpa only [add_zero] using
      ((Nat.modEq_zero_iff_dvd.mpr (opp_add hn j)).add_left i).symm)
  rw [b_congr g h]

theorem sym_eq (hn : 0<n) (hg : n.Coprime g) :
    sym n g = V n g / 2 + 29/12 - 1/(24*(n:ℝ)^2) + if 2 ∣ n then 1/(8*(n:ℝ)^2) else 0 := by
  rw [sym,symm_D2_eq _ _ _ _ (fun i _ => point_mem hn 1 i)
    (fun i _ => point_mem hn g i) (fun i _ => point_mem hn (opp n g) i), ← sym_model hn hg]
  unfold model
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have swap : kernel (point n (opp n g) i) (point n g j) =
      kernel (point n g j) (point n (opp n g) i) := by unfold kernel; rw [max_comm]; ring
  rw [swap,kernel_cross hn,kernel_cross hn,kernel_eq hn,kernel_eq hn,kernel_eq hn,
    Nat.add_comm j i]
  simp only [moment_eq,mu,gram,bd,refl,b_neg hn hg,t_neg hn hg (mem_range.mp hi),
    t_neg hn hg (mem_range.mp hj)]
  congr 1 <;> ring

end
end QMC.Star
