module

public import QMC.Correlation
public import QMC.StarBasic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Centering the one-dimensional discrepancy kernel on an integer grid -/
namespace QMC.Star
open Finset QMC.Markov
noncomputable section
variable {n a c : ℕ}

theorem diff_add (hn : 0<n) (i j : ℕ) : diff n (i+j) j ≡ i [MOD n] := by
  rw [diff, add_assoc]
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (opp_add hn j)).add_left i

theorem add_diff (hn : 0<n) (i j : ℕ) : diff n i j + j ≡ i [MOD n] := by
  rw [diff, add_right_comm]
  exact diff_add hn i j

theorem b_diff_sum (hn : 0<n) (ha : n.Coprime a) (j : ℕ) :
    (∑ i ∈ range n, b n a (diff n i j)) = 1/(6*n) := by
  simpa only [diff,b_mod, add_comm (opp n j),sum_b hn ha] using shift hn (opp n j) (b n a)

theorem shift_pair (hn : 0<n) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, f (i%n) j = f i j) :
    (∑ i ∈ range n, ∑ j ∈ range n, f i j) =
    ∑ r ∈ range n, ∑ j ∈ range n, f (r+j) j := by
  rw [sum_comm, sum_comm (f := fun r j => f (r+j) j)]
  exact sum_congr rfl fun j _ => by
    simpa only [hf, add_comm j] using (shift hn j (fun i => f i j)).symm

theorem b_pair (hn : 0<n) (a c : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, b n a (diff n i j) * b n c (diff n i j)) =
      (n:ℝ)*P n a c := by
  rw [sum_comm]
  have h (j : ℕ) : (∑ i ∈ range n, b n a (diff n i j) * b n c (diff n i j)) = P n a c := by
    simpa only [diff,b_mod, add_comm (opp n j), P] using shift hn (opp n j)
      (fun i => b n a i * b n c i)
  simp only [h, sum_const,card_range,nsmul_eq_mul]

theorem point_mod (n a i : ℕ) : point n a (i%n) = point n a i := by
  unfold point; rw [Nat.mul_mod_mod]

theorem kernel_eq (hn : 0<n) (a i j : ℕ) :
    kernel (point n a i) (point n a j) =
      t n a i * t n a j + b n a (diff n i j)/2 := by
  have h := wrap hn a (diff n i j) j
  rw [t_congr a (add_diff hn i j)] at h
  have hp : point n a (diff n i j) < 1 := by
    rw [point, div_lt_one (by positivity : 0 < (n:ℝ))]
    exact_mod_cast Nat.mod_lt _ hn
  have h0 := (point_mem hn a (diff n i j)).1
  unfold kernel t b at *
  rcases h with h|h
  · rw [max_eq_left (by linarith), t, show point n a (diff n i j) =
      point n a i - point n a j by linarith]
    ring
  · rw [max_eq_right (by linarith), t, show point n a (diff n i j) =
      1 + point n a i - point n a j by linarith]
    ring

theorem b_symm (hn : 0<n) (a i j : ℕ) :
    b n a (diff n i j) = b n a (diff n j i) := by
  have h := kernel_eq hn a i j
  have h' := kernel_eq hn a j i
  unfold kernel at h h'
  rw [max_comm] at h
  linarith

theorem moment_eq (n a i : ℕ) :
    moment (point n a i) = (t n a i - b n a i)/2 := by
  unfold moment b t
  ring

theorem corr_b (hn : 0<n) (ha : n.Coprime a) (hc : n.Coprime c) :
    (∑ i ∈ range n, ∑ j ∈ range n,
      b n c (diff n i j) * (t n a i * t n a j)) =
       (n:ℝ) * P n a c / 2 + 1/(36*(n:ℝ)^2) := by
  rw [shift_pair hn (fun i j => b n c (diff n i j) * (t n a i * t n a j)) (by
    intro i j; rw [t_mod, b_congr c (show diff n (i%n) j ≡ diff n i j [MOD n] from
      Nat.ModEq.add_right _ (Nat.mod_mod _ _))])]
  simp_rw [fun i j => b_congr c (diff_add hn i j), ← mul_sum, corr hn ha]
  have h (i : ℕ) : b n c i * (n * b n a i / 2 + 1/(6*n)) =
      (n:ℝ)/2 * (b n a i * b n c i) + 1/(6*n) * b n c i := by ring
  simp_rw [h, sum_add_distrib, ← mul_sum, sum_b hn hc]
  unfold P
  ring

end
end QMC.Star
