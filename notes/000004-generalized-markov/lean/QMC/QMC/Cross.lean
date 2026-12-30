module

public import QMC.Correlation

@[expose] public section

/-! The reflected double sum. The map (i,j) ↦ (i-j,i+j)
has a parity obstruction only for even denominators. -/

namespace QMC.Star
open Finset QMC.Markov
noncomputable section

variable {n m g a : ℕ}

private lemma cross_reindex (hn : 0 < n) (g : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, b n 1 (diff n i j) * b n g (i+j)) =
      ∑ r ∈ range n, b n 1 r * ∑ j ∈ range n, b n g (r+2*j) := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm, sum_comm (f:=fun r j => b n 1 r * b n g (r+2*j))]
  apply sum_congr rfl
  intro j _
  rw [← shift hn j (fun i => b n 1 (diff n i j) * b n g (i+j))]
  apply sum_congr rfl
  intro r _
  have h : (j+r)%n ≡ j+r [MOD n] := Nat.mod_mod _ _
  have hd : diff n ((j+r)%n) j ≡ r [MOD n] := by
    refine (h.add_right (opp n j)).trans ?_
    rw [show j+r+opp n j = r+(j+opp n j) by omega]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (opp_add hn j)).add_left r
  have hs : (j+r)%n + j ≡ r + 2*j [MOD n] := by
    rw [show r+2*j = j+r+j by omega]
    exact h.add_right j
  rw [b_congr 1 hd,b_congr g hs]

private lemma b_scale_two (hm : 0<m) (g i : ℕ) :
    b (2*m) g (2*i) = b m g i := by
  unfold b t point
  rw [show g*(2*i)=2*(g*i) by ring, Nat.mul_mod_mul_left]
  push_cast
  field_simp

private lemma half_even (hm : 0<m) (hg : (2*m).Coprime g) :
    (∑ i ∈ range m, b (2*m) g (0 + 2*i)) = 1/(6*m) := by
  simp only [zero_add, b_scale_two hm]
  exact sum_b hm (hg.of_dvd_left (Nat.dvd_mul_left ..))

private lemma half_odd (hm : 0<m) (hg : (2*m).Coprime g) :
    (∑ i ∈ range m, b (2*m) g (1 + 2*i)) = -(1/(12*m)) := by
  have hs := sum_b (by omega : 0 < 2*m) hg
  rw [split_grid, sum_range_succ _ 1, sum_range_one, half_even hm hg] at hs
  push_cast at hs
  apply eq_sub_of_add_eq' at hs
  rw [hs]
  field_simp
  ring

private lemma double_stride (hm : 0<m) (g r i : ℕ) :
    (∑ j ∈ range (2*m), b (2*m) g (r + 2*i + 2*j)) =
      2 * ∑ j ∈ range m, b (2*m) g (r + 2*j) := by
  let f : ℕ → ℝ := fun j => b (2*m) g (r+2*j)
  have hs : (∑ j ∈ range m, b (2*m) g (r + 2*i + 2*j)) = ∑ j ∈ range m, f j := by
    rw [← shift hm i f]
    apply sum_congr rfl
    intro j _
    change b (2*m) g _ = b (2*m) g (r + 2*((i+j)%m))
    rw [add_assoc, ← mul_add]
    exact b_congr g (((show (i+j)%m ≡ i+j [MOD m] from Nat.mod_mod _ _).mul_left' 2).add_left r).symm
  have hd (j : ℕ) : b (2*m) g (r + 2*i + 2*(m+j)) = b (2*m) g (r + 2*i + 2*j) := by
    apply b_congr
    rw [show r+2*i+2*(m+j) = r+2*i+2*j+2*m by omega]
    exact Nat.add_mod_right ..
  conv => lhs; arg 1; rw [two_mul]
  rw [sum_range_add]
  simp_rw [hd]
  rw [hs,two_mul (∑ j ∈ range m, b (2*m) g (r + 2*j))]

private lemma cross_even (hm : 0<m) (hg : (2*m).Coprime g) :
    (∑ r ∈ range (2*m), b (2*m) 1 r * ∑ j ∈ range (2*m), b (2*m) g (r+2*j)) =
      1/(36*((2*m:ℕ):ℝ)^2) + 1/(4*((2*m:ℕ):ℝ)^2) := by
  rw [split_grid 2 m, sum_range_succ _ 1, sum_range_one]
  simp_rw [double_stride hm, ← Finset.sum_mul]
  rw [half_even hm hg, half_odd hm hg, half_even hm (Nat.coprime_one_right _),
    half_odd hm (Nat.coprime_one_right _)]
  push_cast
  field_simp
  ring

theorem cross (hn : 0<n) (hg : n.Coprime g) :
    (∑ i ∈ range n, ∑ j ∈ range n, b n 1 (diff n i j) * b n g (i+j)) =
      1/(36*(n:ℝ)^2) + (if 2 ∣ n then 1/(4*(n:ℝ)^2) else 0) := by
  rw [cross_reindex hn]
  split
  · rename_i he
    obtain ⟨m,rfl⟩ := he
    exact cross_even (by omega) hg
  · rename_i ho
    have hc : n.Coprime 2 := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
      rw [show n%2=1 by omega]
      decide
    have h (r : ℕ) : (∑ j ∈ range n, b n g (r+2*j)) = 1/(6*n) := by
      simpa only [b_mod, sum_b hn hg] using permute_grid hn hc r (b n g)
    simp_rw [h, ← Finset.sum_mul, sum_b hn (Nat.coprime_one_right _)]
    field_simp
    ring

end
end QMC.Star
