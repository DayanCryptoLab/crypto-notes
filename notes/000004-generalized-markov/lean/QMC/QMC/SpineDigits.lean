module

public import QMC.Branches
public import QMC.Alternating

@[expose] public section

/-! Exact generators and canonical continued fractions along the all-R path. -/
namespace QMC.Markov
open QMC.Periodic

variable {k m n g p : ℕ}

/-- Numerator at depth t on the all-R path. The initial fraction is 0/1. -/
def numeratorB (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => (spineB k t).2 + numeratorB k t

/-- Digit list at depth m+1, starting with m copies of the pair [k-2,1]. -/
def wordB (k : ℕ) : ℕ → List ℕ
  | 0 => [k-1]
  | m+1 => (k-2) :: 1 :: wordB k m

theorem spineB_step (hk : 3 ≤ k) (t : ℕ) :
    (spineB k t).2 = (spineB k t).1 + (k-2) * numeratorB k t := by
  induction t with
  | zero => simp [spineB,numeratorB]
  | succ t ih =>
    change k * (spineB k t).2 - (spineB k t).1 =
      (spineB k t).2 + (k-2) * ((spineB k t).2 + numeratorB k t)
    apply Nat.sub_eq_of_eq_add
    have hk' : k-2+2 = k := by omega
    nlinarith only [ih,congrArg (· * (spineB k t).2) hk']

theorem spineB_next (hk : 3 ≤ k) (t : ℕ) :
    (spineB k (t+1)).2 = (spineB k t).2 + (k-2) * numeratorB k (t+1) :=
  spineB_step hk (t+1)

theorem spineB_invariant (hk : 3 ≤ k) (t : ℕ) :
    (spineB k t).2^2 =
      1 + (k-2)*(spineB k t).2*numeratorB k t + (k-2)*(numeratorB k t)^2 := by
  induction t with
  | zero => simp [spineB,numeratorB]
  | succ t ih =>
    rw [spineB_next hk,numeratorB]
    nlinarith only [ih]

theorem spineB_det (hk : 3 ≤ k) (t : ℕ) :
    (spineB k t).2 * numeratorB k (t+1) =
      1 + (spineB k (t+1)).2 * numeratorB k t := by
  rw [spineB_next hk,numeratorB]
  nlinarith only [spineB_invariant hk t]

theorem spineB_generator (hk : 3 ≤ k) (m : ℕ) :
    0 < numeratorB k (m+1) ∧ numeratorB k (m+1) < (spineB k (m+1)).2 ∧
    (spineB k (m+1)).1 * numeratorB k (m+1) ≡ 1 [MOD (spineB k (m+1)).2] := by
  obtain ⟨_,h₁,h₂,_⟩ := (spineB_path hk m).sorted hk
  have hn := h₁.trans h₂
  have hp := Nat.le_mul_of_pos_left (numeratorB k (m+1)) (show 0 < k-2 by omega)
  refine ⟨by rw [numeratorB]; omega, by rw [spineB_next hk]; omega, ?_⟩
  change ((spineB k m).2 * numeratorB k (m+1)) % (spineB k (m+1)).2 =
    1 % (spineB k (m+1)).2
  rw [spineB_det hk,Nat.add_mul_mod_self_left]

theorem spineB_half (hk : 4 ≤ k) (m : ℕ) :
    2 * numeratorB k (m+1) < (spineB k (m+1)).2 := by
  have hk' : 3 ≤ k := by omega
  obtain ⟨_,h₁,h₂,_⟩ := (spineB_path hk' m).sorted hk'
  have h := Nat.mul_le_mul_right (numeratorB k (m+1)) (show 2 ≤ k-2 by omega)
  rw [spineB_next hk']
  omega

private theorem leading_digit {c q r : ℕ} (hr : r < q) :
    digits (r + c*q) q = c :: digits q r := by
  have hq : 0 < q := by omega
  rw [digits,dite_eq_right hq.ne',Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt hr,
    zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]

theorem spineB_digits (hk : 3 ≤ k) (m : ℕ) :
    digits (spineB k (m+1)).2 (numeratorB k (m+1)) = wordB k m := by
  induction m with
  | zero =>
    simp [spineB,numeratorB,wordB]
    rw [digits, dite_eq_right (by decide : (1:ℕ) ≠ 0),Nat.div_one,Nat.mod_one,digits,dite_eq_left rfl]
  | succ m ih =>
    obtain ⟨hp,hp',_⟩ := spineB_generator hk m
    have ht : (spineB k (m+1)).2 < numeratorB k (m+1+1) := by rw [numeratorB]; omega
    have ht' : numeratorB k (m+1+1) = numeratorB k (m+1) + 1*(spineB k (m+1)).2 :=
      by rw [numeratorB,one_mul,add_comm]
    rw [spineB_next hk, leading_digit ht, ht', leading_digit hp', ih, wordB]

theorem spineB_length (hk : 3 ≤ k) (m : ℕ) :
    (digits (spineB k (m+1)).2 (numeratorB k (m+1))).length = 2*m+1 := by
  rw [spineB_digits hk]
  induction m with
  | zero => simp [wordB]
  | succ m ih => rw [wordB,List.length_cons,List.length_cons,ih]; omega

theorem spineB_alt (hk : 3 ≤ k) (m : ℕ) :
    alt (digits (spineB k (m+1)).2 (numeratorB k (m+1))) =
      -((k:ℤ)-3)*m - ((k:ℤ)-1) := by
  rw [spineB_digits hk]
  induction m with
  | zero => rw [wordB,alt,alt]; omega
  | succ m ih =>
    rw [wordB,alt,alt,ih, Nat.cast_add,Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ k)]
    norm_num
    ring

theorem spineB_digits_unique (hk : 3 ≤ k) (m : ℕ) (hg : g < (spineB k (m+1)).2)
    (h : (spineB k (m+1)).1 * g ≡ 1 [MOD (spineB k (m+1)).2]) :
    g = numeratorB k (m+1) ∧ digits (spineB k (m+1)).2 g = wordB k m := by
  obtain ⟨_,hp',hp⟩ := spineB_generator hk m
  have hc := (spineB_path hk (m+1)).coprime.2.2.symm
  have he := (Nat.ModEq.cancel_left_of_coprime hc (h.trans hp.symm)).eq_of_lt_of_lt hg hp'
  exact ⟨he,he.symm ▸ spineB_digits hk m⟩

end QMC.Markov
