import ZagierDZ.MatrixA
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Section 5: Homogeneous Binary Polynomials, Slash Action, and Exact Identification `ker(A) ≅ W_{2m}^{cusp,+}`

We represent homogeneous polynomials `P(X, Y) = ∑_{d=0}^n a_d X^d Y^{n-d} ∈ Q[X, Y]_n`
with `n = 2m - 2` (even) by coefficient vectors `P : Fin (n + 1) → ℚ`.

We prove unconditionally in Lean 4 with zero `sorry`:
- `slash_eq_slashU`, `slash_eq_slashU2`, `op1UU2_eq_slash`:
  `op1UU2 n P = P + slash n 1 (-1) 1 0 P + slash n 0 (-1) 1 (-1) P`.
- **Lemma 5.2** (`sum_neg_one_pow_choose_mul_choose_A`, `_B`, `_C`): the three
  binomial-polynomial identities (A), (B), (C).
- **Lemma 5.3** (`lemma_5_1_op1UU2_antisymm`, `op1UU2_slashU`): for any `P ∈ V_n` with
  `P | S = -P`, `Q := op1UU2 n P` satisfies `Q | U = Q` and `Q d.rev = -Q d` (`Q | S = -Q`).
- **Lemma 5.4** (`lemma_5_2_gQ_even_coeff`): for antisymmetric `c ∈ Q^{m-2}`,
  `[t^{2s}] Q(1, 1 + t)` equals `0` (at `s = 0, m - 1`), `+(A c)_{2s + 1}` (for `1 ≤ s ≤ m - 2`),
  and `Q[2s]` for all `s ≤ m - 1`.
- **Lemma 5.5** (`lemma_5_3_op1UU2_eq_zero_of_even_zero`): if `n` is even, `P ∈ V_n` satisfies
  `P | S = -P`, and `Q := op1UU2 n P` vanishes on all even indices (`Q | R = -Q`), then `Q`
  satisfies `Q(x + y, y) = Q(x, y)` and `Q(0, 1) = 0`, forcing `Q = 0`.
- **Theorem 5.6** (`kerMatAEquivWCuspPlus`, `theorem_5_4_finrank_eq`): `c ↦ P_c` induces a
  `ℚ`-linear isomorphism `ker(matA m) ≃ₗ[ℚ] W_cusp_plus (2m - 2)` and hence equality of dimensions.
- **Proposition 5.7** (`eisenstein_mem_W_plus`): `X^n - Y^n ∈ W_plus n`.
-/

namespace ZagierDZ

open Polynomial

/-- Helper: `(d.rev).1 = n - d.1` for `d : Fin (n + 1)`. -/
lemma fin_val_rev {n : ℕ} (d : Fin (n + 1)) : d.rev.1 = n - d.1 := by
  simp only [Fin.val_rev]; omega

/-- Bijection `Fin.rev` as an `Equiv` on `Fin (n + 1)`. -/
def finRevEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- Exact slash action `(P | g)` on homogeneous degree-`n` binary polynomials
`P(X, Y) = ∑_{u=0}^n P(u) X^u Y^{n - u}` for `g = [[a, b], [c, d]]`:
`(P | g)(X, Y) = P(aX + bY, cX + dY)`. -/
def slash (n : ℕ) (a b c d : ℚ) (P : Fin (n + 1) → ℚ) : Fin (n + 1) → ℚ :=
  fun i =>
    ∑ u : Fin (n + 1),
      P u * ∑ p ∈ Finset.range (u.1 + 1), ∑ q ∈ Finset.range (n - u.1 + 1),
        if p + q = i.1 then
          (Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
            a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)
        else 0

/-- Closed form of `P | U` (`U = [[1, -1], [1, 0]]`):
for even `n`, `[X^d Y^{n-d}] P(X - Y, X) = (-1)^d ∑_u P(u) C(u, n - d)`. -/
def slashU (n : ℕ) (P : Fin (n + 1) → ℚ) : Fin (n + 1) → ℚ :=
  fun d =>
    (-1 : ℚ) ^ d.1 * ∑ u : Fin (n + 1), P u * (Nat.choose u.1 (n - d.1) : ℚ)

/-- Closed form of `P | U^2` (`U^2 = [[0, -1], [1, -1]]`):
`[X^d Y^{n-d}] P(-Y, X - Y) = (-1)^{n - d} ∑_u P(u) C(n - u, d)`. -/
def slashU2 (n : ℕ) (P : Fin (n + 1) → ℚ) : Fin (n + 1) → ℚ :=
  fun d =>
    (-1 : ℚ) ^ (n - d.1) * ∑ u : Fin (n + 1), P u * (Nat.choose (n - u.1) d.1 : ℚ)

/-- Operator `P ↦ P + P | U + P | U^2` on `V_n`. -/
def op1UU2 (n : ℕ) (P : Fin (n + 1) → ℚ) : Fin (n + 1) → ℚ :=
  fun d => P d + slashU n P d + slashU2 n P d

/-- For even `n` and `i ≤ n`, `(-1)^{n - i} = (-1)^i`. -/
lemma neg_one_pow_sub_even {n i : ℕ} (hn : Even n) (hi : i ≤ n) :
    (-1 : ℚ) ^ (n - i) = (-1 : ℚ) ^ i := by
  have h1 : Even (i + (n - i)) := by rwa [Nat.add_sub_of_le hi]
  have h2 : (-1 : ℚ) ^ (i + (n - i)) = 1 := h1.neg_one_pow
  rw [pow_add] at h2
  have hsq : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℚ) ^ (n - i)
      = (-1 : ℚ) ^ i * ((-1 : ℚ) ^ i * (-1 : ℚ) ^ (n - i)) := by rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℚ) ^ i := by rw [h2, mul_one]

/-- Exact equality `slash n 1 (-1) 1 0 P = slashU n P` for even `n`. -/
lemma slash_eq_slashU {n : ℕ} (hn : Even n) (P : Fin (n + 1) → ℚ) :
    slash n 1 (-1) 1 0 P = slashU n P := by
  ext i
  simp only [slash, slashU]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu_le : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
  have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
  have hinner : ∀ p ∈ Finset.range (u.1 + 1),
      ∑ q ∈ Finset.range (n - u.1 + 1),
        (if p + q = i.1 then
          (Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
            (1 : ℚ) ^ p * (-1 : ℚ) ^ (u.1 - p) * (1 : ℚ) ^ q * (0 : ℚ) ^ (n - u.1 - q)
        else 0) =
      if p + (n - u.1) = i.1 then
        (Nat.choose u.1 p : ℚ) * (1 : ℚ) ^ p * (-1 : ℚ) ^ (u.1 - p)
      else 0 := by
    intro p _
    rw [Finset.sum_eq_single (n - u.1)]
    · rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
      split_ifs <;> simp
    · intro q hq hne
      simp only [Finset.mem_range] at hq
      have hpos : n - u.1 - q ≠ 0 := by omega
      split_ifs
      · rw [zero_pow hpos]; ring
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have hsum_eq : ∑ p ∈ Finset.range (u.1 + 1), ∑ q ∈ Finset.range (n - u.1 + 1),
      (if p + q = i.1 then
        (Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
          (1 : ℚ) ^ p * (-1 : ℚ) ^ (u.1 - p) * (1 : ℚ) ^ q * (0 : ℚ) ^ (n - u.1 - q)
      else 0) =
      ∑ p ∈ Finset.range (u.1 + 1),
        if p + (n - u.1) = i.1 then
          (Nat.choose u.1 p : ℚ) * (1 : ℚ) ^ p * (-1 : ℚ) ^ (u.1 - p)
        else 0 := Finset.sum_congr rfl hinner
  rw [hsum_eq]
  by_cases hui : n - u.1 ≤ i.1
  · rw [Finset.sum_eq_single (i.1 - (n - u.1))]
    · have hadd : i.1 - (n - u.1) + (n - u.1) = i.1 := by omega
      simp only [hadd, ↓reduceIte]
      have hsub : u.1 - (i.1 - (n - u.1)) = n - i.1 := by omega
      have hsymm : Nat.choose u.1 (i.1 - (n - u.1)) = Nat.choose u.1 (n - i.1) := by
        rw [← Nat.choose_symm (by omega : i.1 - (n - u.1) ≤ u.1), hsub]
      have hs : (-1 : ℚ) ^ (n - i.1) = (-1 : ℚ) ^ i.1 := neg_one_pow_sub_even hn hi_le
      rw [hsymm, hsub, hs]; ring
    · intro p _ hne
      have hne' : p + (n - u.1) ≠ i.1 := by omega
      simp [hne']
    · intro h; simp only [Finset.mem_range] at h; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : u.1 < n - i.1)]
    simp only [Nat.cast_zero, mul_zero]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ => ?_)
    have hne' : p + (n - u.1) ≠ i.1 := by omega
    simp [hne']

/-- Exact equality `slash n 0 (-1) 1 (-1) P = slashU2 n P`. -/
lemma slash_eq_slashU2 (n : ℕ) (P : Fin (n + 1) → ℚ) :
    slash n 0 (-1) 1 (-1) P = slashU2 n P := by
  ext i
  simp only [slash, slashU2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single 0]
  · by_cases hqi : i.1 ≤ n - u.1
    · rw [Finset.sum_eq_single i.1]
      · have hadd : 0 + i.1 = i.1 := zero_add i.1
        simp only [hadd, ↓reduceIte]
        have hmul : (-1 : ℚ) ^ u.1 * (-1 : ℚ) ^ (n - u.1 - i.1) = (-1 : ℚ) ^ (n - i.1) := by
          rw [← pow_add]; congr 1; omega
        simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul,
          mul_one]
        rw [← hmul]; ring
      · intro q hq hne
        simp only [Finset.mem_range] at hq
        exact ite_eq_right_iff.mpr (fun h => absurd (zero_add q ▸ h) hne)
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - u.1 < i.1)]
      simp only [Nat.cast_zero, mul_zero]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q hq => ?_)
      simp only [Finset.mem_range] at hq
      exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
  · intro p hp hne
    simp only [Finset.mem_range] at hp
    have hp0 : 0 < p := Nat.pos_of_ne_zero hne
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs
    · rw [zero_pow (Nat.ne_of_gt hp0)]; ring
    · rfl
  · intro h; simp at h

/-- Linear map `V_n →ₗ[ℚ] V_n` given by `P ↦ P + P | U + P | U^2`. -/
def op1UU2Lin (n : ℕ) : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (n + 1) → ℚ) where
  toFun := op1UU2 n
  map_add' P Q := by
    ext d
    simp only [op1UU2, slashU, slashU2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r P := by
    ext d
    simp only [op1UU2, slashU, slashU2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg₂ (· + ·) (by ring) ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring

/-- Unified formula for `op1UU2 n P d` for even `n`. -/
lemma op1UU2_apply_even {n : ℕ} (hn : Even n) (P : Fin (n + 1) → ℚ) (d : Fin (n + 1)) :
    op1UU2 n P d =
      P d + (-1 : ℚ) ^ d.1 * ∑ u : Fin (n + 1),
        P u * ((Nat.choose u.1 (n - d.1) : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ)) := by
  have h1 : (-1 : ℚ) ^ (n - d.1) = (-1 : ℚ) ^ d.1 := neg_one_pow_sub_even hn (by omega)
  simp only [op1UU2, slashU, slashU2, h1]
  have hsum : ∑ u : Fin (n + 1), P u * ((Nat.choose u.1 (n - d.1) : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ)) =
      (∑ u : Fin (n + 1), P u * (Nat.choose u.1 (n - d.1) : ℚ)) +
      (∑ u : Fin (n + 1), P u * (Nat.choose (n - u.1) d.1 : ℚ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => mul_add _ _ _
  rw [hsum]
  ring

/-- Exact action `P + P | U + P | U^2` via `slash`. -/
theorem op1UU2_eq_slash {n : ℕ} (hn : Even n) (P : Fin (n + 1) → ℚ) (d : Fin (n + 1)) :
    op1UU2Lin n P d =
      P d + slash n 1 (-1) 1 0 P d + slash n 0 (-1) 1 (-1) P d := by
  change P d + slashU n P d + slashU2 n P d = _
  rw [slash_eq_slashU hn, slash_eq_slashU2]

/-- Predicate for `P : Fin (n + 1) → ℚ` to lie in the full even period space `W_{2m}^+`. -/
def IsWPlus (n : ℕ) (P : Fin (n + 1) → ℚ) : Prop :=
  (∀ d : Fin (n + 1), Odd d.1 → P d = 0) ∧
  (∀ d : Fin (n + 1), P d.rev = -P d) ∧
  op1UU2Lin n P = 0

/-- Full even period polynomial space `W_{2m}^+` as a `ℚ`-submodule of `Fin (n + 1) → ℚ`. -/
def W_plus (n : ℕ) : Submodule ℚ (Fin (n + 1) → ℚ) where
  carrier := { P | IsWPlus n P }
  zero_mem' := ⟨fun _ _ => rfl, fun d => by simp, map_zero (op1UU2Lin n)⟩
  add_mem' {P Q} hP hQ := ⟨fun d hd => by simp [hP.1 d hd, hQ.1 d hd],
    fun d => by simp [hP.2.1 d, hQ.2.1 d, add_comm], by rw [map_add, hP.2.2, hQ.2.2, add_zero]⟩
  smul_mem' r P hP := ⟨fun d hd => by simp [hP.1 d hd],
    fun d => by simp [hP.2.1 d], by rw [map_smul, hP.2.2, smul_zero]⟩

/-- Cuspidal even period polynomial space `W_n^{cusp, +} = {P ∈ W_n^+ : P(0, 1) = 0}` for all `n : ℕ`. -/
def W_cusp_plus (n : ℕ) : Submodule ℚ (Fin (n + 1) → ℚ) :=
  W_plus n ⊓ LinearMap.ker (LinearMap.proj (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))

/-- Unified cuspidal even period polynomial space `W_{2m}^{cusp, +}` in homogeneous degree `n = 2m - 2`
for every `m ≥ 1`. -/
def W_cusp_plus_all (m : ℕ) : Submodule ℚ (Fin (2 * m - 2 + 1) → ℚ) :=
  W_cusp_plus (2 * m - 2)

/-- At degree `n = 0` (weight `k = 2`, `m = 1`), antisymmetry `P(0) = -P(0)` forces `W_0^+ = ⊥`,
hence `W_0^{cusp, +} = ⊥`. -/
theorem W_cusp_plus_zero_eq_bot : W_cusp_plus 0 = ⊥ := by
  refine le_antisymm (fun P hP => ?_) bot_le
  rw [Submodule.mem_bot]
  have hanti := hP.1.2.1 ⟨0, Nat.zero_lt_succ 0⟩
  have hrev : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).rev = ⟨0, Nat.zero_lt_succ 0⟩ := by decide
  rw [hrev] at hanti
  have h0 : P ⟨0, Nat.zero_lt_succ 0⟩ = 0 := by linarith
  funext d
  have hd : d = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
  rw [hd, h0]; rfl

/-- At degree `n = 2` (weight `k = 4`, `m = 2`), every `P ∈ W_2^+` vanishes on odd indices (`P(1) = 0`),
is antisymmetric (`P(2) = -P(0)`), and vanishes at `0` when `P ∈ W_2^{cusp, +}`, forcing `W_2^{cusp, +} = ⊥`. -/
theorem W_cusp_plus_two_eq_bot : W_cusp_plus 2 = ⊥ := by
  refine le_antisymm (fun P hP => ?_) bot_le
  rw [Submodule.mem_bot]
  have hanti := hP.1.2.1
  have hP0 : P 0 = 0 := hP.2
  ext d
  fin_cases d
  · simpa using hP0
  · exact hP.1.1 ⟨1, by decide⟩ ⟨0, rfl⟩
  · have h2 : P 0 = -P 2 := hanti ⟨2, by decide⟩
    change P 2 = 0
    linarith

theorem W_cusp_plus_all_one_eq_bot : W_cusp_plus_all 1 = ⊥ := by
  simpa [W_cusp_plus_all] using W_cusp_plus_zero_eq_bot

theorem W_cusp_plus_all_two_eq_bot : W_cusp_plus_all 2 = ⊥ := by
  simpa [W_cusp_plus_all] using W_cusp_plus_two_eq_bot

/-- Predicate for `P : Fin (n + 1) → ℚ` to be even in each variable and antisymmetric under `X ↔ Y`. -/
def IsEvenAntisymm (n : ℕ) (P : Fin (n + 1) → ℚ) : Prop :=
  (∀ d : Fin (n + 1), Odd d.1 → P d = 0) ∧
  (∀ d : Fin (n + 1), P d.rev = -P d)

/-! ### Lemma 5.3: `Q = (1 + U + U^2) P` satisfies `Q(Y, X) = -Q(X, Y)` -/

/-- **Lemma 5.3(b)**: For any antisymmetric polynomial `P ∈ V_n` (`P | S = -P`),
`Q = op1UU2Lin n P` satisfies `Q d.rev = -Q d` (`Q | S = -Q`). -/
theorem lemma_5_1_op1UU2_antisymm {n : ℕ} (hn : Even n)
    {P : Fin (n + 1) → ℚ} (hP : ∀ d : Fin (n + 1), P d.rev = -P d) (d : Fin (n + 1)) :
    op1UU2Lin n P d.rev = -op1UU2Lin n P d := by
  change op1UU2 n P d.rev = -op1UU2 n P d
  rw [op1UU2_apply_even hn, op1UU2_apply_even hn]
  have hd_lt : d.1 ≤ n := Nat.lt_succ_iff.mp d.2
  have hsub : n - d.rev.1 = d.1 := by rw [fin_val_rev]; omega
  have hsub' : n - d.1 = d.rev.1 := (fin_val_rev d).symm
  have h1 : P d.rev = -P d := hP d
  have h2 : (-1 : ℚ) ^ d.rev.1 = (-1 : ℚ) ^ d.1 := by
    rw [← hsub']; exact neg_one_pow_sub_even hn hd_lt
  rw [h1, h2, hsub, hsub']
  have hsum : ∑ u : Fin (n + 1), P u * ((Nat.choose u.1 d.1 : ℚ) + (Nat.choose (n - u.1) d.rev.1 : ℚ)) =
      -(∑ u : Fin (n + 1), P u * ((Nat.choose u.1 d.rev.1 : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (finRevEquiv n) _ _ fun u => ?_
    simp only [finRevEquiv, Equiv.coe_fn_mk, hP u, fin_val_rev]
    have hsubu : n - (n - u.1) = u.1 := by have := Nat.lt_succ_iff.mp u.2; omega
    rw [hsubu]; ring
  rw [hsum]; ring

/-! ### Lemma 5.4: Exact Polynomial Identities for `[t^{2s}] Q(1, 1 + t)` -/

/-- Helper: `.coeff k` distributes over `Finset.sum`. -/
lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Helper: coefficient of `X^k` in `(1 + X)^m` is `Nat.choose m k`. -/
lemma coeff_one_add_X_pow' (m k : ℕ) :
    (((1 : ℚ[X]) + Polynomial.X) ^ m).coeff k = (Nat.choose m k : ℚ) := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add]
    cases k with
    | zero =>
      have h0 : (((1 : ℚ[X]) + Polynomial.X) ^ m * Polynomial.X).coeff 0 = 0 := by
        rw [coeff_mul_X_zero]
      rw [h0, add_zero, ih 0, Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one]
    | succ k =>
      have hk : (((1 : ℚ[X]) + Polynomial.X) ^ m * Polynomial.X).coeff (k + 1) =
          (((1 : ℚ[X]) + Polynomial.X) ^ m).coeff k := by
        rw [coeff_mul_X]
      rw [hk, ih k, ih (k + 1)]
      have hpas : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
        Nat.choose_succ_succ m k
      rw [hpas, Nat.cast_add]; ring

/-- Exact binomial-polynomial identity A:
for `u ≤ n`, `∑_{j=0}^n (-1)^j C(u, n - j) C(n - j, s) = (-1)^{n + u} δ_{u, s}`. -/
lemma sum_neg_one_pow_choose_mul_choose_A {n u s : ℕ} (hu : u ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ j * (Nat.choose u (n - j) : ℚ) * (Nat.choose (n - j) s : ℚ) =
      if u = s then (-1 : ℚ) ^ (n + u) else 0 := by
  let Q : ℚ[X] := ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : ℚ) ^ j * (Nat.choose u (n - j) : ℚ)) * (1 + Polynomial.X) ^ (n - j)
  have hcoeff : ∀ k, Q.coeff k =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j * (Nat.choose u (n - j) : ℚ) * (Nat.choose (n - j) k : ℚ) := by
    intro k
    rw [coeff_sum_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_one_add_X_pow']
  have hQ : Q = Polynomial.C ((-1 : ℚ) ^ (n + u)) * Polynomial.X ^ u := by
    have htrunc : Q = ∑ j ∈ Finset.Icc (n - u) n,
        Polynomial.C ((-1 : ℚ) ^ j * (Nat.choose u (n - j) : ℚ)) * (1 + Polynomial.X) ^ (n - j) := by
      simp only [Q]; symm
      refine Finset.sum_subset (fun j hj => by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega) ?_
      intro j hj hnot
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      have hgt : u < n - j := by
        by_contra hge
        have h1 : n < j := hnot (by omega)
        omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
    have hreidx : ∑ j ∈ Finset.Icc (n - u) n,
        Polynomial.C ((-1 : ℚ) ^ j * (Nat.choose u (n - j) : ℚ)) * (1 + Polynomial.X) ^ (n - j) =
        ∑ k ∈ Finset.range (u + 1),
          Polynomial.C ((-1 : ℚ) ^ n * (Nat.choose u k : ℚ)) * (-(1 + Polynomial.X)) ^ k := by
      refine Finset.sum_nbij' (fun j => n - j) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro k hk; simp only [Finset.mem_range] at hk; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hsign : (-1 : ℚ) ^ j = (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - j) := by
          have hsq : (-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ (n - j) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hmul : (-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          calc (-1 : ℚ) ^ j
              = (-1 : ℚ) ^ j * ((-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ (n - j)) := by rw [hsq, mul_one]
            _ = ((-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ (n - j) := by ring
            _ = (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - j) := by rw [hmul]
        have hneg : (-(1 + Polynomial.X) : ℚ[X]) ^ (n - j) =
            (-1 : ℚ[X]) ^ (n - j) * (1 + Polynomial.X) ^ (n - j) := by
          rw [← neg_one_mul, mul_pow]
        have hC1 : (-1 : ℚ[X]) = Polynomial.C (-1 : ℚ) := by simp
        rw [hsign, mul_comm ((-1 : ℚ) ^ n), mul_assoc, map_mul, hneg, map_mul, hC1, ← map_pow]
        ring
    rw [htrunc, hreidx]
    have hbin : ∑ k ∈ Finset.range (u + 1),
        Polynomial.C ((-1 : ℚ) ^ n * (Nat.choose u k : ℚ)) * (-(1 + Polynomial.X)) ^ k =
        Polynomial.C ((-1 : ℚ) ^ n) * (-(1 + Polynomial.X) + 1) ^ u := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, map_mul, map_natCast]; ring
    have hsimp : (-(1 + Polynomial.X) + 1 : ℚ[X]) = -Polynomial.X := by ring
    have hneg : (-Polynomial.X : ℚ[X]) ^ u = Polynomial.C ((-1 : ℚ) ^ u) * Polynomial.X ^ u := by
      rw [neg_pow]
      have h1 : (-1 : ℚ[X]) = Polynomial.C (-1 : ℚ) := by simp
      rw [h1, ← map_pow]
    rw [hbin, hsimp, hneg, ← mul_assoc, ← map_mul, ← pow_add]
  conv_lhs => rw [← hcoeff s, hQ, coeff_C_mul, coeff_X_pow]
  by_cases hus : u = s
  · subst hus; simp
  · have hsu : s ≠ u := Ne.symm hus
    simp [hus, hsu]

/-- Exact binomial-polynomial identity B:
for `w ≤ n`, `∑_{j=0}^w (-1)^j C(w, j) C(n - j, s) = if w ≤ s then C(n - w, s - w) else 0`. -/
lemma sum_neg_one_pow_choose_mul_choose_B {n w s : ℕ} (hw : w ≤ n) :
    ∑ j ∈ Finset.range (w + 1),
      (-1 : ℚ) ^ j * (Nat.choose w j : ℚ) * (Nat.choose (n - j) s : ℚ) =
      if w ≤ s then (Nat.choose (n - w) (s - w) : ℚ) else 0 := by
  let Q : ℚ[X] := ∑ j ∈ Finset.range (w + 1),
    Polynomial.C ((-1 : ℚ) ^ j * (Nat.choose w j : ℚ)) * (1 + Polynomial.X) ^ (n - j)
  have hcoeff : ∀ k, Q.coeff k =
      ∑ j ∈ Finset.range (w + 1),
        (-1 : ℚ) ^ j * (Nat.choose w j : ℚ) * (Nat.choose (n - j) k : ℚ) := by
    intro k
    rw [coeff_sum_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_one_add_X_pow']
  have hQ : Q = Polynomial.X ^ w * (1 + Polynomial.X) ^ (n - w) := by
    have hsum : Q = (1 + Polynomial.X) ^ (n - w) *
        ∑ j ∈ Finset.range (w + 1),
          (1 + Polynomial.X) ^ (w - j) * (-1 : ℚ[X]) ^ j * (Nat.choose w j : ℚ[X]) := by
      simp only [Q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : n - j = n - w + (w - j) := by omega
      rw [hexp, pow_add, map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    rw [hsum]
    have hbin : ∑ j ∈ Finset.range (w + 1),
        (1 + Polynomial.X) ^ (w - j) * (-1 : ℚ[X]) ^ j * (Nat.choose w j : ℚ[X]) =
        ((1 + Polynomial.X) + (-1 : ℚ[X])) ^ w := by
      rw [← Finset.sum_range_reflect, add_pow]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub : w + 1 - 1 - j = w - j := by omega
      have hsub2 : w - (w - j) = j := by omega
      rw [hsub, hsub2, Nat.choose_symm (by omega : j ≤ w)]
    have hxp : ((1 + Polynomial.X) + (-1 : ℚ[X])) = Polynomial.X := by ring
    rw [hbin, hxp]; ring
  conv_lhs => rw [← hcoeff s, hQ, mul_comm, coeff_mul_X_pow']
  by_cases hws : w ≤ s
  · simp [hws, coeff_one_add_X_pow']
  · simp [hws]

/-- Exact binomial-polynomial identity C (used for `slashU (slashU2 P) = P`):
`∑_{j=0}^w (-1)^j C(w, j) C(j, s) = if w = s then (-1)^w else 0`. -/
lemma sum_neg_one_pow_choose_mul_choose_C (w s : ℕ) :
    ∑ j ∈ Finset.range (w + 1),
      (-1 : ℚ) ^ j * (Nat.choose w j : ℚ) * (Nat.choose j s : ℚ) =
      if w = s then (-1 : ℚ) ^ w else 0 := by
  let Q : ℚ[X] := ∑ j ∈ Finset.range (w + 1),
    Polynomial.C ((-1 : ℚ) ^ j * (Nat.choose w j : ℚ)) * (1 + Polynomial.X) ^ j
  have hcoeff : ∀ k, Q.coeff k =
      ∑ j ∈ Finset.range (w + 1),
        (-1 : ℚ) ^ j * (Nat.choose w j : ℚ) * (Nat.choose j k : ℚ) := by
    intro k
    rw [coeff_sum_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_one_add_X_pow']
  have hQ : Q = Polynomial.C ((-1 : ℚ) ^ w) * Polynomial.X ^ w := by
    have h1 : Q = (1 - (1 + Polynomial.X)) ^ w := by
      have hneg : (1 - (1 + Polynomial.X) : ℚ[X]) = (-(1 + Polynomial.X) + 1) := by ring
      rw [hneg, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow : (-(1 + Polynomial.X) : ℚ[X]) ^ j = (-1 : ℚ[X]) ^ j * (1 + Polynomial.X) ^ j := by
        rw [← neg_one_mul, mul_pow]
      rw [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast, hpow]; ring
    have h2 : (1 - (1 + Polynomial.X) : ℚ[X]) = -Polynomial.X := by ring
    rw [h1, h2, neg_pow]
    have hc1 : (-1 : ℚ[X]) = Polynomial.C (-1 : ℚ) := by simp
    rw [hc1, ← map_pow]
  conv_lhs => rw [← hcoeff s, hQ, coeff_C_mul, coeff_X_pow]
  by_cases hws : w = s
  · subst hws; simp
  · have hsw : s ≠ w := Ne.symm hws
    simp [hws, hsw]

/-- Composition `slashU ∘ slashU = slashU2` on `V_n` for even `n`
(reflecting `U^2 = [[0, -1], [1, -1]]`), deduced directly from Identity B. -/
lemma slashU_slashU {n : ℕ} (hn : Even n) (P : Fin (n + 1) → ℚ) (d : Fin (n + 1)) :
    slashU n (slashU n P) d = slashU2 n P d := by
  simp only [slashU, slashU2]
  have hinner : ∑ k : Fin (n + 1),
      ((-1 : ℚ) ^ k.1 * ∑ u : Fin (n + 1), P u * (Nat.choose u.1 (n - k.1) : ℚ)) *
        (Nat.choose k.1 (n - d.1) : ℚ) =
      ∑ u : Fin (n + 1), P u *
        ∑ k : Fin (n + 1), (-1 : ℚ) ^ k.1 * (Nat.choose u.1 (n - k.1) : ℚ) *
          (Nat.choose k.1 (n - d.1) : ℚ) := by
    have hstep : ∀ k : Fin (n + 1),
        ((-1 : ℚ) ^ k.1 * ∑ u : Fin (n + 1), P u * (Nat.choose u.1 (n - k.1) : ℚ)) *
          (Nat.choose k.1 (n - d.1) : ℚ) =
        ∑ u : Fin (n + 1), P u * ((-1 : ℚ) ^ k.1 * (Nat.choose u.1 (n - k.1) : ℚ) *
          (Nat.choose k.1 (n - d.1) : ℚ)) := by
      intro k; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hinner, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu_le : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
  have hB_range := sum_neg_one_pow_choose_mul_choose_B (n := n) (w := u.1) (s := n - d.1) hu_le
  have hB_sub : ∑ j ∈ Finset.range (u.1 + 1), (-1 : ℚ) ^ j * (Nat.choose u.1 j : ℚ) *
      (Nat.choose (n - j) (n - d.1) : ℚ) =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (Nat.choose u.1 j : ℚ) *
      (Nat.choose (n - j) (n - d.1) : ℚ) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hu_le)) fun j hj hnot => ?_
    simp only [Finset.mem_range] at hj hnot
    rw [Nat.choose_eq_zero_of_lt (by omega : u.1 < j), Nat.cast_zero, mul_zero, zero_mul]
  have hB_fin : ∑ k : Fin (n + 1), (-1 : ℚ) ^ k.1 * (Nat.choose u.1 (n - k.1) : ℚ) *
      (Nat.choose k.1 (n - d.1) : ℚ) =
      if u.1 ≤ n - d.1 then (Nat.choose (n - u.1) (n - d.1 - u.1) : ℚ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℚ) ^ k * (Nat.choose u.1 (n - k) : ℚ) *
      (Nat.choose k (n - d.1) : ℚ)), ← Finset.sum_range_reflect]
    have hrefl : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n + 1 - 1 - k) * (Nat.choose u.1 (n - (n + 1 - 1 - k)) : ℚ) *
          (Nat.choose (n + 1 - 1 - k) (n - d.1) : ℚ) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j * (Nat.choose u.1 j : ℚ) * (Nat.choose (n - j) (n - d.1) : ℚ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have h1 : n + 1 - 1 - k = n - k := by omega
      have h2 : n - (n - k) = k := by omega
      have h3 : (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ k :=
        neg_one_pow_sub_even hn (by omega)
      rw [h1, h2, h3]
    rw [hrefl, ← hB_sub, hB_range]
  rw [hB_fin]
  by_cases hud : u.1 ≤ n - d.1
  · simp only [hud, ↓reduceIte]
    have hsign : (-1 : ℚ) ^ d.1 = (-1 : ℚ) ^ (n - d.1) :=
      (neg_one_pow_sub_even hn (Nat.lt_succ_iff.mp d.2)).symm
    have hch : Nat.choose (n - u.1) (n - d.1 - u.1) = Nat.choose (n - u.1) d.1 := by
      have heq : n - u.1 - d.1 = n - d.1 - u.1 := by
        have := Nat.lt_succ_iff.mp d.2; omega
      rw [← heq, Nat.choose_symm (by omega : d.1 ≤ n - u.1)]
    rw [hsign, hch]
  · simp only [hud, ↓reduceIte]
    have hzero : Nat.choose (n - u.1) d.1 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero]; simp

/-- Composition `slashU ∘ slashU2 = id` on `V_n` for even `n`
(reflecting `U^3 = -I`), deduced directly from Identity C. -/
lemma slashU_slashU2 {n : ℕ} (hn : Even n) (P : Fin (n + 1) → ℚ) (d : Fin (n + 1)) :
    slashU n (slashU2 n P) d = P d := by
  simp only [slashU, slashU2]
  have hinner : ∑ k : Fin (n + 1),
      ((-1 : ℚ) ^ (n - k.1) * ∑ u : Fin (n + 1), P u * (Nat.choose (n - u.1) k.1 : ℚ)) *
        (Nat.choose k.1 (n - d.1) : ℚ) =
      ∑ u : Fin (n + 1), P u *
        ∑ k : Fin (n + 1), (-1 : ℚ) ^ k.1 * (Nat.choose (n - u.1) k.1 : ℚ) *
          (Nat.choose k.1 (n - d.1) : ℚ) := by
    have hstep : ∀ k : Fin (n + 1),
        ((-1 : ℚ) ^ (n - k.1) * ∑ u : Fin (n + 1), P u * (Nat.choose (n - u.1) k.1 : ℚ)) *
          (Nat.choose k.1 (n - d.1) : ℚ) =
        ∑ u : Fin (n + 1), P u * ((-1 : ℚ) ^ k.1 * (Nat.choose (n - u.1) k.1 : ℚ) *
          (Nat.choose k.1 (n - d.1) : ℚ)) := by
      intro k; rw [Finset.mul_sum, Finset.sum_mul]
      have hk : (-1 : ℚ) ^ (n - k.1) = (-1 : ℚ) ^ k.1 :=
        neg_one_pow_sub_even hn (Nat.lt_succ_iff.mp k.2)
      rw [hk]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hinner, Finset.mul_sum]
  rw [Finset.sum_eq_single d]
  · have hd_le : d.1 ≤ n := Nat.lt_succ_iff.mp d.2
    have hC_range := sum_neg_one_pow_choose_mul_choose_C (n - d.1) (n - d.1)
    have hC_sub : ∑ k ∈ Finset.range (n - d.1 + 1), (-1 : ℚ) ^ k * (Nat.choose (n - d.1) k : ℚ) *
        (Nat.choose k (n - d.1) : ℚ) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (Nat.choose (n - d.1) k : ℚ) *
        (Nat.choose k (n - d.1) : ℚ) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le n d.1))) fun k hk hnot => ?_
      simp only [Finset.mem_range] at hk hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : n - d.1 < k), Nat.cast_zero, mul_zero, zero_mul]
    have hC_full : ∑ k : Fin (n + 1), (-1 : ℚ) ^ k.1 * (Nat.choose (n - d.1) k.1 : ℚ) *
        (Nat.choose k.1 (n - d.1) : ℚ) = (-1 : ℚ) ^ (n - d.1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℚ) ^ k * (Nat.choose (n - d.1) k : ℚ) *
        (Nat.choose k (n - d.1) : ℚ)), ← hC_sub, hC_range]
      simp
    have hsign : (-1 : ℚ) ^ d.1 * (-1 : ℚ) ^ (n - d.1) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hd_le]
      exact hn.neg_one_pow
    calc (-1 : ℚ) ^ d.1 * (P d * ∑ k : Fin (n + 1),
            (-1 : ℚ) ^ k.1 * (Nat.choose (n - d.1) k.1 : ℚ) * (Nat.choose k.1 (n - d.1) : ℚ))
        = (-1 : ℚ) ^ d.1 * (P d * (-1 : ℚ) ^ (n - d.1)) := by rw [hC_full]
      _ = P d * ((-1 : ℚ) ^ d.1 * (-1 : ℚ) ^ (n - d.1)) := by ring
      _ = P d := by rw [hsign, mul_one]
  · intro u _ hne
    have hu_le : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
    have hC_range := sum_neg_one_pow_choose_mul_choose_C (n - u.1) (n - d.1)
    have hneq : n - u.1 ≠ n - d.1 := by
      have := Nat.lt_succ_iff.mp d.2
      intro h; exact hne (Fin.ext (by omega))
    have hC_sub : ∑ k ∈ Finset.range (n - u.1 + 1), (-1 : ℚ) ^ k * (Nat.choose (n - u.1) k : ℚ) *
        (Nat.choose k (n - d.1) : ℚ) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (Nat.choose (n - u.1) k : ℚ) *
        (Nat.choose k (n - d.1) : ℚ) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le n u.1))) fun k hk hnot => ?_
      simp only [Finset.mem_range] at hk hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : n - u.1 < k), Nat.cast_zero, mul_zero, zero_mul]
    have hC_full : ∑ k : Fin (n + 1), (-1 : ℚ) ^ k.1 * (Nat.choose (n - u.1) k.1 : ℚ) *
        (Nat.choose k.1 (n - d.1) : ℚ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℚ) ^ k * (Nat.choose (n - u.1) k : ℚ) *
        (Nat.choose k (n - d.1) : ℚ)), ← hC_sub, hC_range]
      simp [hneq]
    rw [hC_full]; simp
  · intro h; exact absurd (Finset.mem_univ d) h

/-- `U`-invariance of `Q = P + P | U + P | U^2` for even `n`. -/
lemma op1UU2_slashU {n : ℕ} (hn : Even n) (P : Fin (n + 1) → ℚ) (d : Fin (n + 1)) :
    slashU n (op1UU2Lin n P) d = op1UU2Lin n P d := by
  have hadd : ∀ A B : Fin (n + 1) → ℚ, slashU n (fun k => A k + B k) d = slashU n A d + slashU n B d := by
    intro A B; simp only [slashU, add_mul, Finset.sum_add_distrib, mul_add]
  change slashU n (fun k => P k + slashU n P k + slashU2 n P k) d =
    P d + slashU n P d + slashU2 n P d
  rw [hadd, hadd, slashU_slashU hn, slashU_slashU2 hn]; ring

/-- Combining Identities A and B: for even `n` and even-in-each-variable `P`,
`∑_{j=0}^n (op1UU2Lin n P j) * C(n - j, s) = P(s) + ∑_u P(u) [if n - u ≤ s then C(u, s - (n - u)) else 0] + ∑_u P(u) C(n - u, s)`. -/
lemma sum_Q_choose_eq {n : ℕ} (hn : Even n)
    {P : Fin (n + 1) → ℚ} (hPeven : ∀ d : Fin (n + 1), Odd d.1 → P d = 0) (s : ℕ) :
    ∑ j : Fin (n + 1), op1UU2Lin n P j * (Nat.choose (n - j.1) s : ℚ) =
      (if h : s ≤ n then P ⟨s, by omega⟩ else 0)
      + (∑ u : Fin (n + 1), if n - u.1 ≤ s then P u * (Nat.choose u.1 (s - (n - u.1)) : ℚ) else 0)
      + ∑ u : Fin (n + 1), P u * (Nat.choose (n - u.1) s : ℚ) := by
  have hQ : ∀ j : Fin (n + 1), op1UU2Lin n P j =
      P j + (-1 : ℚ) ^ j.1 * ∑ u : Fin (n + 1),
        P u * ((Nat.choose u.1 (n - j.1) : ℚ) + (Nat.choose (n - u.1) j.1 : ℚ)) :=
    fun j => op1UU2_apply_even hn P j
  simp_rw [hQ, add_mul, Finset.sum_add_distrib]
  have hsplit : ∑ j : Fin (n + 1), (-1 : ℚ) ^ j.1 *
      (∑ u : Fin (n + 1), P u * ((Nat.choose u.1 (n - j.1) : ℚ) + (Nat.choose (n - u.1) j.1 : ℚ))) *
      (Nat.choose (n - j.1) s : ℚ) =
      ∑ u : Fin (n + 1), P u * ∑ j : Fin (n + 1),
        ((-1 : ℚ) ^ j.1 * (Nat.choose u.1 (n - j.1) : ℚ) * (Nat.choose (n - j.1) s : ℚ) +
         (-1 : ℚ) ^ j.1 * (Nat.choose (n - u.1) j.1 : ℚ) * (Nat.choose (n - j.1) s : ℚ)) := by
    have hstep : ∀ j : Fin (n + 1),
        (-1 : ℚ) ^ j.1 * (∑ u : Fin (n + 1), P u * ((Nat.choose u.1 (n - j.1) : ℚ) + (Nat.choose (n - u.1) j.1 : ℚ))) *
          (Nat.choose (n - j.1) s : ℚ) =
        ∑ u : Fin (n + 1), P u * ((-1 : ℚ) ^ j.1 * (Nat.choose u.1 (n - j.1) : ℚ) * (Nat.choose (n - j.1) s : ℚ) +
          (-1 : ℚ) ^ j.1 * (Nat.choose (n - u.1) j.1 : ℚ) * (Nat.choose (n - j.1) s : ℚ)) := by
      intro j; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hsplit]
  have hA : ∀ u : Fin (n + 1),
      ∑ j : Fin (n + 1), (-1 : ℚ) ^ j.1 * (Nat.choose u.1 (n - j.1) : ℚ) * (Nat.choose (n - j.1) s : ℚ) =
      if u.1 = s then (-1 : ℚ) ^ (n + u.1) else 0 := by
    intro u
    rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℚ) ^ j * (Nat.choose u.1 (n - j) : ℚ) * (Nat.choose (n - j) s : ℚ))]
    exact sum_neg_one_pow_choose_mul_choose_A (Nat.lt_succ_iff.mp u.2)
  have hB : ∀ u : Fin (n + 1),
      ∑ j : Fin (n + 1), (-1 : ℚ) ^ j.1 * (Nat.choose (n - u.1) j.1 : ℚ) * (Nat.choose (n - j.1) s : ℚ) =
      if n - u.1 ≤ s then (Nat.choose u.1 (s - (n - u.1)) : ℚ) else 0 := by
    intro u
    rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℚ) ^ j * (Nat.choose (n - u.1) j : ℚ) * (Nat.choose (n - j) s : ℚ))]
    have h1 := sum_neg_one_pow_choose_mul_choose_B (n := n) (w := n - u.1) (s := s) (Nat.sub_le n u.1)
    have hsub : n - (n - u.1) = u.1 := Nat.sub_sub_self (Nat.lt_succ_iff.mp u.2)
    rw [hsub] at h1
    have hB_sub : ∑ j ∈ Finset.range (n - u.1 + 1), (-1 : ℚ) ^ j * (Nat.choose (n - u.1) j : ℚ) * (Nat.choose (n - j) s : ℚ) =
        ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (Nat.choose (n - u.1) j : ℚ) * (Nat.choose (n - j) s : ℚ) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le n u.1))) fun j hj hnot => ?_
      simp only [Finset.mem_range] at hj hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : n - u.1 < j), Nat.cast_zero, mul_zero, zero_mul]
    rw [← hB_sub, h1]
  simp_rw [Finset.sum_add_distrib, hA, hB]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hterm1 : ∑ u : Fin (n + 1), P u * (if u.1 = s then (-1 : ℚ) ^ (n + u.1) else 0) =
      if h : s ≤ n then P ⟨s, by omega⟩ else 0 := by
    by_cases hs : s ≤ n
    · simp only [hs, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨s, by omega⟩ : Fin (n + 1))]
      · simp only [↓reduceIte]
        by_cases hse : Even s
        · have hev : Even (n + s) := by
            rcases hn with ⟨k, rfl⟩; rcases hse with ⟨j, rfl⟩; exact ⟨k + j, by omega⟩
          rw [hev.neg_one_pow, mul_one]
        · have hsodd : Odd s := Nat.not_even_iff_odd.mp hse
          rw [hPeven ⟨s, by omega⟩ hsodd, zero_mul]
      · intro u _ hne; simp [show u.1 ≠ s from fun h => hne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hs, ↓reduceDIte]
      refine Finset.sum_eq_zero fun u _ => ?_
      have : u.1 ≠ s := by omega
      simp [this]
  rw [hterm1]
  have hmul_ite : ∑ u : Fin (n + 1), P u * (if n - u.1 ≤ s then (Nat.choose u.1 (s - (n - u.1)) : ℚ) else 0) =
      ∑ u : Fin (n + 1), if n - u.1 ≤ s then P u * (Nat.choose u.1 (s - (n - u.1)) : ℚ) else 0 :=
    Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [hmul_ite]
  ring

/-- Helper: for `k ≤ n` and `s ≤ n`, `(if n - k ≤ s then C(k, s - (n - k)) else 0) = C(k, n - s)`. -/
lemma if_sub_choose_eq_choose_sub {n k s : ℕ} (hk : k ≤ n) (hs : s ≤ n) :
    (if n - k ≤ s then (Nat.choose k (s - (n - k)) : ℚ) else 0) =
      (Nat.choose k (n - s) : ℚ) := by
  by_cases hle : n - k ≤ s
  · simp only [hle, ↓reduceIte]
    by_cases hns : n - s ≤ k
    · have heq : k - (n - s) = s - (n - k) := by omega
      rw [← heq, Nat.choose_symm hns]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < n - s),
        Nat.choose_eq_zero_of_lt (by omega : k < s - (n - k))]
  · simp only [hle, ↓reduceIte]
    rw [Nat.choose_eq_zero_of_lt (by omega : k < n - s), Nat.cast_zero]

/-- The polynomial `P_c(X, Y)` in `V_n` (`n = 2m - 2`) associated to `c ∈ Q^{m-2}`:
`P_c(X, Y) = ∑_{j=0}^{m-3} c_{2j+3} X^{2j+2} Y^{2m - 4 - 2j}`. -/
def P_c {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ) : Fin (2 * m - 1) → ℚ :=
  fun d =>
    if h : 2 ≤ d.1 ∧ d.1 ≤ 2 * m - 4 ∧ d.1 % 2 = 0 then
      c ⟨(d.1 - 2) / 2, by omega⟩
    else 0

/-- `P_c` reindexed to `Fin ((2 * m - 2) + 1)`. -/
def PcVec {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ) : Fin ((2 * m - 2) + 1) → ℚ :=
  fun d => P_c hm c ⟨d.1, by omega⟩

lemma PcVec_zero {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ) :
    PcVec hm c ⟨0, by omega⟩ = 0 := by
  simp [PcVec, P_c]

lemma PcVec_last {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ) :
    PcVec hm c ⟨2 * m - 2, by omega⟩ = 0 := by
  simp only [PcVec, P_c]
  rw [dite_eq_right_iff]; intro h; omega

lemma PcVec_odd {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ)
    (d : Fin ((2 * m - 2) + 1)) (hd : Odd d.1) : PcVec hm c d = 0 := by
  simp only [PcVec, P_c]
  rw [dite_eq_right_iff]
  intro ⟨_, _, hev⟩
  have := Nat.odd_iff.mp hd
  omega

lemma PcVec_apply_oddIdx {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ) (i : Fin (m - 2)) :
    PcVec hm c ⟨oddIdx m i - 1, by have := oddIdx_lt hm i; simp only [oddIdx]; omega⟩ = c i := by
  have hcond : 2 ≤ oddIdx m i - 1 ∧ oddIdx m i - 1 ≤ 2 * m - 4 ∧ (oddIdx m i - 1) % 2 = 0 := by
    simp only [oddIdx]; omega
  simp only [PcVec, P_c, hcond, and_self, ↓reduceDIte]
  congr 1; ext; simp only [oddIdx]; omega

lemma PcVec_isEvenAntisymm_of_antisymm {m : ℕ} (hm : 3 ≤ m)
    {c : Fin (m - 2) → ℚ} (hanti : ∀ i, c (revIdx m i) = -c i) :
    IsEvenAntisymm (2 * m - 2) (PcVec hm c) := by
  refine ⟨fun d hd => PcVec_odd hm c d hd, fun d => ?_⟩
  simp only [PcVec]
  have hrev : d.rev.1 = 2 * m - 2 - d.1 := by rw [fin_val_rev]
  change P_c hm c ⟨d.rev.1, by omega⟩ = -P_c hm c ⟨d.1, by omega⟩
  by_cases hrange : 2 ≤ d.1 ∧ d.1 ≤ 2 * m - 4 ∧ d.1 % 2 = 0
  · have hrange' : 2 ≤ d.rev.1 ∧ d.rev.1 ≤ 2 * m - 4 ∧ d.rev.1 % 2 = 0 := by omega
    simp only [P_c, hrange, hrange', and_self, ↓reduceDIte]
    let i : Fin (m - 2) := ⟨(d.1 - 2) / 2, by omega⟩
    have hi_rev : (⟨(d.rev.1 - 2) / 2, by omega⟩ : Fin (m - 2)) = revIdx m i := by
      ext; simp only [i, revIdx]; omega
    rw [hi_rev, hanti i]
  · have hnot' : ¬ (2 ≤ d.rev.1 ∧ d.rev.1 ≤ 2 * m - 4 ∧ d.rev.1 % 2 = 0) := by omega
    simp only [P_c]
    rw [dite_eq_right_iff.mpr (fun h => absurd h hrange),
      dite_eq_right_iff.mpr (fun h => absurd h hnot'), neg_zero]

/-- Reduce any weighted sum over `Fin ((2 * m - 2) + 1)` with weight `PcVec hm c u`
to a sum over `j : Fin (m - 2)` at `u = 2 * j.1 + 2`. -/
lemma sum_PcVec_eq_sum_fin {m : ℕ} (hm : 3 ≤ m)
    {c : Fin (m - 2) → ℚ} (_hanti : ∀ i, c (revIdx m i) = -c i) (f : ℕ → ℚ) :
    ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u * f u.1 =
      ∑ j : Fin (m - 2), c j * f (2 * j.1 + 2) := by
  let S : Finset (Fin ((2 * m - 2) + 1)) :=
    Finset.univ.filter fun u => 2 ≤ u.1 ∧ u.1 ≤ 2 * m - 4 ∧ u.1 % 2 = 0
  have hsub : ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u * f u.1 =
      ∑ u ∈ S, PcVec hm c u * f u.1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hP0 : PcVec hm c u = 0 := by
      simp only [PcVec, P_c, dite_eq_right_iff]; intro h; exact absurd h hu
    rw [hP0, zero_mul]
  rw [hsub]
  symm
  refine Finset.sum_nbij (fun j : Fin (m - 2) => (⟨2 * j.1 + 2, by omega⟩ : Fin ((2 * m - 2) + 1)))
    ?_ ?_ ?_ ?_
  · intro j _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro j1 _ j2 _ h
    ext; have := congrArg Fin.val h; dsimp at this; omega
  · intro u hu
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
    exact ⟨⟨(u.1 - 2) / 2, by omega⟩, by ext; dsimp; omega⟩
  · intro j _
    have hval : PcVec hm c ⟨2 * j.1 + 2, by omega⟩ = c j := PcVec_apply_oddIdx hm c j
    rw [hval]

/-- Bijection `revIdx m` as an `Equiv` on `Fin (m - 2)`. -/
def revIdxEquiv (m : ℕ) : Fin (m - 2) ≃ Fin (m - 2) where
  toFun := revIdx m
  invFun := revIdx m
  left_inv := revIdx_involutive m
  right_inv := revIdx_involutive m

/-- **Lemma 5.4 (Exact even-power coefficients of `Q(1, 1 + t)`)**:
For any antisymmetric `c ∈ Q^{m-2}`, letting `Q := op1UU2Lin (2 * m - 2) (PcVec hm c)` and
`gQ(t) := Q(1, 1 + t) = ∑_j Q(j.rev) (1 + t)^j`:
- for `s = 0` and `s = m - 1`, `gQ.coeff (2 * s) = 0`;
- for `1 ≤ s ≤ m - 2`, `gQ.coeff (2 * s) = +((matA m).mulVec c) ⟨s - 1, _⟩`;
- moreover, for every `d : Fin ((2 * m - 2) + 1)` with `Even d.1`, `gQ.coeff d.1 = Q d`. -/
theorem lemma_5_2_gQ_even_coeff {m : ℕ} (hm : 3 ≤ m)
    {c : Fin (m - 2) → ℚ} (hanti : ∀ i, c (revIdx m i) = -c i) :
    let Q := op1UU2Lin (2 * m - 2) (PcVec hm c)
    let gQ : ℚ[X] := ∑ j : Fin ((2 * m - 2) + 1),
      Polynomial.C (Q j.rev) * (1 + Polynomial.X) ^ j.1
    (∀ s : ℕ, s = 0 ∨ s = m - 1 → gQ.coeff (2 * s) = 0) ∧
    (∀ s : ℕ, (hs1 : 1 ≤ s) → (hs2 : s ≤ m - 2) →
      gQ.coeff (2 * s) = ((matA m).mulVec c) ⟨s - 1, by omega⟩) ∧
    (∀ d : Fin ((2 * m - 2) + 1), Even d.1 → gQ.coeff d.1 = Q d) := by
  intro Q gQ
  have hn_even : Even (2 * m - 2) := ⟨m - 1, by omega⟩
  have hP_EA : IsEvenAntisymm (2 * m - 2) (PcVec hm c) :=
    PcVec_isEvenAntisymm_of_antisymm hm hanti
  have hcoeff : ∀ s : ℕ, gQ.coeff s =
      ∑ j : Fin ((2 * m - 2) + 1), Q j * (Nat.choose ((2 * m - 2) - j.1) s : ℚ) := by
    intro s
    rw [coeff_sum_eq]
    refine Fintype.sum_equiv (finRevEquiv (2 * m - 2)) _ _ fun j => ?_
    simp only [finRevEquiv, Equiv.coe_fn_mk, fin_val_rev]
    rw [Nat.sub_sub_self (by omega : j.1 ≤ 2 * m - 2), coeff_C_mul, coeff_one_add_X_pow']
  have heval : ∀ s : ℕ, gQ.coeff s =
      (if h : s ≤ 2 * m - 2 then PcVec hm c ⟨s, by omega⟩ else 0)
      + (∑ u : Fin ((2 * m - 2) + 1),
          if (2 * m - 2) - u.1 ≤ s then PcVec hm c u * (Nat.choose u.1 (s - ((2 * m - 2) - u.1)) : ℚ) else 0)
      + ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u * (Nat.choose ((2 * m - 2) - u.1) s : ℚ) :=
    fun s => by rw [hcoeff]; exact sum_Q_choose_eq hn_even hP_EA.1 s
  have hsum_zero : ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u = 0 := by
    have h2 : 2 * ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u = 0 := by
      have h0 : ∑ u : Fin ((2 * m - 2) + 1), (PcVec hm c u + PcVec hm c u.rev) = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [hP_EA.2 u, add_neg_cancel]
      rw [Finset.sum_add_distrib] at h0
      have hrev_sum : ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u.rev =
          ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u :=
        Fintype.sum_equiv (finRevEquiv (2 * m - 2)) _ _ fun _ => rfl
      linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [heval (2 * s)]
    rcases hs with rfl | rfl
    · simp only [Nat.mul_zero, Nat.zero_le, ↓reduceDIte]
      rw [PcVec_zero hm c, zero_add]
      have h1 : ∑ u : Fin ((2 * m - 2) + 1),
          (if (2 * m - 2) - u.1 ≤ 0 then PcVec hm c u * (Nat.choose u.1 (0 - ((2 * m - 2) - u.1)) : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hp : PcVec hm c u = 0
        · simp [hp]
        · have h2 : 2 ≤ u.1 ∧ u.1 ≤ 2 * m - 4 ∧ u.1 % 2 = 0 := by
            by_contra hnot
            exact hp (by simp only [PcVec, P_c, dite_eq_right_iff]; intro h; exact absurd h hnot)
          have : ¬ (2 * m - 2) - u.1 ≤ 0 := by omega
          simp [this]
      rw [h1]
      simpa using hsum_zero
    · have h2s : 2 * (m - 1) = 2 * m - 2 := by omega
      rw [h2s]
      simp only [le_refl, ↓reduceDIte]
      rw [show PcVec hm c ⟨2 * m - 2, by omega⟩ = 0 from PcVec_last hm c, zero_add]
      have hmid : ∑ u : Fin ((2 * m - 2) + 1),
          (if (2 * m - 2) - u.1 ≤ 2 * m - 2 then
            PcVec hm c u * (Nat.choose u.1 (2 * m - 2 - ((2 * m - 2) - u.1)) : ℚ)
          else 0) = 0 := by
        have hpt : ∀ u : Fin ((2 * m - 2) + 1),
            (if (2 * m - 2) - u.1 ≤ 2 * m - 2 then
              PcVec hm c u * (Nat.choose u.1 (2 * m - 2 - ((2 * m - 2) - u.1)) : ℚ)
            else 0) = PcVec hm c u := by
          intro u
          have hub : u.1 ≤ 2 * m - 2 := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.sub_le _ _) h),
            Nat.sub_sub_self hub, Nat.choose_self, Nat.cast_one, mul_one]
        simp_rw [hpt]
        exact hsum_zero
      rw [hmid, zero_add]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin ((2 * m - 2) + 1))]
      · rw [PcVec_zero hm c, zero_mul]
      · intro u _ hu
        have hlt : (2 * m - 2) - u.1 < 2 * m - 2 := by
          have : u.1 ≠ 0 := fun h => hu (Fin.ext h); omega
        rw [Nat.choose_eq_zero_of_lt hlt]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro s hs1 hs2
    rw [heval (2 * s)]
    have hs_le : 2 * s ≤ 2 * m - 2 := by omega
    simp only [hs_le, ↓reduceDIte]
    let idx : Fin (m - 2) := ⟨s - 1, by omega⟩
    have hidx_val : oddIdx m idx = 2 * s + 1 := by simp only [idx, oddIdx]; omega
    have hP_s : PcVec hm c ⟨2 * s, by omega⟩ = c idx := by
      have := PcVec_apply_oddIdx hm c idx
      simpa [hidx_val] using this
    rw [hP_s]
    have hmid_eq : ∑ u : Fin ((2 * m - 2) + 1),
        (if (2 * m - 2) - u.1 ≤ 2 * s then PcVec hm c u * (Nat.choose u.1 (2 * s - ((2 * m - 2) - u.1)) : ℚ) else 0) =
        ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u * (Nat.choose u.1 ((2 * m - 2) - 2 * s) : ℚ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu_le : u.1 ≤ 2 * m - 2 := by omega
      rw [← if_sub_choose_eq_choose_sub hu_le hs_le]
      split_ifs <;> ring
    rw [hmid_eq]
    rw [sum_PcVec_eq_sum_fin hm hanti (fun u => Nat.choose u ((2 * m - 2) - 2 * s))]
    rw [sum_PcVec_eq_sum_fin hm hanti (fun u => Nat.choose ((2 * m - 2) - u) (2 * s))]
    have hreidx : ∑ j : Fin (m - 2), c j * (Nat.choose ((2 * m - 2) - (2 * j.1 + 2)) (2 * s) : ℚ) =
        -(∑ j : Fin (m - 2), c j * (Nat.choose (2 * j.1 + 2) (2 * s) : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (revIdxEquiv m) _ _ fun j => ?_
      simp only [revIdxEquiv, Equiv.coe_fn_mk, hanti j]
      have hval : 2 * (revIdx m j).1 + 2 = (2 * m - 2) - (2 * j.1 + 2) := by
        simp only [revIdx]; omega
      rw [hval]; ring
    rw [hreidx]
    have hP_delta : c idx = ∑ j : Fin (m - 2), c j * (if j = idx then (1 : ℚ) else 0) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Matrix.mulVec, dotProduct, matA_apply]
    have hsum_congr :
        ∑ j : Fin (m - 2),
          ((Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m idx - 1) : ℚ)
            - (Nat.choose (oddIdx m j - 1) (oddIdx m idx - 1) : ℚ)
            + if oddIdx m idx = oddIdx m j then 1 else 0) * c j =
        ∑ j : Fin (m - 2),
          ((Nat.choose (2 * j.1 + 2) ((2 * m - 2) - 2 * s) : ℚ)
            - (Nat.choose (2 * j.1 + 2) (2 * s) : ℚ)
            + (if j = idx then 1 else 0)) * c j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpred : oddIdx m j - 1 = 2 * j.1 + 2 := by simp only [oddIdx]; omega
      have hsub : 2 * m - oddIdx m idx - 1 = (2 * m - 2) - 2 * s := by rw [hidx_val]; omega
      have hidx1 : oddIdx m idx - 1 = 2 * s := by omega
      have hiff : oddIdx m idx = oddIdx m j ↔ j = idx := by
        rw [eq_comm, (oddIdx_injective m).eq_iff]
      have hdelta : (if oddIdx m idx = oddIdx m j then (1 : ℚ) else 0) = if j = idx then 1 else 0 := by
        by_cases h : j = idx
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      rw [hpred, hsub, hidx1, hdelta]
    rw [hsum_congr]
    simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcomm1 : ∑ x : Fin (m - 2), (Nat.choose (2 * x.1 + 2) (2 * m - 2 - 2 * s) : ℚ) * c x =
        ∑ x : Fin (m - 2), c x * (Nat.choose (2 * x.1 + 2) (2 * m - 2 - 2 * s) : ℚ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hcomm2 : ∑ x : Fin (m - 2), (Nat.choose (2 * x.1 + 2) (2 * s) : ℚ) * c x =
        ∑ x : Fin (m - 2), c x * (Nat.choose (2 * x.1 + 2) (2 * s) : ℚ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm1, hcomm2]
    ring
  · intro d hd
    rw [heval d.1]
    have hd_le : d.1 ≤ 2 * m - 2 := Nat.lt_succ_iff.mp d.2
    simp only [hd_le, ↓reduceDIte]
    have hmid_eq : ∑ u : Fin ((2 * m - 2) + 1),
        (if (2 * m - 2) - u.1 ≤ d.1 then PcVec hm c u * (Nat.choose u.1 (d.1 - ((2 * m - 2) - u.1)) : ℚ) else 0) =
        ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u * (Nat.choose u.1 ((2 * m - 2) - d.1) : ℚ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu_le : u.1 ≤ 2 * m - 2 := Nat.lt_succ_iff.mp u.2
      rw [← if_sub_choose_eq_choose_sub hu_le hd_le]
      split_ifs <;> ring
    rw [hmid_eq]
    change _ = op1UU2 (2 * m - 2) (PcVec hm c) d
    rw [op1UU2_apply_even hn_even]
    rw [hd.neg_one_pow, one_mul]
    have hcomb : ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u * (Nat.choose u.1 ((2 * m - 2) - d.1) : ℚ) +
        ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u * (Nat.choose ((2 * m - 2) - u.1) d.1 : ℚ) =
        ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c u * ((Nat.choose u.1 ((2 * m - 2) - d.1) : ℚ) + (Nat.choose ((2 * m - 2) - u.1) d.1 : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [add_assoc, hcomb]

/-! ### Lemma 5.5: Binary Polynomial Evaluation, Slash Identities, and Periodicity Vanishing -/

/-- Binary homogeneous polynomial evaluation `Q(x, y) = ∑_{d=0}^n Q d * x^d * y^{n - d}`. -/
def evalBin (n : ℕ) (Q : Fin (n + 1) → ℚ) (x y : ℚ) : ℚ :=
  ∑ d : Fin (n + 1), Q d * x ^ d.1 * y ^ (n - d.1)

lemma evalBin_neg_both {n : ℕ} (hn : Even n) (Q : Fin (n + 1) → ℚ) (x y : ℚ) :
    evalBin n Q (-x) (-y) = evalBin n Q x y := by
  simp only [evalBin]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd_le : d.1 ≤ n := Nat.lt_succ_iff.mp d.2
  rw [← neg_one_mul x, ← neg_one_mul y, mul_pow, mul_pow]
  have h1 : (-1 : ℚ) ^ d.1 * (-1 : ℚ) ^ (n - d.1) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hd_le]
    exact hn.neg_one_pow
  calc Q d * ((-1 : ℚ) ^ d.1 * x ^ d.1) * ((-1 : ℚ) ^ (n - d.1) * y ^ (n - d.1))
      = Q d * ((-1 : ℚ) ^ d.1 * (-1 : ℚ) ^ (n - d.1)) * x ^ d.1 * y ^ (n - d.1) := by ring
    _ = Q d * x ^ d.1 * y ^ (n - d.1) := by rw [h1, mul_one]

lemma evalBin_neg_y_of_even_zero {n : ℕ} (hn : Even n) {Q : Fin (n + 1) → ℚ}
    (hQeven : ∀ d : Fin (n + 1), Even d.1 → Q d = 0) (x y : ℚ) :
    evalBin n Q x (-y) = -evalBin n Q x y := by
  simp only [evalBin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_le : d.1 ≤ n := Nat.lt_succ_iff.mp d.2
  rcases Nat.even_or_odd d.1 with he | ho
  · have hrev : Even (n - d.1) := by
      rcases hn with ⟨a, rfl⟩; rcases he with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    rw [hrev.neg_pow, hQeven d he]; ring
  · have hodd : Odd (n - d.1) := by
      rcases hn with ⟨a, rfl⟩; rcases ho with ⟨b, hb⟩
      exact ⟨a - b - 1, by omega⟩
    rw [hodd.neg_pow]; ring

lemma evalBin_swap_of_anti {n : ℕ} {Q : Fin (n + 1) → ℚ}
    (hQanti : ∀ d : Fin (n + 1), Q d.rev = -Q d) (x y : ℚ) :
    evalBin n Q y x = -evalBin n Q x y := by
  simp only [evalBin, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (finRevEquiv n) _ _ fun d => ?_
  simp only [finRevEquiv, Equiv.coe_fn_mk, fin_val_rev]
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp d.2), hQanti d]
  ring

/-- Exact binomial expansion identity for `evalBin n (slash n a b c d Q) x y`:
`evalBin n (slash n a b c d Q) x y = evalBin n Q (a * x + b * y) (c * x + d * y)`. -/
lemma evalBin_slash (n : ℕ) (a b c d : ℚ) (Q : Fin (n + 1) → ℚ) (x y : ℚ) :
    evalBin n (slash n a b c d Q) x y =
      evalBin n Q (a * x + b * y) (c * x + d * y) := by
  simp only [evalBin, slash, evalBin]
  have hLHS : ∑ i : Fin (n + 1),
      (∑ u : Fin (n + 1), Q u * ∑ p ∈ Finset.range (u.1 + 1), ∑ q ∈ Finset.range (n - u.1 + 1),
        if p + q = i.1 then
          (Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
            a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)
        else 0) * x ^ i.1 * y ^ (n - i.1) =
      ∑ u : Fin (n + 1), ∑ i : Fin (n + 1), ∑ p ∈ Finset.range (u.1 + 1), ∑ q ∈ Finset.range (n - u.1 + 1),
        if p + q = i.1 then
          Q u * ((Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
            a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)) * x ^ i.1 * y ^ (n - i.1)
        else 0 := by
    have h1 : ∀ i : Fin (n + 1),
        (∑ u : Fin (n + 1), Q u * ∑ p ∈ Finset.range (u.1 + 1), ∑ q ∈ Finset.range (n - u.1 + 1),
          if p + q = i.1 then
            (Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
              a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)
          else 0) * x ^ i.1 * y ^ (n - i.1) =
        ∑ u : Fin (n + 1), ∑ p ∈ Finset.range (u.1 + 1), ∑ q ∈ Finset.range (n - u.1 + 1),
          if p + q = i.1 then
            Q u * ((Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
              a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)) * x ^ i.1 * y ^ (n - i.1)
          else 0 := by
      intro i
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
  rw [hLHS]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcollapse : ∀ p ∈ Finset.range (u.1 + 1), ∀ q ∈ Finset.range (n - u.1 + 1),
      ∑ i : Fin (n + 1),
        (if p + q = i.1 then
          Q u * ((Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
            a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)) * x ^ i.1 * y ^ (n - i.1)
        else 0) =
      Q u * ((Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
        a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)) * x ^ (p + q) * y ^ (n - (p + q)) := by
    intro p hp q hq
    simp only [Finset.mem_range] at hp hq
    have hu_le : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
    have hpq : p + q < n + 1 := by omega
    rw [Finset.sum_eq_single (⟨p + q, hpq⟩ : Fin (n + 1))]
    · simp
    · intro i _ hne
      have : p + q ≠ i.1 := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL2 : ∑ i : Fin (n + 1), ∑ p ∈ Finset.range (u.1 + 1), ∑ q ∈ Finset.range (n - u.1 + 1),
        (if p + q = i.1 then
          Q u * ((Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
            a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)) * x ^ i.1 * y ^ (n - i.1)
        else 0) =
      ∑ p ∈ Finset.range (u.1 + 1), ∑ q ∈ Finset.range (n - u.1 + 1),
        Q u * ((Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
          a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)) * x ^ (p + q) * y ^ (n - (p + q)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q hq => hcollapse p hp q hq
  rw [hL2]
  have hbin1 : (a * x + b * y) ^ u.1 =
      ∑ p ∈ Finset.range (u.1 + 1),
        (a * x) ^ p * (b * y) ^ (u.1 - p) * (Nat.choose u.1 p : ℚ) := by
    rw [add_pow]
  have hbin2 : (c * x + d * y) ^ (n - u.1) =
      ∑ q ∈ Finset.range (n - u.1 + 1),
        (c * x) ^ q * (d * y) ^ (n - u.1 - q) * (Nat.choose (n - u.1) q : ℚ) := by
    rw [add_pow]
  conv_rhs => rw [hbin1, hbin2]
  rw [Finset.mul_sum (a := Q u) (s := Finset.range (u.1 + 1)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_range] at hp hq
  rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_add]
  have hy : y ^ (u.1 - p) * y ^ (n - u.1 - q) = y ^ (n - (p + q)) := by
    rw [← pow_add]; congr 1; have := Nat.lt_succ_iff.mp u.2; omega
  calc Q u * ((Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
        a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)) * (x ^ p * x ^ q) * y ^ (n - (p + q))
      = Q u * ((Nat.choose u.1 p : ℚ) * (Nat.choose (n - u.1) q : ℚ) *
          a ^ p * b ^ (u.1 - p) * c ^ q * d ^ (n - u.1 - q)) * x ^ p * x ^ q *
          (y ^ (u.1 - p) * y ^ (n - u.1 - q)) := by rw [hy]; ring
    _ = Q u * (a ^ p * x ^ p * (b ^ (u.1 - p) * y ^ (u.1 - p)) * (Nat.choose u.1 p : ℚ)) *
          (c ^ q * x ^ q * (d ^ (n - u.1 - q) * y ^ (n - u.1 - q)) * (Nat.choose (n - u.1) q : ℚ)) := by ring

lemma evalBin_slashU {n : ℕ} (hn : Even n) (Q : Fin (n + 1) → ℚ) (x y : ℚ) :
    evalBin n (slashU n Q) x y = evalBin n Q (x - y) x := by
  rw [← slash_eq_slashU hn, evalBin_slash]
  congr 1 <;> ring

/-- Univariate sea-section `f_Q(t) := Q(t, 1) = ∑_{d=0}^n Q_d t^d`. -/
noncomputable def seaPoly {n : ℕ} (Q : Fin (n + 1) → ℚ) : ℚ[X] :=
  ∑ d : Fin (n + 1), Polynomial.C (Q d) * Polynomial.X ^ d.1

lemma eval_seaPoly {n : ℕ} (Q : Fin (n + 1) → ℚ) (t : ℚ) :
    (seaPoly Q).eval t = evalBin n Q t 1 := by
  change (Polynomial.evalRingHom t) (seaPoly Q) = evalBin n Q t 1
  simp only [seaPoly, evalBin, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one]

lemma coeff_seaPoly {n : ℕ} (Q : Fin (n + 1) → ℚ) (d : Fin (n + 1)) :
    (seaPoly Q).coeff d.1 = Q d := by
  rw [seaPoly, coeff_sum_eq, Finset.sum_eq_single d]
  · simp
  · intro j _ hne
    have : d.1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ d) h

/-- **Lemma 5.5 (Translation-invariance vanishing)**:
Let `n` be even and `P ∈ V_n` satisfy `P | S = -P` (`∀ d, P d.rev = -P d`).
Suppose `Q := op1UU2Lin n P` has all even-index coefficients equal to `0`.
Then `Q = 0`. -/
theorem lemma_5_3_op1UU2_eq_zero_of_even_zero {n : ℕ} (hn : Even n)
    {P : Fin (n + 1) → ℚ} (hP : ∀ d : Fin (n + 1), P d.rev = -P d)
    (hQeven : ∀ d : Fin (n + 1), Even d.1 → op1UU2Lin n P d = 0) :
    op1UU2Lin n P = 0 := by
  let Q : Fin (n + 1) → ℚ := op1UU2Lin n P
  have hQ_U : ∀ d, slashU n Q d = Q d := op1UU2_slashU hn P
  have hQ_anti : ∀ d, Q d.rev = -Q d := lemma_5_1_op1UU2_antisymm hn hP
  have hrot : ∀ x y : ℚ, evalBin n Q (-y) x = evalBin n Q x y := by
    intro x y
    have h1 : evalBin n Q (-y) (-x) = -evalBin n Q (-y) x := evalBin_neg_y_of_even_zero hn hQeven (-y) x
    have h2 : evalBin n Q (-y) (-x) = -evalBin n Q x y := by
      rw [evalBin_neg_both hn Q y x, evalBin_swap_of_anti hQ_anti x y]
    linarith
  have hT : ∀ x y : ℚ, evalBin n Q (x + y) y = evalBin n Q x y := by
    intro x y
    have hQ_U_eq : slashU n Q = Q := funext hQ_U
    have hU_ev : evalBin n (slashU n Q) (-y) x = evalBin n Q (-y) x :=
      congrArg (fun F => evalBin n F (-y) x) hQ_U_eq
    rw [evalBin_slashU hn] at hU_ev
    have h1 : -y - x = -(x + y) := by ring
    rw [h1, evalBin_neg_both hn Q (x + y) y, hrot] at hU_ev
    exact hU_ev
  have hQ00 : evalBin n Q 1 1 = 0 := by
    have := evalBin_swap_of_anti hQ_anti 1 1
    linarith
  have hQ01 : evalBin n Q 0 1 = 0 := by
    have h1 : evalBin n Q 1 0 = -evalBin n Q 0 1 := evalBin_swap_of_anti hQ_anti 0 1
    have hU_ev : evalBin n (slashU n Q) 1 0 = evalBin n Q 1 0 :=
      congrArg (fun F => evalBin n F 1 0) (funext hQ_U)
    rw [evalBin_slashU hn] at hU_ev
    have h10 : (1 : ℚ) - 0 = 1 := by ring
    rw [h10, hQ00] at hU_ev
    linarith
  let f : ℚ[X] := seaPoly Q
  have hf_step : ∀ t : ℚ, f.eval (t + 1) = f.eval t := by
    intro t
    rw [eval_seaPoly, eval_seaPoly]
    exact hT t 1
  have hf_zero : ∀ k : ℕ, f.eval (k : ℚ) = 0 := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, eval_seaPoly]
      exact hQ01
    | succ k ih =>
      have : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
      rw [this, hf_step, ih]
  have hf_eq_zero : f = 0 := by
    by_contra hne
    have hfinj : Function.Injective (fun k : ℕ => (k : ℚ)) := Nat.cast_injective
    have hsub : (Finset.range (f.natDegree + 1)).image (fun k : ℕ => (k : ℚ)) ⊆ f.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hf_zero k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range] at hcard
    have hcardR : f.roots.toFinset.card ≤ f.natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' f)
    omega
  ext d
  change Q d = 0
  rw [← coeff_seaPoly Q d]
  change f.coeff d.1 = 0
  rw [hf_eq_zero, coeff_zero]

/-! ### Theorem 5.6: Exact Linear Isomorphism `ker(A^{(m)}) ≃ₗ[ℚ] W_{2m}^{cusp,+}` -/

/-- Helper: constructing `Fin ((2 * m - 2) + 1)` from `oddIdx m i - 1`. -/
lemma oddIdx_sub_one_lt {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) :
    oddIdx m i - 1 < (2 * m - 2) + 1 := by
  simp only [oddIdx]; omega

/-- **Theorem 5.6 (Main Algebraic Isomorphism)**:
For every `m ≥ 3`, the map `c ↦ P_c` restricts to a `ℚ`-linear isomorphism
  `LinearMap.ker (matA m).mulVecLin ≃ₗ[ℚ] W_cusp_plus (2 * m - 2) (by omega)`,
and therefore
  `Module.finrank ℚ (LinearMap.ker (matA m).mulVecLin) = Module.finrank ℚ (W_cusp_plus (2 * m - 2) (by omega))`. -/
def kerMatAEquivWCuspPlus {m : ℕ} (hm : 3 ≤ m) :
    LinearMap.ker (matA m).mulVecLin ≃ₗ[ℚ] W_cusp_plus (2 * m - 2) := by
  have hn_even : Even (2 * m - 2) := ⟨m - 1, by omega⟩
  have hmaps : ∀ c ∈ LinearMap.ker (matA m).mulVecLin,
      PcVec hm c ∈ W_cusp_plus (2 * m - 2) := by
    intro c hc
    have hAc : (matA m).mulVec c = 0 := hc
    have hanti : ∀ i, c (revIdx m i) = -c i := ker_matA_antisymm hm c hAc
    have hP_EA : IsEvenAntisymm (2 * m - 2) (PcVec hm c) :=
      PcVec_isEvenAntisymm_of_antisymm hm hanti
    refine ⟨⟨hP_EA.1, hP_EA.2, ?_⟩, PcVec_zero hm c⟩
    let Q : Fin ((2 * m - 2) + 1) → ℚ := op1UU2Lin (2 * m - 2) (PcVec hm c)
    have hL5 := lemma_5_2_gQ_even_coeff hm hanti
    have hQ_even_zero : ∀ d : Fin ((2 * m - 2) + 1), Even d.1 → Q d = 0 := by
      intro d hd
      have hgd : Q d = (∑ j : Fin ((2 * m - 2) + 1),
          Polynomial.C (Q j.rev) * (1 + Polynomial.X) ^ j.1).coeff d.1 :=
        (hL5.2.2 d hd).symm
      rw [hgd]
      rcases hd with ⟨s, hs⟩
      have hd_eq : d.1 = 2 * s := by omega
      rw [hd_eq]
      by_cases hs0 : s = 0
      · subst hs0; exact hL5.1 0 (Or.inl rfl)
      · by_cases hsm : s = m - 1
        · subst hsm; exact hL5.1 (m - 1) (Or.inr rfl)
        · by_cases hs1 : s ≤ m - 2
          · rw [hL5.2.1 s (by omega) hs1, hAc]; rfl
          · have hgQ_coeff :
                (∑ j : Fin ((2 * m - 2) + 1), Polynomial.C (Q j.rev) * (1 + Polynomial.X) ^ j.1).coeff (2 * s) =
                ∑ j : Fin ((2 * m - 2) + 1), Q j * (Nat.choose ((2 * m - 2) - j.1) (2 * s) : ℚ) := by
              rw [coeff_sum_eq]
              refine Fintype.sum_equiv (finRevEquiv (2 * m - 2)) _ _ fun j => ?_
              simp only [finRevEquiv, Equiv.coe_fn_mk, fin_val_rev]
              rw [Nat.sub_sub_self (by omega : j.1 ≤ 2 * m - 2), coeff_C_mul, coeff_one_add_X_pow']
            rw [hgQ_coeff]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hj : (2 * m - 2) - j.1 < 2 * s := by
              have := Nat.lt_succ_iff.mp j.2; omega
            rw [Nat.choose_eq_zero_of_lt hj]; simp
    exact funext (congrFun (lemma_5_3_op1UU2_eq_zero_of_even_zero hn_even hP_EA.2 hQ_even_zero))
  let toLin : LinearMap.ker (matA m).mulVecLin →ₗ[ℚ] W_cusp_plus (2 * m - 2) :=
    { toFun := fun v => ⟨PcVec hm v.1, hmaps v.1 v.2⟩
      map_add' := fun v w => by
        ext d; simp only [PcVec, P_c, Submodule.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun r v => by
        ext d; simp only [PcVec, P_c, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let invFun : W_cusp_plus (2 * m - 2) → LinearMap.ker (matA m).mulVecLin :=
    fun P =>
      let c : Fin (m - 2) → ℚ := fun i => P.1 ⟨oddIdx m i - 1, oddIdx_sub_one_lt hm i⟩
      ⟨c, by
        have hP_mem : P.1 ∈ W_cusp_plus (2 * m - 2) := P.2
        have hP0 : P.1 ⟨0, by omega⟩ = 0 := hP_mem.2
        have hPeven : ∀ d : Fin ((2 * m - 2) + 1), Odd d.1 → P.1 d = 0 := hP_mem.1.1
        have hPanti : ∀ d : Fin ((2 * m - 2) + 1), P.1 d.rev = -P.1 d := hP_mem.1.2.1
        have hP0_op : op1UU2Lin (2 * m - 2) P.1 = 0 := hP_mem.1.2.2
        have hPeq : PcVec hm c = P.1 := by
          ext d
          simp only [PcVec, P_c]
          by_cases hr : 2 ≤ d.1 ∧ d.1 ≤ 2 * m - 4 ∧ d.1 % 2 = 0
          · simp only [hr, and_self, ↓reduceDIte]
            have hde : Even d.1 := Nat.even_iff.mpr hr.2.2
            have hval : oddIdx m ⟨(d.1 - 2) / 2, by omega⟩ - 1 = d.1 := by
              simp only [oddIdx]; rcases hde with ⟨k, hk⟩; omega
            simp only [c, hval, Fin.eta]
          · simp only [hr, ↓reduceDIte]
            have hcases : d.1 = 0 ∨ d.1 = 2 * m - 2 ∨ d.1 % 2 = 1 := by have := d.2; omega
            rcases hcases with hd0 | hdn | hdo
            · have h0lt : 0 < (2 * m - 2) + 1 := by omega
              have : d = ⟨0, h0lt⟩ := Fin.ext hd0; rw [this]; exact hP0.symm
            · have h0lt : 0 < (2 * m - 2) + 1 := by omega
              have hrev : d.rev = ⟨0, h0lt⟩ := by
                ext; rw [fin_val_rev]; show 2 * m - 2 - d.1 = 0; omega
              have := hPanti d.rev
              rw [Fin.rev_rev, hrev, hP0, neg_zero] at this
              exact this.symm
            · rw [hPeven d (Nat.odd_iff.mpr hdo)]
        have hanti_c : ∀ i, c (revIdx m i) = -c i := by
          intro i
          have hsub := hPanti ⟨oddIdx m i - 1, oddIdx_sub_one_lt hm i⟩
          have hrev_eq : (⟨oddIdx m i - 1, oddIdx_sub_one_lt hm i⟩ : Fin ((2 * m - 2) + 1)).rev =
              ⟨oddIdx m (revIdx m i) - 1, oddIdx_sub_one_lt hm (revIdx m i)⟩ := by
            ext; rw [fin_val_rev]; simp only
            have h1 := oddIdx_lt hm i
            have h2 := oddIdx_revIdx hm i
            have h3 := oddIdx_ge_three m i
            rw [h2]; omega
          simpa [c, hrev_eq] using hsub
        have hL5_eq := (lemma_5_2_gQ_even_coeff hm hanti_c).2.1
        rw [hPeq] at hL5_eq
        ext idx
        change (matA m).mulVec c idx = 0
        have hAidx : ((matA m).mulVec c) idx =
            (∑ j : Fin ((2 * m - 2) + 1), Polynomial.C (op1UU2Lin (2 * m - 2) P.1 j.rev) *
              (1 + Polynomial.X) ^ j.1).coeff (2 * (idx.1 + 1)) := by
          have hidx2 := idx.2
          have := hL5_eq (idx.1 + 1) (by omega) (by omega)
          have hsub : idx.1 + 1 - 1 = idx.1 := Nat.add_sub_cancel idx.1 1
          have hfin : (⟨idx.1 + 1 - 1, by omega⟩ : Fin (m - 2)) = idx := Fin.ext hsub
          simpa [hfin] using this.symm
        rw [hAidx, hP0_op]
        simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, coeff_zero]⟩
  exact
    { toFun := toLin
      invFun := invFun
      map_add' := toLin.map_add
      map_smul' := toLin.map_smul
      left_inv := fun v => by
        ext i
        exact PcVec_apply_oddIdx hm v.1 i
      right_inv := fun P => by
        ext d
        change PcVec hm (fun i => P.1 ⟨oddIdx m i - 1, oddIdx_sub_one_lt hm i⟩) d = P.1 d
        simp only [PcVec, P_c]
        have h0lt : 0 < (2 * m - 2) + 1 := by omega
        have hP0 : P.1 ⟨0, h0lt⟩ = 0 := P.2.2
        -- keep P.2.2 working cleanly
        have hPeven : ∀ x : Fin ((2 * m - 2) + 1), Odd x.1 → P.1 x = 0 := P.2.1.1
        have hPanti : ∀ x : Fin ((2 * m - 2) + 1), P.1 x.rev = -P.1 x := P.2.1.2.1
        by_cases hr : 2 ≤ d.1 ∧ d.1 ≤ 2 * m - 4 ∧ d.1 % 2 = 0
        · simp only [hr, and_self, ↓reduceDIte]
          have hde : Even d.1 := Nat.even_iff.mpr hr.2.2
          have hval : oddIdx m ⟨(d.1 - 2) / 2, by omega⟩ - 1 = d.1 := by
            simp only [oddIdx]; rcases hde with ⟨k, hk⟩; omega
          simp only [hval, Fin.eta]
        · simp only [hr, ↓reduceDIte]
          have hcases : d.1 = 0 ∨ d.1 = 2 * m - 2 ∨ d.1 % 2 = 1 := by have := d.2; omega
          rcases hcases with hd0 | hdn | hdo
          · have : d = ⟨0, h0lt⟩ := Fin.ext hd0; rw [this]; exact hP0.symm
          · have hrev : d.rev = ⟨0, h0lt⟩ := by
              ext; rw [fin_val_rev]; show 2 * m - 2 - d.1 = 0; omega
            have := hPanti d.rev
            rw [Fin.rev_rev, hrev, hP0, neg_zero] at this
            exact this.symm
          · rw [hPeven d (Nat.odd_iff.mpr hdo)] }

/-- Dimension equality immediately deduced from Theorem 5.6. -/
theorem theorem_5_4_finrank_eq {m : ℕ} (hm : 3 ≤ m) :
    Module.finrank ℚ (LinearMap.ker (matA m).mulVecLin) =
      Module.finrank ℚ (W_cusp_plus (2 * m - 2)) :=
  (kerMatAEquivWCuspPlus hm).finrank_eq

/-- **Proposition 5.7**: The Eisenstein boundary polynomial `X^n - Y^n` (`d = 0: -1, d = n: 1`,
under `P(X, Y) = ∑_{d=0}^n P_d X^d Y^{n-d}`) lies in `W_plus n` for every even `n ≥ 2`. -/
theorem eisenstein_mem_W_plus {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    (Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (-1 : ℚ) +
      Pi.single (⟨n, by omega⟩ : Fin (n + 1)) (1 : ℚ)) ∈ W_plus n := by
  let E : Fin (n + 1) → ℚ :=
    Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (-1 : ℚ) +
      Pi.single (⟨n, by omega⟩ : Fin (n + 1)) (1 : ℚ)
  have h0n : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp only at this; omega
  have hn0 : (⟨n, by omega⟩ : Fin (n + 1)) ≠ ⟨0, by omega⟩ := h0n.symm
  have hE0 : E ⟨0, by omega⟩ = -1 := by
    simp only [E, Pi.add_apply]
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h0n, add_zero]
  have hEn : E ⟨n, by omega⟩ = 1 := by
    simp only [E, Pi.add_apply]
    rw [Pi.single_eq_of_ne hn0, Pi.single_eq_same, zero_add]
  have hEmid : ∀ d : Fin (n + 1), d.1 ≠ 0 → d.1 ≠ n → E d = 0 := by
    intro d h0 hn'
    have h0' : (⟨0, by omega⟩ : Fin (n + 1)) ≠ d := fun h => h0 (congrArg Fin.val h).symm
    have hn'' : (⟨n, by omega⟩ : Fin (n + 1)) ≠ d := fun h => hn' (congrArg Fin.val h).symm
    simp only [E, Pi.add_apply]
    rw [Pi.single_eq_of_ne h0'.symm, Pi.single_eq_of_ne hn''.symm, add_zero]
  refine ⟨fun d hd => hEmid d (by rcases hd with ⟨k, hk⟩; omega) (by
      rcases hn with ⟨a, rfl⟩; rcases hd with ⟨k, hk⟩; omega),
    fun d => ?_, ?_⟩
  · change E d.rev = -E d
    by_cases h0 : d.1 = 0
    · have hd_eq : d = ⟨0, by omega⟩ := Fin.ext h0
      rw [hd_eq]
      have hrev : (⟨0, by omega⟩ : Fin (n + 1)).rev = ⟨n, by omega⟩ := by
        ext; rw [fin_val_rev]; simp only; omega
      rw [hrev, hE0, hEn]; ring
    · by_cases h1 : d.1 = n
      · have hd_eq : d = ⟨n, by omega⟩ := Fin.ext h1
        rw [hd_eq]
        have hrev : (⟨n, by omega⟩ : Fin (n + 1)).rev = ⟨0, by omega⟩ := by
          ext; rw [fin_val_rev]; simp only; omega
        rw [hrev, hEn, hE0]
      · have hd_le : d.1 ≤ n := Nat.lt_succ_iff.mp d.2
        have hrev0 : d.rev.1 ≠ 0 := by rw [fin_val_rev]; omega
        have hrevn : d.rev.1 ≠ n := by rw [fin_val_rev]; omega
        rw [hEmid d h0 h1, hEmid d.rev hrev0 hrevn, neg_zero]
  · ext d
    change op1UU2 n E d = 0
    rw [op1UU2_apply_even hn]
    let pi0 : Fin (n + 1) → ℚ := Pi.single (⟨0, by omega⟩ : Fin (n + 1)) (-1 : ℚ)
    let pin : Fin (n + 1) → ℚ := Pi.single (⟨n, by omega⟩ : Fin (n + 1)) (1 : ℚ)
    have hsum : ∑ u : Fin (n + 1), E u * ((Nat.choose u.1 (n - d.1) : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ)) =
        -((Nat.choose 0 (n - d.1) : ℚ) + (Nat.choose n d.1 : ℚ))
        + ((Nat.choose n (n - d.1) : ℚ) + (Nat.choose 0 d.1 : ℚ)) := by
      have hsplit : ∀ u : Fin (n + 1),
          E u * ((Nat.choose u.1 (n - d.1) : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ)) =
          pi0 u * ((Nat.choose u.1 (n - d.1) : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ)) +
          pin u * ((Nat.choose u.1 (n - d.1) : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ)) := by
        intro u
        change (pi0 u + pin u) * _ = _
        exact add_mul (pi0 u) (pin u) _
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hs0 : ∑ u : Fin (n + 1), pi0 u *
            ((Nat.choose u.1 (n - d.1) : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ)) =
          -((Nat.choose 0 (n - d.1) : ℚ) + (Nat.choose n d.1 : ℚ)) := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n + 1))]
        · simp only [pi0, Pi.single_eq_same, Nat.sub_zero, neg_mul, one_mul]
        · intro u _ hu; simp only [pi0, Pi.single_eq_of_ne hu, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsn : ∑ u : Fin (n + 1), pin u *
            ((Nat.choose u.1 (n - d.1) : ℚ) + (Nat.choose (n - u.1) d.1 : ℚ)) =
          ((Nat.choose n (n - d.1) : ℚ) + (Nat.choose 0 d.1 : ℚ)) := by
        rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (n + 1))]
        · simp only [pin, Pi.single_eq_same, one_mul, Nat.sub_self]
        · intro u _ hu; simp only [pin, Pi.single_eq_of_ne hu, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs0, hsn]
    rw [hsum, ← Nat.choose_symm (Nat.lt_succ_iff.mp d.2)]
    change E d + _ = 0
    by_cases hd0 : d.1 = 0
    · have hd_eq : d = ⟨0, by omega⟩ := Fin.ext hd0
      rw [hd_eq, hE0]
      simp only [Nat.sub_zero, pow_zero, one_mul]
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < n)]
      simp
    · by_cases hdn : d.1 = n
      · have hd_eq : d = ⟨n, by omega⟩ := Fin.ext hdn
        rw [hdn, Nat.sub_self, Nat.choose_zero_right]
        rw [hd_eq, hEn]
        rw [hn.neg_one_pow, Nat.choose_eq_zero_of_lt (by omega : 0 < n)]
        simp
      · rw [hEmid d hd0 hdn, Nat.choose_eq_zero_of_lt (by omega : 0 < n - d.1),
          Nat.choose_eq_zero_of_lt (by omega : 0 < d.1)]
        ring

/-! ### Full-Index Rank Reduction Theorem: `rowspace(M^{(m)}) = rowspace(A^{(m)})` and `rank(M^{(m)}) = rank(A^{(m)})` -/

/-- **Key Full-Index Vanishing Lemma**: For every `m ≥ 3`, every `c ∈ ker (matA m)` (so
`P_c ∈ W_{2m}^{cusp,+}`), and every even double zeta index `2j + 2` (`j : Fin (m - 1)`),
the even row `2j + 2` of the full-index Brown coaction matrix `M^{(m)}` annihilates `c`:
  `∑ i, M^{(m)}_{even j, i} * c i = 0`.
(Proof: extract the odd-degree Taylor coefficient `[t^s] g_Q(t) = 0` at `s = 2 * (m - 2 - j) + 1`
from `sum_Q_choose_eq`, use `P_c(s) = 0`, and reindex the second sum by `u ↦ n - u` via antisymmetry
`c(rev i) = -c i`!) -/
theorem matM_evenRow_mulVec_eq_zero {m : ℕ} (hm : 3 ≤ m)
    (c : LinearMap.ker (matA m).mulVecLin) (j : Fin (m - 1)) :
    ∑ i : Fin (m - 2), matM m (evenRowEmbed hm j) i * c.1 i = 0 := by
  have hn_even : Even (2 * m - 2) := ⟨m - 1, by omega⟩
  have hanti : ∀ i : Fin (m - 2), c.1 (revIdx m i) = -c.1 i :=
    ker_matA_antisymm hm c.1 c.2
  have hP : PcVec hm c.1 ∈ W_cusp_plus (2 * m - 2) :=
    (kerMatAEquivWCuspPlus hm c).2
  have hP0_op : op1UU2 (2 * m - 2) (PcVec hm c.1) = 0 := hP.1.2.2
  let s : ℕ := 2 * (m - 2 - j.1) + 1
  have hs_odd : Odd s := ⟨m - 2 - j.1, rfl⟩
  have hs_lt : s < (2 * m - 2) + 1 := by have := j.2; omega
  have hsum0 : ∑ d : Fin ((2 * m - 2) + 1),
      op1UU2Lin (2 * m - 2) (PcVec hm c.1) d * (Nat.choose ((2 * m - 2) - d.1) s : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    change op1UU2 (2 * m - 2) (PcVec hm c.1) d * _ = 0
    rw [congrFun hP0_op d, Pi.zero_apply, zero_mul]
  rw [sum_Q_choose_eq hn_even hP.1.1 s] at hsum0
  have hPs0 : (if h : s ≤ 2 * m - 2 then PcVec hm c.1 ⟨s, by omega⟩ else 0) = 0 := by
    have hsle : s ≤ 2 * m - 2 := by have := j.2; omega
    simp only [hsle, ↓reduceDIte]
    exact hP.1.1 ⟨s, by omega⟩ hs_odd
  rw [hPs0, zero_add] at hsum0
  -- Reindex the first sum via `if_sub_choose_eq_choose_sub` to `∑ u, P_c u * C(u, n - s)`.
  have hsum1 : ∑ u : Fin ((2 * m - 2) + 1),
      (if (2 * m - 2) - u.1 ≤ s then PcVec hm c.1 u * (Nat.choose u.1 (s - ((2 * m - 2) - u.1)) : ℚ) else 0) =
      ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c.1 u * (Nat.choose u.1 ((2 * m - 2) - s) : ℚ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu_le : u.1 ≤ 2 * m - 2 := Nat.lt_succ_iff.mp u.2
    have hs_le : s ≤ 2 * m - 2 := by have := j.2; omega
    rw [← if_sub_choose_eq_choose_sub hu_le hs_le]
    split_ifs <;> ring
  rw [hsum1] at hsum0
  -- Identify `∑ u, P_c u * f u` with `∑ i, c i * f (2i + 2)` via support of `P_c`.
  have hsupp_P : ∀ f : ℕ → ℚ,
      ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c.1 u * f u.1 =
      ∑ i : Fin (m - 2), c.1 i * f (2 * i.1 + 2) := by
    intro f
    have hsupp : ∑ u : Fin ((2 * m - 2) + 1), PcVec hm c.1 u * f u.1 =
        ∑ u ∈ Finset.univ.image (fun i : Fin (m - 2) =>
            (⟨oddIdx m i - 1, oddIdx_sub_one_lt hm i⟩ : Fin ((2 * m - 2) + 1))),
          PcVec hm c.1 u * f u.1 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hu
      have hPu0 : PcVec hm c.1 u = 0 := by
        simp only [PcVec, P_c, dite_eq_right_iff]
        intro hcond
        exfalso
        have h1 : 2 ≤ u.1 := hcond.1
        have h2 : u.1 ≤ 2 * m - 4 := hcond.2.1
        have h3 : u.1 % 2 = 0 := hcond.2.2
        have hi_lt : (u.1 - 2) / 2 < m - 2 := by omega
        let idx : Fin (m - 2) := ⟨(u.1 - 2) / 2, hi_lt⟩
        have hi_eq : oddIdx m idx - 1 = u.1 := by show (2 * ((u.1 - 2) / 2) + 3) - 1 = u.1; omega
        exact hu idx (Fin.ext hi_eq)
      rw [hPu0, zero_mul]
    rw [hsupp, Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hpc : PcVec hm c.1 ⟨oddIdx m i - 1, oddIdx_sub_one_lt hm i⟩ = c.1 i :=
        PcVec_apply_oddIdx hm c.1 i
      have hdi : oddIdx m i - 1 = 2 * i.1 + 2 := by simp only [oddIdx]; omega
      simp only [hdi] at hpc ⊢
      rw [hpc]
    · intro i₁ _ i₂ _ heq
      have hv : oddIdx m i₁ - 1 = oddIdx m i₂ - 1 := by
        have := congrArg Fin.val heq; dsimp only at this; exact this
      exact oddIdx_injective m (by simp only [oddIdx] at hv ⊢; omega)
  rw [hsupp_P (fun u => Nat.choose u ((2 * m - 2) - s)), hsupp_P (fun u => Nat.choose ((2 * m - 2) - u) s)] at hsum0
  -- Reindex the second sum by `i ↦ revIdx m i` using `c (revIdx m i) = -c i`!
  have hsum2 : ∑ i : Fin (m - 2), c.1 i * (Nat.choose ((2 * m - 2) - (2 * i.1 + 2)) s : ℚ) =
      -(∑ i : Fin (m - 2), c.1 i * (Nat.choose (2 * i.1 + 2) s : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (revIdxEquiv m) _ _ fun i => ?_
    simp only [revIdxEquiv, Equiv.coe_fn_mk, hanti i]
    have hrev_val : 2 * (revIdx m i).1 + 2 = (2 * m - 2) - (2 * i.1 + 2) := by
      simp only [revIdx]; omega
    rw [hrev_val]; ring
  rw [hsum2] at hsum0
  have hneg_zero : ∑ i : Fin (m - 2), c.1 i * (Nat.choose (2 * i.1 + 2) ((2 * m - 2) - s) : ℚ) +
      -(∑ i : Fin (m - 2), c.1 i * (Nat.choose (2 * i.1 + 2) s : ℚ)) = 0 := hsum0
  rw [← sub_eq_add_neg] at hneg_zero
  -- Match `s` and `(2 * m - 2) - s` with `j` (`2 * (m - 2 - j.1) + 1 = 2 * m - (2 * j.1 + 2) - 1`,
  -- and `(2 * m - 2) - s = 2 * j.1 + 1`), so `matM_evenRow` has `+C(2i+2, n - s) - C(2i+2, s)` identically!
  have hs_eq1 : (2 * m - 2) - s = 2 * j.1 + 1 := by have := j.2; omega
  have hs_eq2 : 2 * m - (2 * j.1 + 2) - 1 = s := by have := j.2; omega
  calc
    ∑ i : Fin (m - 2), matM m (evenRowEmbed hm j) i * c.1 i
      = ∑ i : Fin (m - 2),
          (c.1 i * (Nat.choose (2 * i.1 + 2) ((2 * m - 2) - s) : ℚ) -
            c.1 i * (Nat.choose (2 * i.1 + 2) s : ℚ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [matM_evenRow hm j i, hs_eq1]
          have hsub_i : oddIdx m i - 1 = 2 * i.1 + 2 := by simp only [oddIdx]; omega
          rw [hsub_i, hs_eq2]; ring
    _ = (∑ i : Fin (m - 2), c.1 i * (Nat.choose (2 * i.1 + 2) ((2 * m - 2) - s) : ℚ)) -
          (∑ i : Fin (m - 2), c.1 i * (Nat.choose (2 * i.1 + 2) s : ℚ)) := by
          rw [Finset.sum_sub_distrib]
    _ = 0 := hneg_zero

/-- **Full-Index Row-Space Identity (Theorem 5.8)**:
For every `m ≥ 3`, every row of the full `(2m - 3) × (m - 2)` Brown coaction matrix `M^{(m)}` lies in
the row space `range ((A^{(m)})ᵀ)` of the odd-odd submatrix `A^{(m)}`, and therefore
`range ((M^{(m)})ᵀ) = range ((A^{(m)})ᵀ)`. -/
theorem range_matM_transpose_eq_range_matA_transpose {m : ℕ} (hm : 3 ≤ m) :
    LinearMap.range (Matrix.transpose (matM m)).mulVecLin =
      LinearMap.range (Matrix.transpose (matA m)).mulVecLin := by
  let K : Submodule ℚ (Fin (m - 2) → ℚ) := LinearMap.ker (matA m).mulVecLin
  let Φ : (Fin (m - 2) → ℚ) →ₗ[ℚ] Module.Dual ℚ K :=
    { toFun := fun w =>
        { toFun := fun c => dotProduct w c.1
          map_add' := fun c₁ c₂ => by simp [dotProduct_add]
          map_smul' := fun r c => by simp [dotProduct_smul] }
      map_add' := fun w₁ w₂ => by ext c; simp [add_dotProduct]
      map_smul' := fun r w => by ext c; simp [smul_dotProduct] }
  have hker_eq : ∀ w : Fin (m - 2) → ℚ, w ∈ LinearMap.ker Φ ↔ ∀ c : K, dotProduct w c.1 = 0 := by
    intro w
    simp only [LinearMap.mem_ker]
    constructor
    · intro hw c
      have := congrArg (fun f : Module.Dual ℚ K => f c) hw
      exact this
    · intro h
      ext c
      exact h c
  have hsub : LinearMap.range (Matrix.transpose (matA m)).mulVecLin ≤ LinearMap.ker Φ := by
    rintro w ⟨v, rfl⟩
    rw [hker_eq]
    intro c
    change dotProduct ((matA m).transpose.mulVec v) c.1 = 0
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    have hc : (matA m).mulVec c.1 = 0 := c.2
    rw [hc, dotProduct_zero]
  have hdom : Module.finrank ℚ (Fin (m - 2) → ℚ) = m - 2 := by
    rw [Module.finrank_fintype_fun_eq_card (R := ℚ), Fintype.card_fin]
  let Q := (Fin (m - 2) → ℚ) ⧸ LinearMap.ker Φ
  let θ : K →ₗ[ℚ] Module.Dual ℚ Q :=
    { toFun := fun c =>
        Submodule.liftQ (LinearMap.ker Φ)
          { toFun := fun x => dotProduct c.1 x
            map_add' := fun x₁ x₂ => dotProduct_add c.1 x₁ x₂
            map_smul' := fun r x => dotProduct_smul r c.1 x }
          (fun x hx => by
            rw [LinearMap.mem_ker]
            change dotProduct c.1 x = 0
            rw [dotProduct_comm]
            exact (hker_eq x).mp hx c)
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H x => simp [add_dotProduct]
      map_smul' := fun r c => by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H x => simp [smul_dotProduct] }
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply Subtype.ext
    ext j
    have h0 : θ c (Submodule.Quotient.mk (Pi.single j 1)) = 0 := by
      have := congrArg (fun f : Module.Dual ℚ Q => f (Submodule.Quotient.mk (Pi.single j 1))) hc
      simpa using this
    simp only [θ, LinearMap.coe_mk, AddHom.coe_mk] at h0
    rw [Submodule.liftQ_apply] at h0
    simpa [dotProduct, Pi.single_apply] using h0
  have hdim_Q : Module.finrank ℚ Q + Module.finrank ℚ (LinearMap.ker Φ) = m - 2 := by
    have hrnQ := LinearMap.finrank_range_add_finrank_ker (Submodule.mkQ (LinearMap.ker Φ))
    rw [Submodule.range_mkQ, Submodule.ker_mkQ, finrank_top, hdom] at hrnQ
    exact hrnQ
  have hK_le_Q : Module.finrank ℚ K ≤ Module.finrank ℚ Q := by
    calc
      Module.finrank ℚ K = Module.finrank ℚ (LinearMap.range θ) :=
        (LinearMap.finrank_range_of_inj hθ_inj).symm
      _ ≤ Module.finrank ℚ (Module.Dual ℚ Q) := Submodule.finrank_le _
      _ = Module.finrank ℚ Q := Subspace.dual_finrank_eq
  have hkdim_ge : Module.finrank ℚ (LinearMap.ker Φ) ≤
      Module.finrank ℚ (LinearMap.range (Matrix.transpose (matA m)).mulVecLin) := by
    have hrnA : Module.finrank ℚ (LinearMap.range (matA m).mulVecLin) +
        Module.finrank ℚ K = Module.finrank ℚ (Fin (m - 2) → ℚ) :=
      LinearMap.finrank_range_add_finrank_ker (matA m).mulVecLin
    rw [finrank_range_matA_transpose_eq m]
    omega
  have hle_fin : Module.finrank ℚ (LinearMap.range (Matrix.transpose (matA m)).mulVecLin) =
      Module.finrank ℚ (LinearMap.ker Φ) :=
    le_antisymm (Submodule.finrank_mono hsub) hkdim_ge
  have hker_eq_range : LinearMap.ker Φ = LinearMap.range (Matrix.transpose (matA m)).mulVecLin :=
    (Submodule.eq_of_le_of_finrank_eq hsub hle_fin).symm
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    rw [← hker_eq_range, hker_eq]
    intro c
    change dotProduct ((matM m).transpose.mulVec v) c.1 = 0
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    have hMc : (matM m).mulVec c.1 = 0 := by
      ext k
      have hklt : k.1 < 2 * m - 3 := k.2
      change ∑ i : Fin (m - 2), matM m k i * c.1 i = 0
      by_cases hodd : k.1 % 2 = 0
      · have hjlt : k.1 / 2 < m - 1 := by omega
        let j : Fin (m - 1) := ⟨k.1 / 2, hjlt⟩
        have hk_eq : k = evenRowEmbed hm j := by
          ext; simp only [evenRowEmbed, j]; omega
        rw [hk_eq]
        exact matM_evenRow_mulVec_eq_zero hm c j
      · have hilt : k.1 / 2 < m - 2 := by omega
        let idx : Fin (m - 2) := ⟨k.1 / 2, hilt⟩
        have hidx_val : 2 * idx.1 + 1 = k.1 := by show 2 * (k.1 / 2) + 1 = k.1; omega
        have hk_eq : k = oddRowEmbed hm idx := by
          ext; simp only [oddRowEmbed]; exact hidx_val.symm
        have hrow : ∀ i : Fin (m - 2), matM m k i = matA m idx i := fun i => by
          rw [hk_eq, matM_oddRow hm idx i]
        have hsum : ∑ i : Fin (m - 2), matM m k i * c.1 i =
            ((matA m).mulVec c.1) idx := by
          simp only [hrow, Matrix.mulVec, dotProduct]
        rw [hsum]
        have hc : (matA m).mulVec c.1 = 0 := c.2
        exact congrFun hc idx
    rw [hMc, dotProduct_zero]
  · rintro w ⟨v, rfl⟩
    let oddIdxOf : (k : Fin (2 * m - 3)) → k.1 % 2 = 1 → Fin (m - 2) :=
      fun k hk => ⟨k.1 / 2, by have := k.2; omega⟩
    let vExt : Fin (2 * m - 3) → ℚ := fun k =>
      if hk : k.1 % 2 = 1 then v (oddIdxOf k hk) else 0
    refine ⟨vExt, ?_⟩
    ext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    let oddRows : Finset (Fin (2 * m - 3)) := Finset.univ.filter (fun k => k.1 % 2 = 1)
    have hbij : ∑ i : Fin (m - 2), matA m i j * v i =
        ∑ k ∈ oddRows.attach, matM m k.1 j * v (oddIdxOf k.1 (Finset.mem_filter.mp k.2).2) := by
      refine Finset.sum_nbij' (fun i => ⟨oddRowEmbed hm i, by simp [oddRows, oddRowEmbed]⟩)
        (fun k => oddIdxOf k.1 (Finset.mem_filter.mp k.2).2) ?_ ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_attach _ _
      · intro k _; exact Finset.mem_univ _
      · intro i _; ext; simp only [oddIdxOf, oddRowEmbed]; omega
      · intro k _
        have hk : k.1.1 % 2 = 1 := (Finset.mem_filter.mp k.2).2
        apply Subtype.ext
        have hval : 2 * (k.1.1 / 2) + 1 = k.1.1 := by omega
        ext; simp only [oddRowEmbed, oddIdxOf]; exact hval
      · intro i _
        have hidx : oddIdxOf (oddRowEmbed hm i) (by simp [oddRowEmbed]) = i := by
          ext; simp only [oddIdxOf, oddRowEmbed]; omega
        rw [hidx, matM_oddRow hm i j]
    have hodd_filter : ∑ k ∈ oddRows.attach, matM m k.1 j * v (oddIdxOf k.1 (Finset.mem_filter.mp k.2).2) =
        ∑ k : Fin (2 * m - 3), matM m k j * vExt k := by
      calc
        ∑ k ∈ oddRows.attach, matM m k.1 j * v (oddIdxOf k.1 (Finset.mem_filter.mp k.2).2)
          = ∑ k ∈ oddRows.attach, (if hk : k.1.1 % 2 = 1 then v (oddIdxOf k.1 hk) else 0) * matM m k.1 j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk : k.1.1 % 2 = 1 := (Finset.mem_filter.mp k.2).2
              simp [hk, mul_comm]
        _ = ∑ k ∈ oddRows, (if hk : k.1 % 2 = 1 then v (oddIdxOf k hk) else 0) * matM m k j := by
              rw [Finset.sum_attach oddRows (fun k => (if hk : k.1 % 2 = 1 then v (oddIdxOf k hk) else 0) * matM m k j)]
        _ = ∑ k : Fin (2 * m - 3), matM m k j * vExt k := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : k.1 % 2 = 1 <;> simp [vExt, hk, mul_comm]
    show ∑ k : Fin (2 * m - 3), matM m k j * vExt k = ∑ i : Fin (m - 2), matA m i j * v i
    rw [← hodd_filter, ← hbij]

/-- **Full-Index Rank Equality (Corollary 5.9)**:
For every `m ≥ 3`, the `(2m - 3) × (m - 2)` matrix `M^{(m)}` and its
`(m - 2) × (m - 2)` odd-odd submatrix `A^{(m)}` have the exact same rational rank:
`finrank_ℚ (range ((M^{(m)})ᵀ)) = finrank_ℚ (range (A^{(m)}))`. -/
theorem finrank_range_matM_transpose_eq {m : ℕ} (hm : 3 ≤ m) :
    Module.finrank ℚ (LinearMap.range (Matrix.transpose (matM m)).mulVecLin) =
      Module.finrank ℚ (LinearMap.range (matA m).mulVecLin) := by
  rw [range_matM_transpose_eq_range_matA_transpose hm, finrank_range_matA_transpose_eq m]

/-! ### Extended All-Convergent Matrix `matMAll m` (Including `Z_1 = ζ^m(2m - 1, 1)`) Rank Reduction -/

/-- **Annihilation of the `Z_1 = ζ^m(2m - 1, 1)` Row on `ker (matA m)`**:
For every `m ≥ 3` and every `c ∈ ker (matA m)`, the `a = 1` row of `matMAll m` (which is
identically `-1`) annihilates `c` because `∑ i, c_1 i = 0` (`ker_matA_sum_eq_zero`). -/
theorem matMAll_oneRow_mulVec_eq_zero {m : ℕ} (hm : 3 ≤ m)
    (c : LinearMap.ker (matA m).mulVecLin) (k : Fin (2 * m - 2)) (hk : k.1 = 0) :
    ∑ i : Fin (m - 2), matMAll m k i * c.1 i = 0 := by
  have hsum : ∑ i : Fin (m - 2), c.1 i = 0 := ker_matA_sum_eq_zero hm c.1 c.2
  calc
    ∑ i : Fin (m - 2), matMAll m k i * c.1 i
      = ∑ i : Fin (m - 2), (-1 : ℚ) * c.1 i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hk_eq : k = oneRowEmbed (by omega : 2 ≤ m) := Fin.ext hk
          rw [hk_eq, matMAll_oneRow (by omega) i]
    _ = -(∑ i : Fin (m - 2), c.1 i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hsum, neg_zero]

/-- **All-Convergent Row-Space Identity (`m ≥ 2`)**:
For every `m ≥ 2`, every row of the complete `(2m - 2) × (m - 2)` Brown coaction matrix
`matMAll m` (covering ALL `2m - 2` convergent double zeta indices `1 ≤ a ≤ 2m - 2`, including
`Z_1 = ζ^m(2m - 1, 1)`) lies in `range ((A^{(m)})ᵀ)`, and therefore
`range ((M^{(m,all)})ᵀ) = range ((A^{(m)})ᵀ)`. -/
theorem range_matMAll_transpose_eq_range_matA_transpose {m : ℕ} (hm : 2 ≤ m) :
    LinearMap.range (Matrix.transpose (matMAll m)).mulVecLin =
      LinearMap.range (Matrix.transpose (matA m)).mulVecLin := by
  by_cases hm2 : m = 2
  · subst hm2
    have h1 : LinearMap.range (Matrix.transpose (matMAll 2)).mulVecLin = ⊥ :=
      le_antisymm (by rintro w ⟨v, rfl⟩; ext j; exact Fin.elim0 j) bot_le
    have h2 : LinearMap.range (Matrix.transpose (matA 2)).mulVecLin = ⊥ :=
      le_antisymm (by rintro w ⟨v, rfl⟩; ext j; exact Fin.elim0 j) bot_le
    rw [h1, h2]
  · have hm3 : 3 ≤ m := by omega
    let K : Submodule ℚ (Fin (m - 2) → ℚ) := LinearMap.ker (matA m).mulVecLin
    let Φ : (Fin (m - 2) → ℚ) →ₗ[ℚ] Module.Dual ℚ K :=
      { toFun := fun w =>
          { toFun := fun c => dotProduct w c.1
            map_add' := fun c₁ c₂ => by simp [dotProduct_add]
            map_smul' := fun r c => by simp [dotProduct_smul] }
        map_add' := fun w₁ w₂ => by ext c; simp [add_dotProduct]
        map_smul' := fun r w => by ext c; simp [smul_dotProduct] }
    have hker_eq : ∀ w : Fin (m - 2) → ℚ, w ∈ LinearMap.ker Φ ↔ ∀ c : K, dotProduct w c.1 = 0 := by
      intro w
      simp only [LinearMap.mem_ker]
      constructor
      · intro hw c; exact congrArg (fun f : Module.Dual ℚ K => f c) hw
      · intro h; ext c; exact h c
    have hsub : LinearMap.range (Matrix.transpose (matA m)).mulVecLin ≤ LinearMap.ker Φ := by
      rintro w ⟨v, rfl⟩
      rw [hker_eq]
      intro c
      change dotProduct ((matA m).transpose.mulVec v) c.1 = 0
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      have hc : (matA m).mulVec c.1 = 0 := c.2
      rw [hc, dotProduct_zero]
    have hdom : Module.finrank ℚ (Fin (m - 2) → ℚ) = m - 2 := by
      rw [Module.finrank_fintype_fun_eq_card (R := ℚ), Fintype.card_fin]
    let Q := (Fin (m - 2) → ℚ) ⧸ LinearMap.ker Φ
    let θ : K →ₗ[ℚ] Module.Dual ℚ Q :=
      { toFun := fun c =>
          Submodule.liftQ (LinearMap.ker Φ)
            { toFun := fun x => dotProduct c.1 x
              map_add' := fun x₁ x₂ => dotProduct_add c.1 x₁ x₂
              map_smul' := fun r x => dotProduct_smul r c.1 x }
            (fun x hx => by
              rw [LinearMap.mem_ker]
              change dotProduct c.1 x = 0
              rw [dotProduct_comm]
              exact (hker_eq x).mp hx c)
        map_add' := fun c₁ c₂ => by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H x => simp [add_dotProduct]
        map_smul' := fun r c => by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H x => simp [smul_dotProduct] }
    have hθ_inj : Function.Injective θ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      apply Subtype.ext
      ext j
      have h0 : θ c (Submodule.Quotient.mk (Pi.single j 1)) = 0 := by
        have := congrArg (fun f : Module.Dual ℚ Q => f (Submodule.Quotient.mk (Pi.single j 1))) hc
        simpa using this
      simp only [θ, LinearMap.coe_mk, AddHom.coe_mk] at h0
      rw [Submodule.liftQ_apply] at h0
      simpa [dotProduct, Pi.single_apply] using h0
    have hdim_Q : Module.finrank ℚ Q + Module.finrank ℚ (LinearMap.ker Φ) = m - 2 := by
      have hrnQ := LinearMap.finrank_range_add_finrank_ker (Submodule.mkQ (LinearMap.ker Φ))
      rw [Submodule.range_mkQ, Submodule.ker_mkQ, finrank_top, hdom] at hrnQ
      exact hrnQ
    have hK_le_Q : Module.finrank ℚ K ≤ Module.finrank ℚ Q := by
      calc
        Module.finrank ℚ K = Module.finrank ℚ (LinearMap.range θ) :=
          (LinearMap.finrank_range_of_inj hθ_inj).symm
        _ ≤ Module.finrank ℚ (Module.Dual ℚ Q) := Submodule.finrank_le _
        _ = Module.finrank ℚ Q := Subspace.dual_finrank_eq
    have hkdim_ge : Module.finrank ℚ (LinearMap.ker Φ) ≤
        Module.finrank ℚ (LinearMap.range (Matrix.transpose (matA m)).mulVecLin) := by
      have hrnA : Module.finrank ℚ (LinearMap.range (matA m).mulVecLin) +
          Module.finrank ℚ K = Module.finrank ℚ (Fin (m - 2) → ℚ) :=
        LinearMap.finrank_range_add_finrank_ker (matA m).mulVecLin
      rw [finrank_range_matA_transpose_eq m]
      omega
    have hle_fin : Module.finrank ℚ (LinearMap.range (Matrix.transpose (matA m)).mulVecLin) =
        Module.finrank ℚ (LinearMap.ker Φ) :=
      le_antisymm (Submodule.finrank_mono hsub) hkdim_ge
    have hker_eq_range : LinearMap.ker Φ = LinearMap.range (Matrix.transpose (matA m)).mulVecLin :=
      (Submodule.eq_of_le_of_finrank_eq hsub hle_fin).symm
    apply le_antisymm
    · rintro w ⟨v, rfl⟩
      rw [← hker_eq_range, hker_eq]
      intro c
      change dotProduct ((matMAll m).transpose.mulVec v) c.1 = 0
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      have hMAllc : (matMAll m).mulVec c.1 = 0 := by
        ext k
        change ∑ i : Fin (m - 2), matMAll m k i * c.1 i = 0
        by_cases hk0 : k.1 = 0
        · exact matMAll_oneRow_mulVec_eq_zero hm3 c k hk0
        · have hklt : k.1 - 1 < 2 * m - 3 := by have := k.2; omega
          let k' : Fin (2 * m - 3) := ⟨k.1 - 1, hklt⟩
          have hk_eq : k = twoPlusEmbed hm k' := by ext; simp [twoPlusEmbed, k']; omega
          rw [hk_eq]
          simp_rw [matMAll_twoPlus hm k']
          by_cases hodd : k'.1 % 2 = 0
          · have hjlt : k'.1 / 2 < m - 1 := by have := k'.2; omega
            let j : Fin (m - 1) := ⟨k'.1 / 2, hjlt⟩
            have hk'_eq : k' = evenRowEmbed hm3 j := by
              ext; simp only [evenRowEmbed, j]; omega
            rw [hk'_eq]
            exact matM_evenRow_mulVec_eq_zero hm3 c j
          · have hilt : k'.1 / 2 < m - 2 := by have := k'.2; omega
            let idx : Fin (m - 2) := ⟨k'.1 / 2, hilt⟩
            have hk'_eq : k' = oddRowEmbed hm3 idx := by
              ext; simp only [oddRowEmbed, idx]; omega
            rw [hk'_eq]
            have hrow : ∀ i : Fin (m - 2), matM m (oddRowEmbed hm3 idx) i = matA m idx i :=
              fun i => matM_oddRow hm3 idx i
            have hsum : ∑ i : Fin (m - 2), matM m (oddRowEmbed hm3 idx) i * c.1 i =
                ((matA m).mulVec c.1) idx := by
              simp only [hrow, Matrix.mulVec, dotProduct]
            rw [hsum]
            have hc : (matA m).mulVec c.1 = 0 := c.2
            exact congrFun hc idx
      rw [hMAllc, dotProduct_zero]
    · rintro w ⟨v, rfl⟩
      let oddIdxOf : (k : Fin (2 * m - 2)) → k.1 ≥ 2 ∧ k.1 % 2 = 0 → Fin (m - 2) :=
        fun k hk => ⟨(k.1 - 2) / 2, by have := k.2; omega⟩
      let vExt : Fin (2 * m - 2) → ℚ := fun k =>
        if hk : 2 ≤ k.1 ∧ k.1 % 2 = 0 then v (oddIdxOf k hk) else 0
      refine ⟨vExt, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      let oddRows : Finset (Fin (2 * m - 2)) := Finset.univ.filter (fun k => 2 ≤ k.1 ∧ k.1 % 2 = 0)
      have hbij : ∑ i : Fin (m - 2), matA m i j * v i =
          ∑ k ∈ oddRows.attach, matMAll m k.1 j * v (oddIdxOf k.1 (Finset.mem_filter.mp k.2).2) := by
        refine Finset.sum_nbij' (fun i => ⟨oddRowEmbedAll hm i, by simp [oddRows, oddRowEmbedAll]⟩)
          (fun k => oddIdxOf k.1 (Finset.mem_filter.mp k.2).2) ?_ ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_attach _ _
        · intro k _; exact Finset.mem_univ _
        · intro i _; ext; simp only [oddIdxOf, oddRowEmbedAll]; omega
        · intro k _
          have hk : 2 ≤ k.1.1 ∧ k.1.1 % 2 = 0 := (Finset.mem_filter.mp k.2).2
          apply Subtype.ext
          have hval : 2 * ((k.1.1 - 2) / 2) + 2 = k.1.1 := by omega
          ext; simp only [oddRowEmbedAll, oddIdxOf]; exact hval
        · intro i _
          have hidx : oddIdxOf (oddRowEmbedAll hm i) (by simp [oddRowEmbedAll]) = i := by
            ext; simp only [oddIdxOf, oddRowEmbedAll]; omega
          rw [hidx, matMAll_oddRow hm i j]
      have hodd_filter : ∑ k ∈ oddRows.attach, matMAll m k.1 j * v (oddIdxOf k.1 (Finset.mem_filter.mp k.2).2) =
          ∑ k : Fin (2 * m - 2), matMAll m k j * vExt k := by
        calc
          ∑ k ∈ oddRows.attach, matMAll m k.1 j * v (oddIdxOf k.1 (Finset.mem_filter.mp k.2).2)
            = ∑ k ∈ oddRows.attach, (if hk : 2 ≤ k.1.1 ∧ k.1.1 % 2 = 0 then v (oddIdxOf k.1 hk) else 0) *
                matMAll m k.1 j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have hk : 2 ≤ k.1.1 ∧ k.1.1 % 2 = 0 := (Finset.mem_filter.mp k.2).2
                simp [hk, mul_comm]
          _ = ∑ k ∈ oddRows, (if hk : 2 ≤ k.1 ∧ k.1 % 2 = 0 then v (oddIdxOf k hk) else 0) *
                matMAll m k j := by
                rw [Finset.sum_attach oddRows (fun k => (if hk : 2 ≤ k.1 ∧ k.1 % 2 = 0 then v (oddIdxOf k hk) else 0) * matMAll m k j)]
          _ = ∑ k : Fin (2 * m - 2), matMAll m k j * vExt k := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : 2 ≤ k.1 ∧ k.1 % 2 = 0 <;> simp [vExt, hk, mul_comm]
      show ∑ k : Fin (2 * m - 2), matMAll m k j * vExt k = ∑ i : Fin (m - 2), matA m i j * v i
      rw [← hodd_filter, ← hbij]

/-- **All-Convergent Rank Equality (`m ≥ 2`)**:
For every `m ≥ 2`, the complete `(2m - 2) × (m - 2)` Brown coaction matrix `matMAll m` (covering
ALL convergent descending double zeta indices `1 ≤ a ≤ 2m - 2`, including `Z_1 = ζ^m(2m - 1, 1)`)
and the `(m - 2) × (m - 2)` odd-odd submatrix `A^{(m)}` have the exact same rational rank. -/
theorem finrank_range_matMAll_transpose_eq {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℚ (LinearMap.range (Matrix.transpose (matMAll m)).mulVecLin) =
      Module.finrank ℚ (LinearMap.range (matA m).mulVecLin) := by
  rw [range_matMAll_transpose_eq_range_matA_transpose hm, finrank_range_matA_transpose_eq m]

end ZagierDZ

