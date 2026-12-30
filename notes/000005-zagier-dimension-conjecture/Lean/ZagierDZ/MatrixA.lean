import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Section 3 & 4: The Odd-Odd Derivation Matrix `A^{(m)}` and Antisymmetry of `ker(A^{(m)})`

For an even weight `k = 2 * m` with `m ≥ 3`, the odd integers in `{3, 5, ..., 2m - 3}` are
indexed by `Fin (m - 2)` via `oddIdx m i = 2 * i + 3`.
We define the `(m - 2) × (m - 2)` rational matrix `matA m` with entries
  `A_{a, r} = C(r - 1, 2m - a - 1) - C(r - 1, a - 1) + δ_{a, r}`
and prove:
- `matA_add_rev`: row symmetry `A_{a, r} + A_{2m - a, r} = δ_{a, r} + δ_{2m - a, r}`
- `ker_matA_antisymm`: every `c ∈ ker(matA m)` satisfies `c_{2m - a} = -c_a`.
-/

namespace ZagierDZ

/-- The bijection `Fin (m - 2) → ℕ` indexing the odd integers `3, 5, ..., 2m - 3`. -/
def oddIdx (m : ℕ) (i : Fin (m - 2)) : ℕ := 2 * i.1 + 3

/-- Reversal involution `i ↦ (m - 3) - i` on `Fin (m - 2)`, satisfying `oddIdx m i + oddIdx m (revIdx m i) = 2m`. -/
def revIdx (m : ℕ) (i : Fin (m - 2)) : Fin (m - 2) :=
  ⟨m - 3 - i.1, by omega⟩

lemma revIdx_involutive (m : ℕ) (i : Fin (m - 2)) : revIdx m (revIdx m i) = i := by
  ext
  simp only [revIdx]
  omega

lemma oddIdx_revIdx {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) :
    oddIdx m (revIdx m i) = 2 * m - oddIdx m i := by
  simp only [oddIdx, revIdx]
  omega

lemma oddIdx_lt {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) : oddIdx m i < 2 * m := by
  simp only [oddIdx]
  omega

lemma oddIdx_ge_three (m : ℕ) (i : Fin (m - 2)) : 3 ≤ oddIdx m i := by
  simp only [oddIdx]
  omega

lemma oddIdx_pred_even {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) :
    oddIdx m i - 1 = 2 * i.1 + 2 := by
  simp only [oddIdx]; omega

lemma oddIdx_compl_sub_one {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) :
    2 * m - oddIdx m i - 1 = oddIdx m (revIdx m i) - 1 := by
  rw [oddIdx_revIdx hm i]

lemma oddIdx_injective (m : ℕ) : Function.Injective (oddIdx m) := by
  intro i j h
  ext
  simp only [oddIdx] at h
  omega

/-- The `(m - 2) × (m - 2)` rational matrix `A^{(m)}` encoding the length-2 projection
under Brown's normalized embedding `φ : H_{2m} ↪ U_{2m}` of the odd-odd motivic double
zeta values `ζ^m(2m - a, a)` (`a ∈ {3, 5, ..., 2m - 3}`):
  `A_{a, r} = C(r - 1, 2m - a - 1) - C(r - 1, a - 1) + δ_{a, r}`. -/
def matA (m : ℕ) : Matrix (Fin (m - 2)) (Fin (m - 2)) ℚ :=
  fun i j =>
    let a := oddIdx m i
    let r := oddIdx m j
    ((Nat.choose (r - 1) (2 * m - a - 1) : ℚ) - (Nat.choose (r - 1) (a - 1) : ℚ))
      + (if a = r then 1 else 0)

lemma matA_apply (m : ℕ) (i j : Fin (m - 2)) :
    matA m i j =
      ((Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m i - 1) : ℚ)
        - (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℚ))
      + (if oddIdx m i = oddIdx m j then 1 else 0) := rfl

lemma matA_apply_eq {m : ℕ} (hm : 3 ≤ m) (i j : Fin (m - 2)) :
    matA m i j =
      ((Nat.choose (oddIdx m j - 1) (oddIdx m (revIdx m i) - 1) : ℚ)
        - (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℚ))
      + (if i = j then 1 else 0) := by
  rw [matA_apply, oddIdx_compl_sub_one hm i]
  have hiff : oddIdx m i = oddIdx m j ↔ i = j := (oddIdx_injective m).eq_iff
  simp [hiff]

/-- **Lemma 4.1 (Row symmetry)**: `A_{a, r} + A_{2m - a, r} = δ_{a, r} + δ_{2m - a, r}`. -/
theorem matA_add_rev {m : ℕ} (hm : 3 ≤ m) (i j : Fin (m - 2)) :
    matA m i j + matA m (revIdx m i) j =
      (if i = j then 1 else 0) + (if revIdx m i = j then 1 else 0) := by
  rw [matA_apply_eq hm i j, matA_apply_eq hm (revIdx m i) j, revIdx_involutive]
  ring

/-- **Theorem 4.2 (Antisymmetry of `ker(A^{(m)})`)**: every `c ∈ ker(A^{(m)})` satisfies
`c_{2m - a} = -c_a`. -/
theorem ker_matA_antisymm {m : ℕ} (hm : 3 ≤ m)
    (c : Fin (m - 2) → ℚ) (hc : (matA m).mulVec c = 0)
    (i : Fin (m - 2)) : c (revIdx m i) = -c i := by
  have h0 : ((matA m).mulVec c) i = 0 := congrFun hc i
  have h1 : ((matA m).mulVec c) (revIdx m i) = 0 := congrFun hc (revIdx m i)
  simp only [Matrix.mulVec, dotProduct] at h0 h1
  have hsum : ∑ j, (matA m i j + matA m (revIdx m i) j) * c j = 0 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, h0, h1, add_zero]
  have hsimp : ∑ j, (matA m i j + matA m (revIdx m i) j) * c j =
      c i + c (revIdx m i) := by
    have hcongr : ∑ j, (matA m i j + matA m (revIdx m i) j) * c j =
        ∑ j, ((if i = j then (1 : ℚ) else 0) + (if revIdx m i = j then 1 else 0)) * c j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [matA_add_rev hm i j]
    rw [hcongr]
    simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  linarith

/-- In particular, when `revIdx m i = i` (i.e. `a = 2m - a = m - 1`), `c i = 0`. -/
theorem ker_matA_middle_zero {m : ℕ} (hm : 3 ≤ m)
    (c : Fin (m - 2) → ℚ) (hc : (matA m).mulVec c = 0)
    {i : Fin (m - 2)} (hi : revIdx m i = i) : c i = 0 := by
  have h := ker_matA_antisymm hm c hc i
  rw [hi] at h
  linarith

/-- Explicit expansion of `(matA m *ᵥ c) i` when `c` is extended to `extendC hm c : ℕ → ℚ`. -/
def extendC {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ) (r : ℕ) : ℚ :=
  if h : 3 ≤ r ∧ r ≤ 2 * m - 3 then
    c ⟨(r - 3) / 2, by omega⟩
  else 0

lemma extendC_oddIdx {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ) (j : Fin (m - 2)) :
    extendC hm c (oddIdx m j) = c j := by
  have h3 : 3 ≤ oddIdx m j := oddIdx_ge_three m j
  have hle : oddIdx m j ≤ 2 * m - 3 := by
    simp only [oddIdx]; omega
  simp only [extendC, h3, hle, and_self, ↓reduceDIte]
  congr 1; ext; simp only [oddIdx]; omega

lemma extendC_out_of_range {m : ℕ} (hm : 3 ≤ m) (c : Fin (m - 2) → ℚ) {r : ℕ}
    (hr : r < 3 ∨ 2 * m - 3 < r) : extendC hm c r = 0 := by
  simp only [extendC]
  split_ifs with h
  · omega
  · rfl

/-- General square-matrix transpose kernel equality over `ℚ`:
for any finite square matrix `M : Matrix α α ℚ`, the pairing
`(u, v) ↦ ∑ i, u i * v i` identifies `ker(Mᵀ)` with a subspace of the dual of `range M`,
and conversely, yielding `finrank_ℚ (ker Mᵀ) = finrank_ℚ (ker M)`. -/
theorem finrank_ker_transpose_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℚ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.transpose M).mulVecLin) =
      Module.finrank ℚ (LinearMap.ker M.mulVecLin) := by
  have hle : ∀ N : Matrix α α ℚ,
      Module.finrank ℚ (LinearMap.ker N.mulVecLin) ≤
        Module.finrank ℚ (LinearMap.ker (Matrix.transpose N).mulVecLin) := by
    intro N
    let W := LinearMap.range N.mulVecLin
    let Φ : (α → ℚ) →ₗ[ℚ] Module.Dual ℚ W :=
      { toFun := fun u =>
          { toFun := fun w => dotProduct u w.1
            map_add' := fun w₁ w₂ => by simp [dotProduct_add]
            map_smul' := fun r w => by simp [dotProduct_smul] }
        map_add' := fun u₁ u₂ => by ext w; simp [add_dotProduct]
        map_smul' := fun r u => by ext w; simp [smul_dotProduct] }
    have hker : LinearMap.ker Φ = LinearMap.ker (Matrix.transpose N).mulVecLin := by
      ext u
      simp only [LinearMap.mem_ker]
      constructor
      · intro hu
        ext j
        change (Matrix.transpose N).mulVec u j = 0
        have hje : Φ u ⟨N.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ = 0 := by
          rw [hu]; rfl
        have hdot : dotProduct u (N.mulVec (Pi.single j 1)) = ((Matrix.transpose N).mulVec u) j := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          simp [dotProduct, Pi.single_apply]
        rw [← hdot]
        exact hje
      · intro hu
        ext ⟨w, hw⟩
        rcases hw with ⟨x, rfl⟩
        change dotProduct u (N.mulVec x) = 0
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hu' : (Matrix.transpose N).mulVec u = 0 := hu
        rw [hu', zero_dotProduct]
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hrnN := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    have hsub : Module.finrank ℚ (LinearMap.range Φ) ≤
        Module.finrank ℚ (LinearMap.range N.mulVecLin) :=
      (Submodule.finrank_le (LinearMap.range Φ)).trans_eq Subspace.dual_finrank_eq
    rw [hker] at hrn
    omega
  have h1 := hle M
  have h2 := hle (Matrix.transpose M)
  rw [Matrix.transpose_transpose] at h2
  omega

/-- Corollary (Transpose rank equality): for any finite square matrix `M : Matrix α α ℚ`,
`finrank_ℚ (range Mᵀ) = finrank_ℚ (range M)`. -/
theorem finrank_range_transpose_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℚ) :
    Module.finrank ℚ (LinearMap.range (Matrix.transpose M).mulVecLin) =
      Module.finrank ℚ (LinearMap.range M.mulVecLin) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.transpose M).mulVecLin
  have hker := finrank_ker_transpose_eq M
  omega

/-- Left-kernel / right-kernel dimension equality for `A^{(m)}`:
`finrank_ℚ (ker ((A^{(m)})ᵀ)) = finrank_ℚ (ker (A^{(m)}))`. -/
theorem finrank_ker_matA_transpose_eq (m : ℕ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.transpose (matA m)).mulVecLin) =
      Module.finrank ℚ (LinearMap.ker (matA m).mulVecLin) :=
  finrank_ker_transpose_eq (matA m)

/-- Transpose rank equality for `A^{(m)}`:
`finrank_ℚ (range ((A^{(m)})ᵀ)) = finrank_ℚ (range (A^{(m)}))`. -/
theorem finrank_range_matA_transpose_eq (m : ℕ) :
    Module.finrank ℚ (LinearMap.range (Matrix.transpose (matA m)).mulVecLin) =
      Module.finrank ℚ (LinearMap.range (matA m).mulVecLin) :=
  finrank_range_transpose_eq (matA m)

/-! ### Explicit Baumard–Schneps Symmetry & Canonical Isomorphism `ker(A) ≃ ker(Aᵀ)` -/

/-- Diagonal weighting matrix `D^{(m)}` with entries `D_{i,i} = C(2m - 2, 2i + 2)⁻¹`. -/
def matD (m : ℕ) : Matrix (Fin (m - 2)) (Fin (m - 2)) ℚ :=
  fun i j => if i = j then (Nat.choose (2 * m - 2) (2 * i.1 + 2) : ℚ)⁻¹ else 0

/-- Anti-unitriangular binomial matrix `B^{(m)}` with entries `B_{i,j} = C(2j + 2, 2m - 4 - 2i)`. -/
def matB (m : ℕ) : Matrix (Fin (m - 2)) (Fin (m - 2)) ℚ :=
  fun i j => (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * i.1) : ℚ)

lemma choose_two_mul_add_two_pos {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) :
    0 < Nat.choose (2 * m - 2) (2 * i.1 + 2) :=
  Nat.choose_pos (by omega)

lemma matD_transpose (m : ℕ) : Matrix.transpose (matD m) = matD m := by
  ext i j
  simp only [Matrix.transpose_apply, matD]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

lemma matB_eq_zero_of_lt {m : ℕ} (i j : Fin (m - 2)) (h : i.1 + j.1 < m - 3) :
    matB m i j = 0 := by
  simp only [matB]
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma matB_anti_diag {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) :
    matB m i ⟨m - 3 - i.1, by omega⟩ = 1 := by
  simp only [matB]
  have heq : 2 * (m - 3 - i.1) + 2 = 2 * m - 4 - 2 * i.1 := by omega
  rw [heq, Nat.choose_self, Nat.cast_one]

/-- Symmetry of the diagonal-times-`B` entry:
`C(2j + 2, 2m - 4 - 2i) / C(2m - 2, 2i + 2) = C(2i + 2, 2m - 4 - 2j) / C(2m - 2, 2j + 2)`. -/
lemma choose_matD_matB_symm {m : ℕ} (hm : 3 ≤ m) (i j : Fin (m - 2)) :
    (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * i.1) : ℚ) /
        (Nat.choose (2 * m - 2) (2 * i.1 + 2) : ℚ) =
      (Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * j.1) : ℚ) /
        (Nat.choose (2 * m - 2) (2 * j.1 + 2) : ℚ) := by
  have hdi : (Nat.choose (2 * m - 2) (2 * i.1 + 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (choose_two_mul_add_two_pos hm i))
  have hdj : (Nat.choose (2 * m - 2) (2 * j.1 + 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (choose_two_mul_add_two_pos hm j))
  rw [div_eq_div_iff hdi hdj]
  by_cases hsum : i.1 + j.1 + 3 < m
  · have h1 : Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * i.1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * j.1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  · have hsum' : m ≤ i.1 + j.1 + 3 := by omega
    have hcross :
        Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * i.1) * Nat.choose (2 * m - 2) (2 * j.1 + 2) =
        Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * j.1) * Nat.choose (2 * m - 2) (2 * i.1 + 2) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial
        (show 2 * m - 4 - 2 * i.1 ≤ 2 * j.1 + 2 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial
        (show 2 * j.1 + 2 ≤ 2 * m - 2 by omega)
      have h3 := Nat.choose_mul_factorial_mul_factorial
        (show 2 * m - 4 - 2 * j.1 ≤ 2 * i.1 + 2 by omega)
      have h4 := Nat.choose_mul_factorial_mul_factorial
        (show 2 * i.1 + 2 ≤ 2 * m - 2 by omega)
      have hsub_i : 2 * j.1 + 2 - (2 * m - 4 - 2 * i.1) = 2 * i.1 + 2 * j.1 + 6 - 2 * m := by omega
      have hsub_j : 2 * i.1 + 2 - (2 * m - 4 - 2 * j.1) = 2 * i.1 + 2 * j.1 + 6 - 2 * m := by omega
      have hcomp_i : 2 * m - 2 - (2 * i.1 + 2) = 2 * m - 4 - 2 * i.1 := by omega
      have hcomp_j : 2 * m - 2 - (2 * j.1 + 2) = 2 * m - 4 - 2 * j.1 := by omega
      rw [hsub_i] at h1
      rw [hcomp_j] at h2
      rw [hsub_j] at h3
      rw [hcomp_i] at h4
      have heq :
          (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * i.1) * Nat.choose (2 * m - 2) (2 * j.1 + 2)) *
            (Nat.factorial (2 * i.1 + 2) * Nat.factorial (2 * j.1 + 2) *
              Nat.factorial (2 * m - 2) * Nat.factorial (2 * m - 4 - 2 * i.1) *
              Nat.factorial (2 * m - 4 - 2 * j.1) *
              Nat.factorial (2 * i.1 + 2 * j.1 + 6 - 2 * m)) =
          (Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * j.1) * Nat.choose (2 * m - 2) (2 * i.1 + 2)) *
            (Nat.factorial (2 * i.1 + 2) * Nat.factorial (2 * j.1 + 2) *
              Nat.factorial (2 * m - 2) * Nat.factorial (2 * m - 4 - 2 * i.1) *
              Nat.factorial (2 * m - 4 - 2 * j.1) *
              Nat.factorial (2 * i.1 + 2 * j.1 + 6 - 2 * m)) := by
        calc
          (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * i.1) * Nat.choose (2 * m - 2) (2 * j.1 + 2)) *
              (Nat.factorial (2 * i.1 + 2) * Nat.factorial (2 * j.1 + 2) *
                Nat.factorial (2 * m - 2) * Nat.factorial (2 * m - 4 - 2 * i.1) *
                Nat.factorial (2 * m - 4 - 2 * j.1) *
                Nat.factorial (2 * i.1 + 2 * j.1 + 6 - 2 * m))
            = Nat.factorial (2 * i.1 + 2) * Nat.factorial (2 * m - 2) *
                ((Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * i.1) *
                    Nat.factorial (2 * m - 4 - 2 * i.1) *
                    Nat.factorial (2 * i.1 + 2 * j.1 + 6 - 2 * m)) *
                  (Nat.choose (2 * m - 2) (2 * j.1 + 2) *
                    Nat.factorial (2 * j.1 + 2) *
                    Nat.factorial (2 * m - 4 - 2 * j.1))) := by ring
          _ = Nat.factorial (2 * i.1 + 2) * Nat.factorial (2 * m - 2) *
                (Nat.factorial (2 * j.1 + 2) * Nat.factorial (2 * m - 2)) := by rw [h1, h2]
          _ = Nat.factorial (2 * j.1 + 2) * Nat.factorial (2 * m - 2) *
                ((Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * j.1) *
                    Nat.factorial (2 * m - 4 - 2 * j.1) *
                    Nat.factorial (2 * i.1 + 2 * j.1 + 6 - 2 * m)) *
                  (Nat.choose (2 * m - 2) (2 * i.1 + 2) *
                    Nat.factorial (2 * i.1 + 2) *
                    Nat.factorial (2 * m - 4 - 2 * i.1))) := by rw [h3, h4]; ring
          _ = (Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * j.1) * Nat.choose (2 * m - 2) (2 * i.1 + 2)) *
              (Nat.factorial (2 * i.1 + 2) * Nat.factorial (2 * j.1 + 2) *
                Nat.factorial (2 * m - 2) * Nat.factorial (2 * m - 4 - 2 * i.1) *
                Nat.factorial (2 * m - 4 - 2 * j.1) *
                Nat.factorial (2 * i.1 + 2 * j.1 + 6 - 2 * m)) := by ring
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
          (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)) heq
    exact_mod_cast hcross

private lemma mul_matD_mul_matB_apply {m : ℕ} (_hm : 3 ≤ m) (M : Matrix (Fin (m - 2)) (Fin (m - 2)) ℚ)
    (i j : Fin (m - 2)) :
    ((M * matD m) * matB m) i j =
      (∑ x : Fin (m - 2), M i x * (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
        (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ)) := by
  simp only [Matrix.mul_apply, matD, matB]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **Theorem 4.4(a) (Baumard–Schneps Matrix Symmetry)**:
The matrix `(matA m)ᵀ * matD m * matB m` is symmetric for every `m ≥ 3`. -/
theorem matA_transpose_mul_matD_mul_matB_symm {m : ℕ} (hm : 3 ≤ m) :
    Matrix.transpose ((Matrix.transpose (matA m) * matD m) * matB m) =
      (Matrix.transpose (matA m) * matD m) * matB m := by
  ext i j
  rw [Matrix.transpose_apply, mul_matD_mul_matB_apply hm, mul_matD_mul_matB_apply hm]
  have hexpand : ∀ p q : Fin (m - 2),
      ∑ x : Fin (m - 2),
        Matrix.transpose (matA m) p x * (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
          (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) =
      (∑ x : Fin (m - 2),
        (Nat.choose (2 * p.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) *
          (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
          (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ)) -
      (∑ x : Fin (m - 2),
        (Nat.choose (2 * p.1 + 2) (2 * x.1 + 2) : ℚ) *
          (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
          (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ)) +
      (Nat.choose (2 * m - 2) (2 * p.1 + 2) : ℚ)⁻¹ *
        (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * p.1) : ℚ) := by
    intro p q
    simp only [Matrix.transpose_apply, matA_apply]
    simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h3 :
        ∑ x : Fin (m - 2),
          (if oddIdx m x = oddIdx m p then (1 : ℚ) else 0) *
            (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
            (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) =
        (Nat.choose (2 * m - 2) (2 * p.1 + 2) : ℚ)⁻¹ *
          (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * p.1) : ℚ) := by
      have hiff : ∀ x : Fin (m - 2), (oddIdx m x = oddIdx m p) ↔ x = p := fun x =>
        ⟨fun h => oddIdx_injective m h, fun h => by rw [h]⟩
      simp_rw [hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hs1 :
        ∑ x : Fin (m - 2),
          (Nat.choose (oddIdx m p - 1) (2 * m - oddIdx m x - 1) : ℚ) *
            (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
            (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) =
        ∑ x : Fin (m - 2),
          (Nat.choose (2 * p.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) *
            (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
            (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) :=
      Finset.sum_congr rfl fun x _ => by
        have hp : oddIdx m p - 1 = 2 * p.1 + 2 := by simp only [oddIdx]; omega
        have hq : 2 * m - oddIdx m x - 1 = 2 * m - 4 - 2 * x.1 := by simp only [oddIdx]; omega
        rw [hp, hq]
    have hs2 :
        ∑ x : Fin (m - 2),
          (Nat.choose (oddIdx m p - 1) (oddIdx m x - 1) : ℚ) *
            (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
            (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) =
        ∑ x : Fin (m - 2),
          (Nat.choose (2 * p.1 + 2) (2 * x.1 + 2) : ℚ) *
            (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
            (Nat.choose (2 * q.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) :=
      Finset.sum_congr rfl fun x _ => by
        have hp : oddIdx m p - 1 = 2 * p.1 + 2 := by simp only [oddIdx]; omega
        have hq : oddIdx m x - 1 = 2 * x.1 + 2 := by simp only [oddIdx]; omega
        rw [hp, hq]
    rw [h3, hs1, hs2]
  rw [hexpand i j, hexpand j i]
  have hT1 :
      ∑ x : Fin (m - 2),
        (Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) *
          (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
          (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) =
      ∑ x : Fin (m - 2),
        (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) *
          (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
          (Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) :=
    Finset.sum_congr rfl fun x _ => by ring
  have hT2 :
      ∑ x : Fin (m - 2),
        (Nat.choose (2 * i.1 + 2) (2 * x.1 + 2) : ℚ) *
          (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
          (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) =
      ∑ x : Fin (m - 2),
        (Nat.choose (2 * j.1 + 2) (2 * x.1 + 2) : ℚ) *
          (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
          (Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) := by
    let revEquiv : Fin (m - 2) ≃ Fin (m - 2) :=
      ⟨revIdx m, revIdx m, revIdx_involutive m, revIdx_involutive m⟩
    have hrev : ∀ u v : Fin (m - 2),
        ∑ x : Fin (m - 2),
          (Nat.choose (2 * u.1 + 2) (2 * x.1 + 2) : ℚ) *
            (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
            (Nat.choose (2 * v.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) =
        ∑ x : Fin (m - 2),
          (Nat.choose (2 * u.1 + 2) (2 * m - 4 - 2 * x.1) : ℚ) *
            (Nat.choose (2 * m - 2) (2 * x.1 + 2) : ℚ)⁻¹ *
            (Nat.choose (2 * v.1 + 2) (2 * x.1 + 2) : ℚ) := by
      intro u v
      refine Fintype.sum_equiv revEquiv _ _ fun x => ?_
      simp only [revEquiv, Equiv.coe_fn_mk]
      have h1 : 2 * (revIdx m x).1 + 2 = 2 * m - 4 - 2 * x.1 := by simp only [revIdx]; omega
      have h2 : 2 * m - 4 - 2 * (revIdx m x).1 = 2 * x.1 + 2 := by simp only [revIdx]; omega
      have hsymm : Nat.choose (2 * m - 2) (2 * m - 4 - 2 * x.1) = Nat.choose (2 * m - 2) (2 * x.1 + 2) := by
        rw [← Nat.choose_symm (show 2 * x.1 + 2 ≤ 2 * m - 2 by omega)]
        congr 1; omega
      rw [h1, h2, hsymm]
    rw [hrev i j]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hT3 :
      (Nat.choose (2 * m - 2) (2 * i.1 + 2) : ℚ)⁻¹ *
        (Nat.choose (2 * j.1 + 2) (2 * m - 4 - 2 * i.1) : ℚ) =
      (Nat.choose (2 * m - 2) (2 * j.1 + 2) : ℚ)⁻¹ *
        (Nat.choose (2 * i.1 + 2) (2 * m - 4 - 2 * j.1) : ℚ) := by
    rw [← div_eq_inv_mul, ← div_eq_inv_mul]
    exact choose_matD_matB_symm hm i j
  rw [hT1, hT2, hT3]

/-- Matrix transpose intertwinement:
`(matA m)ᵀ * (matD m * matB m) = (matB m)ᵀ * matD m * matA m`. -/
theorem matA_transpose_mul_matD_mul_matB_eq {m : ℕ} (hm : 3 ≤ m) :
    Matrix.transpose (matA m) * (matD m * matB m) =
      Matrix.transpose (matB m) * matD m * matA m := by
  have hsym := matA_transpose_mul_matD_mul_matB_symm hm
  calc
    Matrix.transpose (matA m) * (matD m * matB m)
      = (Matrix.transpose (matA m) * matD m) * matB m := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.transpose ((Matrix.transpose (matA m) * matD m) * matB m) := hsym.symm
    _ = Matrix.transpose (matB m) * (Matrix.transpose (matD m) * Matrix.transpose (Matrix.transpose (matA m))) := by
        simp only [Matrix.transpose_mul]
    _ = Matrix.transpose (matB m) * (matD m * matA m) := by
        rw [matD_transpose, Matrix.transpose_transpose]
    _ = Matrix.transpose (matB m) * matD m * matA m := (Matrix.mul_assoc _ _ _).symm

/-- The anti-unitriangular binomial matrix `matB m` induces an injective linear map on `Fin (m - 2) → ℚ`. -/
theorem matB_mulVec_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (matB m).mulVec := by
  change Function.Injective (matB m).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hstep : ∀ k : ℕ, (hk : k < m - 2) →
      ∀ j : Fin (m - 2), j.1 = m - 3 - k → c j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk j hj
      have hrow : ((matB m).mulVec c) ⟨k, hk⟩ = 0 := congrFun hc ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct] at hrow
      let j0 : Fin (m - 2) := ⟨m - 3 - k, by omega⟩
      rw [Finset.sum_eq_single j0] at hrow
      · rw [matB_anti_diag hm ⟨k, hk⟩, one_mul] at hrow
        have hj0 : j = j0 := Fin.ext hj
        rw [hj0]; exact hrow
      · intro b _ hb
        by_cases hlt : b.1 < m - 3 - k
        · rw [matB_eq_zero_of_lt ⟨k, hk⟩ b (show k + b.1 < m - 3 by omega), zero_mul]
        · have hne : b.1 ≠ m - 3 - k := fun h => hb (Fin.ext h)
          have hgt : m - 3 - k < b.1 := by omega
          have hbk : b.1 = m - 3 - (m - 3 - b.1) := by omega
          have hlim : m - 3 - b.1 < k := by omega
          rw [ih (m - 3 - b.1) hlim (by omega) b hbk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j0) h
  ext j
  have hjk : m - 3 - j.1 < m - 2 := by omega
  have hj_eq : j.1 = m - 3 - (m - 3 - j.1) := by omega
  exact hstep (m - 3 - j.1) hjk j hj_eq

/-- The product `matD m * matB m` maps `ker(matA m)` into `ker((matA m)ᵀ)`. -/
theorem kerMatADiagB_mem_ker_transpose {m : ℕ} (hm : 3 ≤ m)
    (c : LinearMap.ker (matA m).mulVecLin) :
    (matD m * matB m).mulVec c.1 ∈ LinearMap.ker (Matrix.transpose (matA m)).mulVecLin := by
  change (Matrix.transpose (matA m)).mulVec ((matD m * matB m).mulVec c.1) = 0
  rw [Matrix.mulVec_mulVec, matA_transpose_mul_matD_mul_matB_eq hm,
    ← Matrix.mulVec_mulVec]
  have hc : (matA m).mulVec c.1 = 0 := c.2
  rw [hc, Matrix.mulVec_zero]

/-- **Theorem 4.4(b) (Canonical Explicit Isomorphism `ker(A^{(m)}) ≃ ker((A^{(m)})ᵀ)`)**:
The Baumard–Schneps operator `c ↦ D^{(m)} B^{(m)} c` induces an explicit `ℚ`-linear
equivalence between the right kernel `ker(A^{(m)})` (even cuspidal period polynomials) and the
left kernel `ker((A^{(m)})ᵀ)` (motivic double zeta relations modulo `ζ^m(2m)`). -/
noncomputable def kerMatAEquivKerTranspose {m : ℕ} (hm : 3 ≤ m) :
    LinearMap.ker (matA m).mulVecLin ≃ₗ[ℚ]
      LinearMap.ker (Matrix.transpose (matA m)).mulVecLin := by
  let f : LinearMap.ker (matA m).mulVecLin →ₗ[ℚ]
      LinearMap.ker (Matrix.transpose (matA m)).mulVecLin :=
    { toFun := fun c => ⟨(matD m * matB m).mulVec c.1, kerMatADiagB_mem_ker_transpose hm c⟩
      map_add' := fun u v => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun r u => Subtype.ext (by simp [Matrix.mulVec_smul]) }
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hval : (matD m * matB m).mulVec u.1 = (matD m * matB m).mulVec v.1 :=
      congrArg Subtype.val huv
    have hsub : (matD m * matB m).mulVec (u.1 - v.1) = 0 := by
      rw [Matrix.mulVec_sub, hval, sub_self]
    have hB : (matB m).mulVec (u.1 - v.1) = 0 := by
      ext i
      have hi : ((matD m * matB m).mulVec (u.1 - v.1)) i = 0 := congrFun hsub i
      rw [← Matrix.mulVec_mulVec] at hi
      simp only [Matrix.mulVec, dotProduct, matD, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
      have hne : (Nat.choose (2 * m - 2) (2 * i.1 + 2) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (choose_two_mul_add_two_pos hm i))
      exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hne)
    have hzero : u.1 - v.1 = 0 := matB_mulVec_injective hm (by simpa using hB)
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hfin : Module.finrank ℚ (LinearMap.ker (matA m).mulVecLin) =
      Module.finrank ℚ (LinearMap.ker (Matrix.transpose (matA m)).mulVecLin) :=
    (finrank_ker_matA_transpose_eq m).symm
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hf_inj⟩
  exact LinearEquiv.ofBijective f hf_bij

/-! ### Full-Index Brown Coaction Matrix `M^{(m,all)}` on ALL Convergent Double Zeta Indices `a ∈ {1, 2, ..., 2m - 2}` -/

/-- Embedding of the `a = 1` convergent double zeta row `ζ^m(2m - 1, 1)` into `Fin (2 * m - 2)` (`k ↦ a = k + 1`). -/
def oneRowEmbed {m : ℕ} (hm : 2 ≤ m) : Fin (2 * m - 2) :=
  ⟨0, by omega⟩

/-- Embedding of indices `a ∈ {2, 3, ..., 2m - 2}` (`k : Fin (2 * m - 3)`) into `Fin (2 * m - 2)` (`k ↦ a = k + 1`). -/
def twoPlusEmbed {m : ℕ} (hm : 2 ≤ m) (k : Fin (2 * m - 3)) : Fin (2 * m - 2) :=
  ⟨k.1 + 1, by omega⟩

/-- Embedding of odd indices `a = 2i + 3 ∈ {3, 5, ..., 2m - 3}` into `Fin (2 * m - 2)` (`k ↦ a = k + 1`). -/
def oddRowEmbedAll {m : ℕ} (hm : 2 ≤ m) (i : Fin (m - 2)) : Fin (2 * m - 2) :=
  ⟨2 * i.1 + 2, by omega⟩

/-- Embedding of even indices `a = 2j + 2 ∈ {2, 4, ..., 2m - 2}` into `Fin (2 * m - 2)` (`k ↦ a = k + 1`). -/
def evenRowEmbedAll {m : ℕ} (hm : 2 ≤ m) (j : Fin (m - 1)) : Fin (2 * m - 2) :=
  ⟨2 * j.1 + 1, by omega⟩

/-- Embedding of odd indices `a = 2i + 3 ∈ {3, 5, ..., 2m - 3}` into `Fin (2 * m - 3)` (`k ↦ a = k + 2`). -/
def oddRowEmbed {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 2)) : Fin (2 * m - 3) :=
  ⟨2 * i.1 + 1, by omega⟩

/-- Embedding of even indices `a = 2j + 2 ∈ {2, 4, ..., 2m - 2}` into `Fin (2 * m - 3)` (`k ↦ a = k + 2`). -/
def evenRowEmbed {m : ℕ} (hm : 3 ≤ m) (j : Fin (m - 1)) : Fin (2 * m - 3) :=
  ⟨2 * j.1, by omega⟩

/-- The `(2m - 3) × (m - 2)` Brown odd-coaction submatrix `M^{(m)}` for `2 ≤ a ≤ 2m - 2`. -/
def matM (m : ℕ) : Matrix (Fin (2 * m - 3)) (Fin (m - 2)) ℚ :=
  fun k j =>
    let a := k.1 + 2
    let r := oddIdx m j
    if a % 2 = 1 then
      ((Nat.choose (r - 1) (2 * m - a - 1) : ℚ) - (Nat.choose (r - 1) (a - 1) : ℚ))
        + (if a = r then 1 else 0)
    else
      (Nat.choose (r - 1) (a - 1) : ℚ) - (Nat.choose (r - 1) (2 * m - a - 1) : ℚ)

/-- The full `(2m - 2) × (m - 2)` Brown odd-coaction matrix `M^{(m,all)}` covering **ALL** `2m - 2`
convergent double zeta values `Z_a = ζ^m(2m - a, a)` (`a = k + 1 ∈ {1, 2, ..., 2m - 2}`, including
the convergent `a = 1` generator `ζ^m(2m - 1, 1)` under the descending convention `r ≥ 2, s ≥ 1`):
- for `a = 1` (`k = 0`): `-1` (from the `p = 1` cut with `u = r - 1`);
- for odd `a ≥ 3`: `C(r - 1, 2m - a - 1) - C(r - 1, a - 1) + δ_{a, r} = A^{(m)}_{a, r}`;
- for even `a ≥ 2`: `C(r - 1, a - 1) - C(r - 1, 2m - a - 1)`. -/
def matMAll (m : ℕ) : Matrix (Fin (2 * m - 2)) (Fin (m - 2)) ℚ :=
  fun k j =>
    let a := k.1 + 1
    let r := oddIdx m j
    if a = 1 then -1
    else if a % 2 = 1 then
      ((Nat.choose (r - 1) (2 * m - a - 1) : ℚ) - (Nat.choose (r - 1) (a - 1) : ℚ))
        + (if a = r then 1 else 0)
    else
      (Nat.choose (r - 1) (a - 1) : ℚ) - (Nat.choose (r - 1) (2 * m - a - 1) : ℚ)

/-- The `a = 1` convergent row (`Z_1 = ζ^m(2m - 1, 1)`) of `M^{(m,all)}` is identically `-1`. -/
theorem matMAll_oneRow {m : ℕ} (hm : 2 ≤ m) (j : Fin (m - 2)) :
    matMAll m (oneRowEmbed hm) j = -1 := by
  simp [matMAll, oneRowEmbed]

/-- Rows `2 ≤ a ≤ 2m - 2` of `M^{(m,all)}` coincide identically with `M^{(m)}`. -/
theorem matMAll_twoPlus {m : ℕ} (_hm : 2 ≤ m) (k : Fin (2 * m - 3)) (j : Fin (m - 2)) :
    matMAll m (twoPlusEmbed _hm k) j = matM m k j := by
  simp only [matMAll, matM, twoPlusEmbed]
  have hmod : (k.1 + 1 + 1) % 2 = (k.1 + 2) % 2 := by omega
  simp only [hmod]
  split_ifs <;> simp_all

/-- Odd rows `a ∈ {3, 5, ..., 2m - 3}` of `M^{(m,all)}` coincide identically with `A^{(m)}`. -/
theorem matMAll_oddRow {m : ℕ} (_hm : 2 ≤ m) (i j : Fin (m - 2)) :
    matMAll m (oddRowEmbedAll _hm i) j = matA m i j := by
  simp only [matMAll, oddRowEmbedAll, matA, oddIdx]
  have hmod : (2 * i.1 + 2 + 1) % 2 = 1 := by omega
  simp [hmod]

/-- Even rows `a ∈ {2, 4, ..., 2m - 2}` of `M^{(m,all)}` have exact entries
`C(r - 1, 2j + 1) - C(r - 1, 2m - 2j - 3)`. -/
theorem matMAll_evenRow {m : ℕ} (_hm : 2 ≤ m) (j : Fin (m - 1)) (i : Fin (m - 2)) :
    matMAll m (evenRowEmbedAll _hm j) i =
      (Nat.choose (oddIdx m i - 1) (2 * j.1 + 1) : ℚ) -
        (Nat.choose (oddIdx m i - 1) (2 * m - (2 * j.1 + 2) - 1) : ℚ) := by
  simp only [matMAll, evenRowEmbedAll, oddIdx]
  have hmod : (2 * j.1 + 1 + 1) % 2 ≠ 1 := by omega
  simp [hmod]

/-- Odd rows of the `2 ≤ a ≤ 2m - 2` submatrix `M^{(m)}` coincide identically with `A^{(m)}`. -/
theorem matM_oddRow {m : ℕ} (hm : 3 ≤ m) (i j : Fin (m - 2)) :
    matM m (oddRowEmbed hm i) j = matA m i j := by
  simp only [matM, oddRowEmbed]
  have hmod : (2 * i.1 + 1 + 2) % 2 = 1 := by omega
  simp [hmod, matA, oddIdx]

/-- Even rows of `M^{(m)}` have exact entries `C(r - 1, 2j + 1) - C(r - 1, 2m - 2j - 3)`. -/
theorem matM_evenRow {m : ℕ} (hm : 3 ≤ m) (j : Fin (m - 1)) (i : Fin (m - 2)) :
    matM m (evenRowEmbed hm j) i =
      (Nat.choose (oddIdx m i - 1) (2 * j.1 + 1) : ℚ) -
        (Nat.choose (oddIdx m i - 1) (2 * m - (2 * j.1 + 2) - 1) : ℚ) := by
  simp [matM, evenRowEmbed, oddIdx]

/-- Every `c ∈ ker(A^{(m)})` has vanishing coordinate sum `∑ j, c j = 0` (by pairing `i` and `revIdx m i`). -/
theorem ker_matA_sum_eq_zero {m : ℕ} (hm : 3 ≤ m)
    (c : Fin (m - 2) → ℚ) (hc : (matA m).mulVec c = 0) :
    ∑ j : Fin (m - 2), c j = 0 := by
  have hanti := ker_matA_antisymm hm c hc
  have h2 : (2 : ℚ) * ∑ j : Fin (m - 2), c j = 0 := by
    have hsum : ∑ j : Fin (m - 2), (c j + c (revIdx m j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hanti j, add_neg_cancel]
    rw [Finset.sum_add_distrib] at hsum
    have hrev : ∑ j : Fin (m - 2), c (revIdx m j) = ∑ j : Fin (m - 2), c j := by
      let revEquiv : Fin (m - 2) ≃ Fin (m - 2) :=
        ⟨revIdx m, revIdx m, revIdx_involutive m, revIdx_involutive m⟩
      exact Fintype.sum_equiv revEquiv _ _ fun _ => rfl
    rw [hrev] at hsum
    linarith
  linarith

/-- Explicit row-sum identity for `A^{(m)}`: for every `m ≥ 3` and every column `j`,
the sum of ALL odd rows of `A^{(m)}` equals `1` (`∑_i A^{(m)}_{i, j} = 1`), showing directly
that the `a = 1` row `(-1, ..., -1)` of `M^{(m,all)}` equals `-∑_i (A^{(m)})ᵀ e_i`. -/
theorem sum_rows_matA_eq_one {m : ℕ} (hm : 3 ≤ m) (j : Fin (m - 2)) :
    ∑ i : Fin (m - 2), matA m i j = 1 := by
  have hsum_zero :
      ∑ i : Fin (m - 2),
        ((Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m i - 1) : ℚ) -
          (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℚ)) = 0 := by
    have hrev : ∑ i : Fin (m - 2), (Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m i - 1) : ℚ) =
        ∑ i : Fin (m - 2), (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℚ) := by
      let revEquiv : Fin (m - 2) ≃ Fin (m - 2) :=
        ⟨revIdx m, revIdx m, revIdx_involutive m, revIdx_involutive m⟩
      refine Fintype.sum_equiv revEquiv _ _ fun i => ?_
      simp only [revEquiv, Equiv.coe_fn_mk]
      have heq : 2 * m - oddIdx m i - 1 = oddIdx m (revIdx m i) - 1 := by
        simp only [oddIdx, revIdx]; omega
      rw [heq]
    calc
      ∑ i : Fin (m - 2),
          ((Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m i - 1) : ℚ) -
            (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℚ))
        = (∑ i : Fin (m - 2), (Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m i - 1) : ℚ)) -
          (∑ i : Fin (m - 2), (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℚ)) :=
            Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hrev, sub_self]
  have hA : ∑ i : Fin (m - 2), matA m i j =
      (∑ i : Fin (m - 2),
        ((Nat.choose (oddIdx m j - 1) (2 * m - oddIdx m i - 1) : ℚ) -
          (Nat.choose (oddIdx m j - 1) (oddIdx m i - 1) : ℚ))) +
      ∑ i : Fin (m - 2), (if oddIdx m i = oddIdx m j then (1 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => matA_apply m i j
  rw [hA, hsum_zero, zero_add, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have hne : oddIdx m i ≠ oddIdx m j := fun h => hi (oddIdx_injective m h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- For `m = 2`, `Fin (2 - 2) → ℚ` is zero-dimensional, so both `ker (matA 2)` and `range (matA 2)` have dimension `0`. -/
theorem finrank_ker_matA_two :
    Module.finrank ℚ (LinearMap.ker (matA 2).mulVecLin) = 0 := by
  have hsub : Subsingleton (LinearMap.ker (matA 2).mulVecLin) := by
    constructor; intro a b; ext i; exact Fin.elim0 i
  exact Module.finrank_zero_of_subsingleton

theorem finrank_range_matA_two :
    Module.finrank ℚ (LinearMap.range (matA 2).mulVecLin) = 0 := by
  have hbot : LinearMap.range (matA 2).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro y ⟨x, rfl⟩; ext i; exact Fin.elim0 i
  rw [hbot, finrank_bot]

end ZagierDZ
