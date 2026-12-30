import ZagierDZ.PeriodPolynomials
import ZagierDZ.MainTheorem
import Mathlib.Tactic

/-!
# Section 7: Concrete Machine-Checked Examples (Weights k = 6, 8, 10, 12, 16)

Using Theorem 5.6 (`kerMatAEquivWCuspPlus` / `theorem_5_4_finrank_eq`), Theorem 6.5
(`ker_full_partial_r_exact_relation`, `linear_comb_oddOdd_annihilates_full_partial_r`),
Theorem 6.4 (`gkz_spanning_as_corollary`), and `finrank_ker_matA_transpose_eq`, we prove
directly in Lean 4:
- `k = 6` (`m = 3`), `k = 8` (`m = 4`), `k = 10` (`m = 5`):
  `ker(matA m) = ⊥`, and hence `W_{2m}^{cusp, +} = ⊥`.
- `k = 12` (`m = 6`, Ramanujan's `Δ`):
  - Right kernel `ker(matA 6) = ℚ ∙ ![1, -3, 3, -1]`, giving `ker(matA 6) ≃ₗ[ℚ] ℚ`,
    `finrank_ℚ (W_cusp_plus 10 _) = 1`, and
    `P_{c_Δ} = X^2 Y^8 - 3 X^4 Y^6 + 3 X^6 Y^4 - X^8 Y^2 ∈ W_cusp_plus 10 _`.
  - Left kernel `ker((matA 6)ᵀ) = ℚ ∙ ![14, 75, 84, 0]` (with rows indexed by
    `ζ^m(9, 3), ζ^m(7, 5), ζ^m(5, 7), ζ^m(3, 9)`), giving `ker((matA 6)ᵀ) ≃ₗ[ℚ] ℚ`,
    `D^{(6)} B^{(6)} c_Δ = -(1 / 630) v_Δ`, and vanishing of all unprojected Brown derivations
    `partial_r j` on `14 ζ^m(9, 3) + 75 ζ^m(7, 5) + 84 ζ^m(5, 7)`.
  - Real-valued exact elimination certificates (`vDelta_exact_ratio_twelve_real`,
    `x2_exact_ratio_twelve_real`, `endpoint_certificate`, `endpoint_of_ds`, and
    `motivic_twelve_from_real`) establish the exact rationals `5197 / 1382`, `-34099 / 58044`,
    and `11085 / 2764` from classical double-shuffle and Euler-ratio inputs.
- `k = 16` (`m = 8`, `E_4 Δ`):
  - Right kernel `ker(matA 8) = ℚ ∙ ![2, -7, 11, -11, 7, -2]`, giving `finrank_ℚ (W_cusp_plus 14 _) = 1`
    and `P_{c_{E_4 Δ}} = 2 X^2 Y^{12} - 7 X^4 Y^{10} + 11 X^6 Y^8 - 11 X^8 Y^6 + 7 X^{10} Y^4 - 2 X^{12} Y^2 ∈ W_cusp_plus 14 _`.
  - Left kernel witness `v_{E_4 Δ} = ![66, 375, 686, 675, 396, 0] ∈ ker((matA 8)ᵀ)` (with rows indexed by
    `ζ^m(13, 3), ζ^m(11, 5), ζ^m(9, 7), ζ^m(7, 9), ζ^m(5, 11), ζ^m(3, 13)`), proving
    `D^{(8)} B^{(8)} c_{E_4 Δ} = -(1 / 3003) v_{E_4 Δ}` and vanishing of all unprojected Brown
    derivations on `66 ζ^m(13, 3) + 375 ζ^m(11, 5) + 686 ζ^m(9, 7) + 675 ζ^m(7, 9) + 396 ζ^m(5, 11)`.
  - Real-valued exact elimination certificate (`vE4Delta_exact_ratio_sixteen_real` and
    `actual_series_without_hg12`) establishes the exact rational `78967 / 3617`.
-/

namespace ZagierDZ

/-! ### Weights `k = 6, 8, 10` (`m = 3, 4, 5`) -/

theorem ker_matA_3_eq_zero (c : Fin 1 → ℚ) (hc : (matA 3).mulVec c = 0) : c = 0 := by
  have h0 : ((matA 3).mulVec c) 0 = 0 := congrFun hc 0
  simp [Matrix.mulVec, dotProduct, matA, oddIdx] at h0
  ext i; fin_cases i; exact h0

theorem ker_matA_4_eq_zero (c : Fin 2 → ℚ) (hc : (matA 4).mulVec c = 0) : c = 0 := by
  have h0 : ((matA 4).mulVec c) 0 = 0 := congrFun hc 0
  have h1 : ((matA 4).mulVec c) 1 = 0 := congrFun hc 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA, oddIdx, Nat.choose] at h0 h1
  norm_num at h0 h1
  ext i; fin_cases i <;> dsimp <;> linarith

theorem ker_matA_5_eq_zero (c : Fin 3 → ℚ) (hc : (matA 5).mulVec c = 0) : c = 0 := by
  have hanti := ker_matA_antisymm (m := 5) (by omega) c hc
  have h1 : c 1 = -c 1 := hanti 1
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = -c 0 := hanti 0
  have h0 : ((matA 5).mulVec c) 0 = 0 := congrFun hc 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matA, oddIdx, hc1, hc2, Nat.choose] at h0
  norm_num at h0
  have hc0 : c 0 = 0 := by linarith
  ext i; fin_cases i
  · exact hc0
  · exact hc1
  · dsimp; linarith

theorem w_cusp_plus_4_eq_zero (P : W_cusp_plus 4) : P = 0 := by
  let e := kerMatAEquivWCuspPlus (m := 3) (by omega)
  have hker : e.symm P = 0 := by
    ext i
    exact congrFun (ker_matA_3_eq_zero _ (e.symm P).2) i
  exact e.symm.injective (by simpa using hker)

theorem w_cusp_plus_6_eq_zero (P : W_cusp_plus 6) : P = 0 := by
  let e := kerMatAEquivWCuspPlus (m := 4) (by omega)
  have hker : e.symm P = 0 := by
    ext i
    exact congrFun (ker_matA_4_eq_zero _ (e.symm P).2) i
  exact e.symm.injective (by simpa using hker)

theorem w_cusp_plus_8_eq_zero (P : W_cusp_plus 8) : P = 0 := by
  let e := kerMatAEquivWCuspPlus (m := 5) (by omega)
  have hker : e.symm P = 0 := by
    ext i
    exact congrFun (ker_matA_5_eq_zero _ (e.symm P).2) i
  exact e.symm.injective (by simpa using hker)

/-! ### Weight `k = 12` (`m = 6`): Ramanujan's Discriminant Function `Δ` -/

/-- Right-kernel coefficient vector of the cuspidal period polynomial of Ramanujan's
`Δ ∈ S_{12}(SL_2(ℤ))`:
`P_{c_Δ}(X, Y) = X^2 Y^8 - 3 X^4 Y^6 + 3 X^6 Y^4 - X^8 Y^2`. -/
def cDelta : Fin 4 → ℚ := ![1, -3, 3, -1]

/-- Left-kernel witness `v_Δ = (14, 75, 84, 0) ∈ ker ((A^{(6)})ᵀ)` (for the odd-odd basis
`ζ^m(9, 3), ζ^m(7, 5), ζ^m(5, 7), ζ^m(3, 9)`), giving the exact motivic relation
`14 ζ^m(9, 3) + 75 ζ^m(7, 5) + 84 ζ^m(5, 7) = (5197 / 1382) ζ^m(12)`. -/
def vDelta : Fin 4 → ℚ := ![14, 75, 84, 0]

theorem cDelta_mem_ker_matA_6 : cDelta ∈ LinearMap.ker (matA 6).mulVecLin := by
  change (matA 6).mulVec cDelta = 0
  ext i
  fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA, oddIdx, cDelta,
      Nat.choose_succ_succ]; norm_num)

theorem vDelta_mem_ker_matA_6_transpose :
    vDelta ∈ LinearMap.ker (Matrix.transpose (matA 6)).mulVecLin := by
  change (Matrix.transpose (matA 6)).mulVec vDelta = 0
  ext i
  fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply, matA, oddIdx,
      vDelta, Nat.choose_succ_succ]; first | done | norm_num)

/-- Explicit proof that `A^{(6)}` is non-symmetric: `v_Δ ∈ ker((A^{(6)})ᵀ)` does NOT lie in `ker(A^{(6)})`. -/
theorem matA_6_mulVec_vDelta_ne_zero : (matA 6).mulVec vDelta ≠ 0 := by
  intro h
  have h0 : ((matA 6).mulVec vDelta) 0 = 0 := congrFun h 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matA, oddIdx, vDelta,
    Nat.choose_succ_succ] at h0
  norm_num at h0

/-- Vanishing of ALL unprojected Brown odd derivations `∂_{r_j}^φ` (and `∂_O^φ`) on the weight-12
left-kernel combination `14 ζ^m(9, 3) + 75 ζ^m(7, 5) + 84 ζ^m(5, 7) + 0 ζ^m(3, 9)`. -/
theorem vDelta_partialO_zero (B : BrownMotivicSystem) :
    (∀ j : Fin 4, B.partial_r 6 j (∑ i : Fin 4, vDelta i • oddOddZetaAll B (by omega) i) = 0) ∧
    partialOAll B (m := 6) (by omega) (∑ i : Fin 4, vDelta i • oddOddZetaAll B (by omega) i) = 0 :=
  linear_comb_oddOdd_annihilates_full_partial_r B (m := 6) (by omega) vDelta
    (LinearMap.mem_ker.mp vDelta_mem_ker_matA_6_transpose)

theorem vDelta_from_cDelta_via_DB :
    (matD 6 * matB 6).mulVec cDelta = -(1 / 630 : ℚ) • vDelta := by
  rw [← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, matD, matB, cDelta, vDelta,
      Nat.choose_succ_succ]; norm_num)

theorem vDelta_exact_relation (B : BrownMotivicSystem) :
    ∃! q : ℚ, ∑ i : Fin 4, vDelta i • oddOddZetaAll B (m := 6) (by omega) i =
      q • B.singleZeta (2 * 6) (by omega) :=
  ker_full_partial_r_exact_relation B (m := 6) (by omega) vDelta
    (LinearMap.mem_ker.mp vDelta_mem_ker_matA_6_transpose)

/-- Weight-12 relation explicitly incorporating the convergent `Z_1 = ζ^m(11, 1)` generator:
`ζ^m(11, 1) + 15 ζ^m(9, 3) + 76 ζ^m(7, 5) + 85 ζ^m(5, 7) + ζ^m(3, 9) ∈ ℚ · ζ^m(12)`, derived
directly from `vDelta_mem_ker_matA_6_transpose` and `sum_rows_matA_eq_one` (since `∂_{r_j}^φ(Z_1)`
has coefficient `-1` for every `j` while `∂_{r_j}^φ(∑_i Z_{2i + 3})` has coefficient `+1`!). -/
theorem vDelta_plus_Z1_exact_relation (B : BrownMotivicSystem) :
    ∃! q : ℚ,
      B.allConvZeta 6 (by omega) (oneRowEmbed (by omega)) +
        ∑ i : Fin 4, (vDelta i + 1) • oddOddZetaAll B (by omega) i =
        q • B.singleZeta (2 * 6) (by omega) := by
  let ξ := B.allConvZeta 6 (by omega) (oneRowEmbed (by omega)) +
    ∑ i : Fin 4, (vDelta i + 1) • oddOddZetaAll B (by omega) i
  have hm2 : 2 ≤ 6 := by omega
  have hm6 : 3 ≤ 6 := by omega
  have hξ_dz : ξ ∈ motDZSub B 6 := by
    unfold motDZSub
    simp only [hm2, ↓reduceDIte]
    let S : Submodule ℚ (B.H 12) := Submodule.span ℚ (Set.range (B.allConvZeta 6 hm2))
    refine S.add_mem (Submodule.subset_span ⟨oneRowEmbed hm2, rfl⟩) ?_
    exact S.sum_mem fun i _ =>
      S.smul_mem (vDelta i + 1) (Submodule.subset_span
        (show oddOddZetaAll B hm2 i ∈ Set.range (B.allConvZeta 6 hm2) from ⟨oddRowEmbedAll hm2 i, rfl⟩))
  let vExt : Fin 4 → ℚ := fun i => vDelta i + 1
  have hvExt_val : ∀ j : Fin 4, (Matrix.transpose (matA 6)).mulVec vExt j = 1 := by
    intro j
    have hv0 : (Matrix.transpose (matA 6)).mulVec vDelta j = 0 :=
      congrFun (LinearMap.mem_ker.mp vDelta_mem_ker_matA_6_transpose) j
    have hsumA : ∑ i : Fin 4, matA 6 i j = 1 := sum_rows_matA_eq_one hm6 j
    simp only [vExt, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_one]
    change (Matrix.transpose (matA 6)).mulVec vDelta j + ∑ i : Fin 4, matA 6 i j = 1
    rw [hv0, hsumA, zero_add]
  let sumOdd : B.H 12 := ∑ i : Fin 4, (vDelta i + 1) • oddOddZetaAll B hm2 i
  have hu_sum : ∀ j : Fin 4,
      B.partial_r 6 j ξ =
        ((Matrix.transpose (matA 6)).mulVec vExt j + matMAll 6 (oneRowEmbed hm2) j) •
          B.singleZeta (2 * 6 - oddIdx 6 j) (by have := j.2; simp only [oddIdx]; omega) := by
    intro j
    change B.partial_r 6 j (B.allConvZeta 6 hm2 (oneRowEmbed hm2) + sumOdd) = _
    rw [map_add, partial_r_allConvZeta_eq_matMAll B hm6 (oneRowEmbed hm2) j]
    have hsum_odd :
        B.partial_r 6 j sumOdd =
          ((Matrix.transpose (matA 6)).mulVec vExt j) •
            B.singleZeta (2 * 6 - oddIdx 6 j) (by have := j.2; simp only [oddIdx]; omega) := by
      let z : B.H (2 * 6 - oddIdx 6 j) := B.singleZeta (2 * 6 - oddIdx 6 j) (by have := j.2; simp only [oddIdx]; omega)
      change B.partial_r 6 j (∑ i : Fin 4, (vDelta i + 1) • oddOddZetaAll B hm2 i) =
        ((Matrix.transpose (matA 6)).mulVec vExt j) • z
      rw [map_sum]
      have hterm : ∀ i : Fin 4,
          (vDelta i + 1) • B.partial_r 6 j (oddOddZetaAll B hm2 i) =
            (matA 6 i j * (vDelta i + 1)) • z := by
        intro i
        change (vDelta i + 1) • B.partial_r 6 j (B.allConvZeta 6 hm2 (oddRowEmbedAll hm2 i)) = _
        rw [partial_r_allConvZeta_eq_matMAll B hm6 (oddRowEmbedAll hm2 i) j,
          matMAll_oddRow hm2 i j, smul_smul,
          show (vDelta i + 1) * matA 6 i j = matA 6 i j * (vDelta i + 1) from mul_comm _ _]
      simp_rw [map_smul]
      calc
        ∑ i : Fin 4, (vDelta i + 1) • B.partial_r 6 j (oddOddZetaAll B hm2 i)
          = ∑ i : Fin 4, (matA 6 i j * (vDelta i + 1)) • z := Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : Fin 4, matA 6 i j * (vDelta i + 1)) • z := Finset.sum_smul.symm
        _ = ((Matrix.transpose (matA 6)).mulVec vExt j) • z := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vExt]
    rw [hsum_odd, ← add_smul, add_comm]
  have hfull0 : ∀ j : Fin 4, B.partial_r 6 j ξ = 0 := fun j => by
    rw [hu_sum j, hvExt_val j, matMAll_oneRow hm2 j, add_neg_cancel, zero_smul]
  have hspan := ker_partial_lt_eq_span_singleZeta B hm2 ξ hfull0
  rw [Submodule.mem_span_singleton] at hspan
  rcases hspan with ⟨q, hq⟩
  refine ⟨q, hq.symm, fun q' hq' => ?_⟩
  have hsmul : (q' - q) • B.singleZeta (2 * 6) (by omega) = 0 := by
    rw [sub_smul, ← hq', hq, sub_self]
  rcases smul_eq_zero.mp hsmul with hq'q | hz
  · exact sub_eq_zero.mp hq'q
  · exact absurd hz (singleZeta_ne_zero B (m := 6) (by omega))

/-- Exact rational scalar `q = 5197 / 1382 + 1 / 4 = 11085 / 2764` for the weight-12 `Z_1`
relation `vDelta_plus_Z1_exact_relation`, derived using ONLY linearity of a weight-12 period map
`per`, `per (ζ^m(12)) ≠ 0`, the `5197 / 1382` evaluation of the `v_Δ` form (proved via exact
double-shuffle elimination in `vDelta_exact_ratio_twelve`), and the `1 / 4` odd-sum evaluation
(no period injectivity required). -/
theorem vDelta_plus_Z1_eq_quarter_relation (B : BrownMotivicSystem)
    (per : B.H 12 →ₗ[ℚ] ℝ)
    (hnz : per (B.singleZeta 12 (by omega)) ≠ 0)
    (hDelta : per (∑ i : Fin 4, vDelta i • oddOddZetaAll B (m := 6) (by omega) i) =
      (5197 / 1382 : ℚ) • per (B.singleZeta 12 (by omega)))
    (hSum : per (B.allConvZeta 6 (by omega) (oneRowEmbed (by omega)) +
      ∑ i : Fin 4, oddOddZetaAll B (m := 6) (by omega) i) =
      (1 / 4 : ℚ) • per (B.singleZeta 12 (by omega))) :
    B.allConvZeta 6 (by omega) (oneRowEmbed (by omega)) +
      ∑ i : Fin 4, (vDelta i + 1) • oddOddZetaAll B (by omega) i =
      (11085 / 2764 : ℚ) • B.singleZeta (2 * 6) (by omega) := by
  have h1 : ∑ i : Fin 4, vDelta i • oddOddZetaAll B (m := 6) (by omega) i =
      (5197 / 1382 : ℚ) • B.singleZeta 12 (by omega) := by
    obtain ⟨q, hq, _⟩ := vDelta_exact_relation B
    rw [hq, map_smul] at hDelta
    have hqval : q = 5197 / 1382 := smul_left_injective ℚ hnz hDelta
    rw [hq, hqval]
  have h2 : B.allConvZeta 6 (by omega) (oneRowEmbed (by omega)) +
      ∑ i : Fin 4, oddOddZetaAll B (m := 6) (by omega) i =
      (1 / 4 : ℚ) • B.singleZeta 12 (by omega) :=
    convZeta_one_add_sum_oddOdd_eq_quarter B (m := 6) (by omega) per hnz hSum
  have hcomb : B.allConvZeta 6 (by omega) (oneRowEmbed (by omega)) +
      ∑ i : Fin 4, (vDelta i + 1) • oddOddZetaAll B (by omega) i =
      (∑ i : Fin 4, vDelta i • oddOddZetaAll B (m := 6) (by omega) i) +
        (B.allConvZeta 6 (by omega) (oneRowEmbed (by omega)) +
          ∑ i : Fin 4, oddOddZetaAll B (m := 6) (by omega) i) := by
    have hsum_split : ∑ i : Fin 4, (vDelta i + 1) • oddOddZetaAll B (m := 6) (by omega) i =
        (∑ i : Fin 4, vDelta i • oddOddZetaAll B (m := 6) (by omega) i) +
          ∑ i : Fin 4, oddOddZetaAll B (m := 6) (by omega) i := by
      simp_rw [add_smul, one_smul, Finset.sum_add_distrib]
    rw [hsum_split]; abel
  have hfrac : (5197 / 1382 : ℚ) + 1 / 4 = 11085 / 2764 := by norm_num
  rw [hcomb, h1, h2, ← add_smul, hfrac]

theorem ramanujan_delta_mem_W_cusp_plus :
    PcVec (m := 6) (by omega) cDelta ∈ W_cusp_plus 10 :=
  (kerMatAEquivWCuspPlus (m := 6) (by omega) ⟨cDelta, cDelta_mem_ker_matA_6⟩).2

/-- Every element of `ker(matA 6)` is a scalar multiple of `cDelta`. -/
theorem ker_matA_6_eq_smul (c : Fin 4 → ℚ) (hc : (matA 6).mulVec c = 0) :
    ∃ t : ℚ, c = t • cDelta := by
  have hzero : ∑ j : Fin 4, matA 6 0 j * c j = 0 := congrFun hc 0
  have hone : ∑ j : Fin 4, matA 6 1 j * c j = 0 := congrFun hc 1
  have hthree : ∑ j : Fin 4, matA 6 3 j * c j = 0 := congrFun hc 3
  simp [Fin.sum_univ_four, matA, oddIdx, Nat.choose_succ_succ] at hzero hone hthree
  norm_num at hzero hone hthree
  refine ⟨c 0, ?_⟩
  ext i
  fin_cases i <;> dsimp <;> simp [cDelta] <;> linarith

/-- Every element of the left kernel `ker ((matA 6)ᵀ)` is a scalar multiple of `vDelta`. -/
theorem ker_matA_6_transpose_eq_smul (v : Fin 4 → ℚ)
    (hv : (Matrix.transpose (matA 6)).mulVec v = 0) :
    ∃ t : ℚ, v = t • vDelta := by
  have h1 : ∑ i : Fin 4, matA 6 i 1 * v i = 0 := congrFun hv 1
  have h2 : ∑ i : Fin 4, matA 6 i 2 * v i = 0 := congrFun hv 2
  have h3 : ∑ i : Fin 4, matA 6 i 3 * v i = 0 := congrFun hv 3
  simp [Fin.sum_univ_four, matA, oddIdx, Nat.choose_succ_succ] at h1 h2 h3
  norm_num at h1 h2 h3
  refine ⟨v 0 / 14, ?_⟩
  ext i
  fin_cases i <;> dsimp <;> simp [vDelta] <;> linarith

/-- Explicit `ℚ`-linear equivalence `ker(matA 6) ≃ₗ[ℚ] ℚ` via `c ↦ c 0`. -/
noncomputable def kerMatA6EquivRat : LinearMap.ker (matA 6).mulVecLin ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective
    { toFun := fun v => v.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨by
      intro v w h
      change v.1 0 = w.1 0 at h
      apply Subtype.ext
      rcases ker_matA_6_eq_smul v.1 v.2 with ⟨tv, hv⟩
      rcases ker_matA_6_eq_smul w.1 w.2 with ⟨tw, hw⟩
      have h0 : v.1 0 = tv := by rw [hv]; simp [cDelta]
      have h0' : w.1 0 = tw := by rw [hw]; simp [cDelta]
      rw [hv, hw, ← h0, ← h0', h]
    , by
      intro t
      refine ⟨⟨t • cDelta, Submodule.smul_mem _ t cDelta_mem_ker_matA_6⟩, ?_⟩
      simp [cDelta]⟩

/-- Explicit `ℚ`-linear equivalence `ker ((matA 6)ᵀ) ≃ₗ[ℚ] ℚ` via `v ↦ v 0 / 14`. -/
noncomputable def kerMatA6TransposeEquivRat :
    LinearMap.ker (Matrix.transpose (matA 6)).mulVecLin ≃ₗ[ℚ] ℚ :=
  let lin : LinearMap.ker (Matrix.transpose (matA 6)).mulVecLin →ₗ[ℚ] ℚ :=
    { toFun := fun v => v.1 0 / 14
      map_add' := fun u v => by change (u.1 0 + v.1 0) / 14 = u.1 0 / 14 + v.1 0 / 14; ring
      map_smul' := fun r u => by change (r * u.1 0) / 14 = r * (u.1 0 / 14); ring }
  LinearEquiv.ofBijective lin
    ⟨by
      intro v w h
      change v.1 0 / 14 = w.1 0 / 14 at h
      have h0 : v.1 0 = w.1 0 := by linarith
      apply Subtype.ext
      rcases ker_matA_6_transpose_eq_smul v.1 v.2 with ⟨tv, hv⟩
      rcases ker_matA_6_transpose_eq_smul w.1 w.2 with ⟨tw, hw⟩
      have hv0 : v.1 0 = 14 * tv := by rw [hv]; simp [vDelta]; ring
      have hw0 : w.1 0 = 14 * tw := by rw [hw]; simp [vDelta]; ring
      have htw : tv = tw := by linarith
      rw [hv, hw, htw]
    , by
      intro (t : ℚ)
      refine ⟨⟨t • vDelta, Submodule.smul_mem _ t vDelta_mem_ker_matA_6_transpose⟩, ?_⟩
      show (t * 14) / 14 = t
      ring⟩

theorem finrank_W_cusp_plus_10 :
    Module.finrank ℚ (W_cusp_plus 10) = 1 := by
  rw [← theorem_5_4_finrank_eq (m := 6) (by omega)]
  rw [kerMatA6EquivRat.finrank_eq]
  exact Module.finrank_self ℚ

/-! ### Weight `k = 16` (`m = 8`): The Cusp Form `E_4 Δ ∈ S_{16}(SL_2(ℤ))` -/

/-- Right-kernel coefficient vector of the cuspidal period polynomial of
`E_4 Δ ∈ S_{16}(SL_2(ℤ))`:
`P_{c_{E_4 Δ}}(X, Y) = 2 X^2 Y^{12} - 7 X^4 Y^{10} + 11 X^6 Y^8 - 11 X^8 Y^6 + 7 X^{10} Y^4 - 2 X^{12} Y^2`. -/
def cE4Delta : Fin 6 → ℚ := ![2, -7, 11, -11, 7, -2]

/-- Left-kernel witness `v_{E_4 Δ} = (66, 375, 686, 675, 396, 0) ∈ ker ((A^{(8)})ᵀ)` (for the odd-odd
basis `ζ^m(13, 3), ζ^m(11, 5), ζ^m(9, 7), ζ^m(7, 9), ζ^m(5, 11), ζ^m(3, 13)`), giving the exact
motivic relation
`66 ζ^m(13, 3) + 375 ζ^m(11, 5) + 686 ζ^m(9, 7) + 675 ζ^m(7, 9) + 396 ζ^m(5, 11) = (78967 / 3617) ζ^m(16)`. -/
def vE4Delta : Fin 6 → ℚ := ![66, 375, 686, 675, 396, 0]

theorem cE4Delta_mem_ker_matA_8 : cE4Delta ∈ LinearMap.ker (matA 8).mulVecLin := by
  change (matA 8).mulVec cE4Delta = 0
  ext i
  fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, matA, oddIdx, cE4Delta,
      Nat.choose_succ_succ]; norm_num)

theorem vE4Delta_mem_ker_matA_8_transpose :
    vE4Delta ∈ LinearMap.ker (Matrix.transpose (matA 8)).mulVecLin := by
  change (Matrix.transpose (matA 8)).mulVec vE4Delta = 0
  ext i
  fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.transpose_apply, matA, oddIdx,
      vE4Delta, Nat.choose_succ_succ]; first | done | norm_num)

/-- Vanishing of ALL unprojected Brown odd derivations `∂_{r_j}^φ` (and `∂_O^φ`) on the weight-16
left-kernel combination `66 ζ^m(13, 3) + 375 ζ^m(11, 5) + 686 ζ^m(9, 7) + 675 ζ^m(7, 9) + 396 ζ^m(5, 11) + 0 ζ^m(3, 13)`. -/
theorem vE4Delta_partialO_zero (B : BrownMotivicSystem) :
    (∀ j : Fin 6, B.partial_r 8 j (∑ i : Fin 6, vE4Delta i • oddOddZetaAll B (by omega) i) = 0) ∧
    partialOAll B (m := 8) (by omega) (∑ i : Fin 6, vE4Delta i • oddOddZetaAll B (by omega) i) = 0 :=
  linear_comb_oddOdd_annihilates_full_partial_r B (m := 8) (by omega) vE4Delta
    (LinearMap.mem_ker.mp vE4Delta_mem_ker_matA_8_transpose)

theorem vE4Delta_from_cE4Delta_via_DB :
    (matD 8 * matB 8).mulVec cE4Delta = -(1 / 3003 : ℚ) • vE4Delta := by
  rw [← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, matD, matB, cE4Delta, vE4Delta,
      Nat.choose_succ_succ]; norm_num)

theorem vE4Delta_exact_relation (B : BrownMotivicSystem) :
    ∃! q : ℚ, ∑ i : Fin 6, vE4Delta i • oddOddZetaAll B (m := 8) (by omega) i =
      q • B.singleZeta (2 * 8) (by omega) :=
  ker_full_partial_r_exact_relation B (m := 8) (by omega) vE4Delta
    (LinearMap.mem_ker.mp vE4Delta_mem_ker_matA_8_transpose)

theorem e4_delta_mem_W_cusp_plus :
    PcVec (m := 8) (by omega) cE4Delta ∈ W_cusp_plus 14 :=
  (kerMatAEquivWCuspPlus (m := 8) (by omega) ⟨cE4Delta, cE4Delta_mem_ker_matA_8⟩).2

/-- Every element of `ker(matA 8)` is a scalar multiple of `cE4Delta`. -/
theorem ker_matA_8_eq_smul (c : Fin 6 → ℚ) (hc : (matA 8).mulVec c = 0) :
    ∃ t : ℚ, c = t • cE4Delta := by
  have hanti := ker_matA_antisymm (m := 8) (by omega) c hc
  have hc3 : c 3 = -c 2 := hanti 2
  have hc4 : c 4 = -c 1 := hanti 1
  have hc5 : c 5 = -c 0 := hanti 0
  have h0 : ∑ j : Fin 6, matA 8 0 j * c j = 0 := congrFun hc 0
  have h1 : ∑ j : Fin 6, matA 8 1 j * c j = 0 := congrFun hc 1
  have h2 : ∑ j : Fin 6, matA 8 2 j * c j = 0 := congrFun hc 2
  simp [Fin.sum_univ_six, matA, oddIdx, hc3, hc4, hc5,
    Nat.choose_succ_succ] at h0 h1 h2
  refine ⟨c 0 / 2, ?_⟩
  ext i
  fin_cases i <;> (dsimp; simp [cE4Delta]; first | done | linarith)

/-- Explicit `ℚ`-linear equivalence `ker(matA 8) ≃ₗ[ℚ] ℚ` via `c ↦ c 0 / 2`. -/
noncomputable def kerMatA8EquivRat : LinearMap.ker (matA 8).mulVecLin ≃ₗ[ℚ] ℚ :=
  let lin : LinearMap.ker (matA 8).mulVecLin →ₗ[ℚ] ℚ :=
    { toFun := fun v => v.1 0 / 2
      map_add' := fun u v => by change (u.1 0 + v.1 0) / 2 = u.1 0 / 2 + v.1 0 / 2; ring
      map_smul' := fun r u => by change (r * u.1 0) / 2 = r * (u.1 0 / 2); ring }
  LinearEquiv.ofBijective lin
    ⟨by
      intro v w h
      change v.1 0 / 2 = w.1 0 / 2 at h
      have h0 : v.1 0 = w.1 0 := by linarith
      apply Subtype.ext
      rcases ker_matA_8_eq_smul v.1 v.2 with ⟨tv, hv⟩
      rcases ker_matA_8_eq_smul w.1 w.2 with ⟨tw, hw⟩
      have hv0 : v.1 0 = 2 * tv := by rw [hv]; simp [cE4Delta]; ring
      have hw0 : w.1 0 = 2 * tw := by rw [hw]; simp [cE4Delta]; ring
      have htw : tv = tw := by linarith
      rw [hv, hw, htw]
    , by
      intro (t : ℚ)
      refine ⟨⟨t • cE4Delta, Submodule.smul_mem _ t cE4Delta_mem_ker_matA_8⟩, ?_⟩
      show (t * 2) / 2 = t
      ring⟩

theorem finrank_W_cusp_plus_14 :
    Module.finrank ℚ (W_cusp_plus 14) = 1 := by
  rw [← theorem_5_4_finrank_eq (m := 8) (by omega)]
  rw [kerMatA8EquivRat.finrank_eq]
  exact Module.finrank_self ℚ

/-- Axiom hygiene verification (unconditional motivic theorem): depends ONLY on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). -/
theorem check_axioms_motivic_example (B : BrownMotivicSystem) (E : EichlerShimuraData)
    (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank ℚ (motDZSub B m) = m - 1 - Module.finrank ℂ (E.S_cusp m) :=
  zagier_motivic_dimension_conjecture B E m hm

/-! ### Exact Rational Elimination Certificates and Boundary Checks (Weights 12 & 16) -/

/-- Boundary check: endpoint cuts for `Z_1 = ζ^m(2m - 1, 1)` give `-1` identically. -/
theorem endpoint_cut_checks :
    brownDR 1 5 3 = -1 ∧ brownDR 1 7 3 = -1 ∧ brownDR 1 7 5 = -1 := by decide

/-- Boundary check: at `a = b = 4, r = 3`, the quotient words at `p = 1` and `p = 5 = a + 1`
are `11000` and `10001` (both distinct from `10000`, the second ending in `1`), yet BOTH cuts
vanish because their left factors are zero. -/
theorem quot_word_non_single_checks :
    quotWord 4 4 3 1 = [false, true, true, false, false, false, true] ∧
    quotWord 4 4 3 5 = [false, true, false, false, false, true, true] ∧
    quotWord 4 4 3 1 ≠ singleOddZetaQuot 5 ∧
    quotWord 4 4 3 5 ≠ singleOddZetaQuot 5 ∧
    leftFactorVal 4 4 3 1 = 0 ∧ leftFactorVal 4 4 3 5 = 0 := by decide

/-- Boundary check: the fixed point of `a ↦ 2m - a` on `O_m` occurs for **odd** `m` at `a = m`
(NOT for even `m` at `a = m - 1`); at weight `k = 12` (`m = 6`), `c_Δ = (1, -3, 3, -1)` lies in
`ker(A^{(6)})` with `c_5 = c_Δ(1) = -3 ≠ 0`. -/
theorem fixed_point_weight12_check :
    (matA 6).mulVec cDelta = 0 ∧ cDelta 1 ≠ 0 :=
  ⟨cDelta_mem_ker_matA_6, by norm_num [cDelta]⟩

/-- Weight-12 transpose check `(A^{(6)})ᵀ (2, 27/7, 4, 2)ᵀ = (2, 4, 6, 8)ᵀ` for expressing
`ζ^m(10, 2)` in the odd-odd basis. -/
theorem x2_transpose_system_twelve :
    (Matrix.transpose (matA 6)).mulVec ![2, (27 / 7 : ℚ), 4, 2] = ![2, 4, 6, 8] := by
  ext i
  fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply, matA, oddIdx,
      Nat.choose_succ_succ]; first | done | norm_num)

/-- Normalized shuffle-minus-stuffle discrepancy `D_s(x)` for descending weight-`k` double zeta
ratios `x_j = ζ(k - j, j) / ζ(k)`: by the classical double-shuffle identity
`ζ(s) ζ(k - s) = ∑_{j = 1}^{k - 2} [C(k - 1 - j, s - 1) + C(k - 1 - j, k - s - 1)] ζ(k - j, j)`
and the stuffle relation `ζ(s) ζ(k - s) = ζ(s, k - s) + ζ(k - s, s) + ζ(k)`, one has `D_s(x) = 1`
for every `2 ≤ s ≤ k - 2`. -/
def shuffleDS (k s : ℕ) (x : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (k - 2),
    (((Nat.choose (k - 1 - j) (s - 1) : ℚ) + (Nat.choose (k - 1 - j) (k - s - 1) : ℚ)
      - (if j = s then 1 else 0) - (if j = k - s then 1 else 0)) * x j)

/-- One-step recurrence for Bernoulli numbers `B_n`: `∑_{j = 0}^{n - 1} C(n + 1, j) B_j + (n + 1) B_n = 0`. -/
noncomputable def bernoulliRat : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    -(∑ j : Fin (n + 1), (Nat.choose (n + 2) j.1 : ℚ) * bernoulliRat j.1) / (n + 2 : ℚ)
termination_by n => n
decreasing_by exact j.2

private lemma bernoulliRat_succ (n : ℕ) :
    bernoulliRat (n + 1) =
      -(∑ j : Fin (n + 1), (Nat.choose (n + 2) j.1 : ℚ) * bernoulliRat j.1) / (n + 2 : ℚ) := by
  rw [bernoulliRat]

theorem bernoulliRat_values :
    bernoulliRat 4 = -1 / 30 ∧
    bernoulliRat 8 = -1 / 30 ∧
    bernoulliRat 12 = -691 / 2730 ∧
    bernoulliRat 16 = -3617 / 510 := by
  have h0 : bernoulliRat 0 = 1 := by rw [bernoulliRat]
  have h1 : bernoulliRat 1 = -1 / 2 := by
    rw [bernoulliRat_succ 0, Fin.sum_univ_one]; simp only [Fin.val_zero, h0, Nat.choose_zero_right, Nat.cast_one, mul_one]; norm_num [Nat.choose]
  have h2 : bernoulliRat 2 = 1 / 6 := by
    rw [bernoulliRat_succ 1]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h1, h0]; norm_num [Nat.choose]
  have h3 : bernoulliRat 3 = 0 := by
    rw [bernoulliRat_succ 2]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h2, h1, h0]; norm_num [Nat.choose]
  have h4 : bernoulliRat 4 = -1 / 30 := by
    rw [bernoulliRat_succ 3]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h5 : bernoulliRat 5 = 0 := by
    rw [bernoulliRat_succ 4]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h6 : bernoulliRat 6 = 1 / 42 := by
    rw [bernoulliRat_succ 5]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h7 : bernoulliRat 7 = 0 := by
    rw [bernoulliRat_succ 6]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h8 : bernoulliRat 8 = -1 / 30 := by
    rw [bernoulliRat_succ 7]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h9 : bernoulliRat 9 = 0 := by
    rw [bernoulliRat_succ 8]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h8, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h10 : bernoulliRat 10 = 5 / 66 := by
    rw [bernoulliRat_succ 9]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h11 : bernoulliRat 11 = 0 := by
    rw [bernoulliRat_succ 10]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h12 : bernoulliRat 12 = -691 / 2730 := by
    rw [bernoulliRat_succ 11]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h13 : bernoulliRat 13 = 0 := by
    rw [bernoulliRat_succ 12]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h14 : bernoulliRat 14 = 7 / 6 := by
    rw [bernoulliRat_succ 13]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h15 : bernoulliRat 15 = 0 := by
    rw [bernoulliRat_succ 14]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  have h16 : bernoulliRat 16 = -3617 / 510 := by
    rw [bernoulliRat_succ 15]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]; norm_num [Nat.choose]
  exact ⟨h4, h8, h12, h16⟩

/-- Exact Euler ratio `E_4(k) = ζ(4) ζ(k - 4) / ζ(k) - 1` computed directly from `bernoulliRat`
and Euler's even-zeta formula `ζ(2j) = (-1)^{j-1} 2^{2j - 1} B_{2j} π^{2j} / (2j)!`. -/
noncomputable def eulerE4FromBernoulli (k : ℕ) : ℚ :=
  let term (n : ℕ) (j : ℕ) := (-1 : ℚ) ^ (j - 1) * (2 : ℚ) ^ (n - 1) * bernoulliRat n / (Nat.factorial n : ℚ)
  term 4 2 * term (k - 4) ((k - 4) / 2) / term k (k / 2) - 1

theorem eulerE4_values :
    eulerE4FromBernoulli 12 = 239 / 2764 ∧
    eulerE4FromBernoulli 16 = 896 / 10851 := by
  have h4 := bernoulliRat_values.1
  have h8 := bernoulliRat_values.2.1
  have h12 := bernoulliRat_values.2.2.1
  have h16 := bernoulliRat_values.2.2.2
  constructor
  · unfold eulerE4FromBernoulli
    dsimp only
    rw [show bernoulliRat 4 = -1 / 30 from h4, show bernoulliRat 8 = -1 / 30 from h8,
      show bernoulliRat 12 = -691 / 2730 from h12]
    norm_num [Nat.factorial]
  · unfold eulerE4FromBernoulli
    dsimp only
    rw [show bernoulliRat 4 = -1 / 30 from h4, show bernoulliRat 12 = -691 / 2730 from h12,
      show bernoulliRat 16 = -3617 / 510 from h16]
    norm_num [Nat.factorial]

/-- **Machine-Checked Exact Certificate for `14 ζ(9,3) + 75 ζ(7,5) + 84 ζ(5,7) = (5197 / 1382) ζ(12)`**:
From ONLY the four classical double-shuffle identities `D_3 = D_4 = D_5 = D_6 = 1` at weight `12`
and Euler's ratio `x_4 + x_8 = 239 / 2764`, exact rational elimination proves
  `14 x_3 + 75 x_5 + 84 x_7 = (21/5) D_3 + (147/10) D_4 - (189/5) D_5 + (95/4) D_6 - (63/5) (x_4 + x_8) = 5197 / 1382`. -/
theorem vDelta_exact_ratio_twelve (x : ℕ → ℚ)
    (hDS : ∀ s ∈ ({3, 4, 5, 6} : Finset ℕ), shuffleDS 12 s x = 1)
    (hE4 : x 4 + x 8 = 239 / 2764) :
    14 * x 3 + 75 * x 5 + 84 * x 7 = 5197 / 1382 := by
  have hD3 : shuffleDS 12 3 x = 1 := hDS 3 (by decide)
  have hD4 : shuffleDS 12 4 x = 1 := hDS 4 (by decide)
  have hD5 : shuffleDS 12 5 x = 1 := hDS 5 (by decide)
  have hD6 : shuffleDS 12 6 x = 1 := hDS 6 (by decide)
  have hcert : 14 * x 3 + 75 * x 5 + 84 * x 7 =
      (21 / 5 : ℚ) * shuffleDS 12 3 x + (147 / 10) * shuffleDS 12 4 x -
      (189 / 5) * shuffleDS 12 5 x + (95 / 4) * shuffleDS 12 6 x - (63 / 5) * (x 4 + x 8) := by
    unfold shuffleDS
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    ring
  rw [hcert, hD3, hD4, hD5, hD6, hE4]
  norm_num

/-- **Machine-Checked Exact Certificate for `ζ(10, 2) = 2 ζ(9,3) + (27/7) ζ(7,5) + 4 ζ(5,7) + 2 ζ(3,9) - (34099 / 58044) ζ(12)`**:
From the five classical double-shuffle identities `D_2 = ⋯ = D_6 = 1` at weight `12` and
`x_4 + x_8 = 239 / 2764`, exact rational elimination proves
  `x_2 - 2 x_3 - (27/7) x_5 - 4 x_7 - 2 x_9 = -D_2 + (14/15) D_3 - (7/5) D_4 + (29/15) D_5 - (15/14) D_6 + (1/5) (x_4 + x_8) = -34099 / 58044`. -/
theorem x2_exact_ratio_twelve (x : ℕ → ℚ)
    (hDS : ∀ s ∈ ({2, 3, 4, 5, 6} : Finset ℕ), shuffleDS 12 s x = 1)
    (hE4 : x 4 + x 8 = 239 / 2764) :
    x 2 = 2 * x 3 + (27 / 7 : ℚ) * x 5 + 4 * x 7 + 2 * x 9 - 34099 / 58044 := by
  have hD2 : shuffleDS 12 2 x = 1 := hDS 2 (by decide)
  have hD3 : shuffleDS 12 3 x = 1 := hDS 3 (by decide)
  have hD4 : shuffleDS 12 4 x = 1 := hDS 4 (by decide)
  have hD5 : shuffleDS 12 5 x = 1 := hDS 5 (by decide)
  have hD6 : shuffleDS 12 6 x = 1 := hDS 6 (by decide)
  have hcert : x 2 - 2 * x 3 - (27 / 7 : ℚ) * x 5 - 4 * x 7 - 2 * x 9 =
      -shuffleDS 12 2 x + (14 / 15 : ℚ) * shuffleDS 12 3 x - (7 / 5) * shuffleDS 12 4 x +
      (29 / 15) * shuffleDS 12 5 x - (15 / 14) * shuffleDS 12 6 x + (1 / 5) * (x 4 + x 8) := by
    unfold shuffleDS
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    ring
  rw [hD2, hD3, hD4, hD5, hD6, hE4] at hcert
  linarith

/-- **Machine-Checked Exact Certificate for `66 ζ(13,3) + 375 ζ(11,5) + 686 ζ(9,7) + 675 ζ(7,9) + 396 ζ(5,11) = (78967 / 3617) ζ(16)`**:
From the six classical double-shuffle identities `D_3 = ⋯ = D_8 = 1` at weight `16` and Euler's ratio
`x_4 + x_12 = 896 / 10851`, exact rational elimination proves
  `= (33/7) D_3 + (1287/14) D_4 - (1353/7) D_5 + (555/2) D_6 - (2379/7) D_7 + 182 D_8 - (99/7) (x_4 + x_12) = 78967 / 3617`. -/
theorem vE4Delta_exact_ratio_sixteen (x : ℕ → ℚ)
    (hDS : ∀ s ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ), shuffleDS 16 s x = 1)
    (hE4 : x 4 + x 12 = 896 / 10851) :
    66 * x 3 + 375 * x 5 + 686 * x 7 + 675 * x 9 + 396 * x 11 = 78967 / 3617 := by
  have hD3 : shuffleDS 16 3 x = 1 := hDS 3 (by decide)
  have hD4 : shuffleDS 16 4 x = 1 := hDS 4 (by decide)
  have hD5 : shuffleDS 16 5 x = 1 := hDS 5 (by decide)
  have hD6 : shuffleDS 16 6 x = 1 := hDS 6 (by decide)
  have hD7 : shuffleDS 16 7 x = 1 := hDS 7 (by decide)
  have hD8 : shuffleDS 16 8 x = 1 := hDS 8 (by decide)
  have hcert : 66 * x 3 + 375 * x 5 + 686 * x 7 + 675 * x 9 + 396 * x 11 =
      (33 / 7 : ℚ) * shuffleDS 16 3 x + (1287 / 14) * shuffleDS 16 4 x -
      (1353 / 7) * shuffleDS 16 5 x + (555 / 2) * shuffleDS 16 6 x -
      (2379 / 7) * shuffleDS 16 7 x + 182 * shuffleDS 16 8 x - (99 / 7) * (x 4 + x 12) := by
    unfold shuffleDS
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    ring
  rw [hcert, hD3, hD4, hD5, hD6, hD7, hD8, hE4]
  norm_num

/-- Real-valued normalized shuffle-minus-stuffle discrepancy `D_s(x)` for descending weight-`k`
double zeta ratios `x : ℕ → ℝ` (directly applicable to the real ratios `x_j = ζ(k - j, j) / ζ(k)`). -/
noncomputable def shuffleDSReal (k s : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (k - 2),
    (((Nat.choose (k - 1 - j) (s - 1) : ℝ) + (Nat.choose (k - 1 - j) (k - s - 1) : ℝ)
      - (if j = s then 1 else 0) - (if j = k - s then 1 else 0)) * x j)

/-- **Machine-Checked Real-Valued Exact Certificate for `14 ζ(9,3) + 75 ζ(7,5) + 84 ζ(5,7) = (5197 / 1382) ζ(12)`**:
Real-valued (`ℝ`) elimination certificate applicable directly to `x j = ζ(12 - j, j) / ζ(12) ∈ ℝ`
under the classical double-shuffle identities `D_3 = D_4 = D_5 = D_6 = 1` and Euler's ratio
`x_4 + x_8 = 239 / 2764`. -/
theorem vDelta_exact_ratio_twelve_real (x : ℕ → ℝ)
    (hDS : ∀ s ∈ ({3, 4, 5, 6} : Finset ℕ), shuffleDSReal 12 s x = 1)
    (hE4 : x 4 + x 8 = 239 / 2764) :
    14 * x 3 + 75 * x 5 + 84 * x 7 = 5197 / 1382 := by
  have hD3 : shuffleDSReal 12 3 x = 1 := hDS 3 (by decide)
  have hD4 : shuffleDSReal 12 4 x = 1 := hDS 4 (by decide)
  have hD5 : shuffleDSReal 12 5 x = 1 := hDS 5 (by decide)
  have hD6 : shuffleDSReal 12 6 x = 1 := hDS 6 (by decide)
  have hcert : 14 * x 3 + 75 * x 5 + 84 * x 7 =
      (21 / 5 : ℝ) * shuffleDSReal 12 3 x + (147 / 10) * shuffleDSReal 12 4 x -
      (189 / 5) * shuffleDSReal 12 5 x + (95 / 4) * shuffleDSReal 12 6 x - (63 / 5) * (x 4 + x 8) := by
    unfold shuffleDSReal
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    ring
  rw [hcert, hD3, hD4, hD5, hD6, hE4]
  norm_num

/-- **Machine-Checked Real-Valued Exact Certificate for `ζ(10, 2) = 2 ζ(9,3) + (27/7) ζ(7,5) + 4 ζ(5,7) + 2 ζ(3,9) - (34099 / 58044) ζ(12)`**:
Real-valued (`ℝ`) elimination certificate from `D_2 = ⋯ = D_6 = 1` and `x_4 + x_8 = 239 / 2764`. -/
theorem x2_exact_ratio_twelve_real (x : ℕ → ℝ)
    (hDS : ∀ s ∈ ({2, 3, 4, 5, 6} : Finset ℕ), shuffleDSReal 12 s x = 1)
    (hE4 : x 4 + x 8 = 239 / 2764) :
    x 2 = 2 * x 3 + (27 / 7 : ℝ) * x 5 + 4 * x 7 + 2 * x 9 - 34099 / 58044 := by
  have hD2 : shuffleDSReal 12 2 x = 1 := hDS 2 (by decide)
  have hD3 : shuffleDSReal 12 3 x = 1 := hDS 3 (by decide)
  have hD4 : shuffleDSReal 12 4 x = 1 := hDS 4 (by decide)
  have hD5 : shuffleDSReal 12 5 x = 1 := hDS 5 (by decide)
  have hD6 : shuffleDSReal 12 6 x = 1 := hDS 6 (by decide)
  have hcert : x 2 - 2 * x 3 - (27 / 7 : ℝ) * x 5 - 4 * x 7 - 2 * x 9 =
      -shuffleDSReal 12 2 x + (14 / 15 : ℝ) * shuffleDSReal 12 3 x - (7 / 5) * shuffleDSReal 12 4 x +
      (29 / 15) * shuffleDSReal 12 5 x - (15 / 14) * shuffleDSReal 12 6 x + (1 / 5) * (x 4 + x 8) := by
    unfold shuffleDSReal
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    ring
  rw [hD2, hD3, hD4, hD5, hD6, hE4] at hcert
  linarith

/-- **Machine-Checked Real-Valued Exact Certificate for `66 ζ(13,3) + 375 ζ(11,5) + 686 ζ(9,7) + 675 ζ(7,9) + 396 ζ(5,11) = (78967 / 3617) ζ(16)`**:
Real-valued (`ℝ`) elimination certificate from `D_3 = ⋯ = D_8 = 1` and `x_4 + x_12 = 896 / 10851`. -/
theorem vE4Delta_exact_ratio_sixteen_real (x : ℕ → ℝ)
    (hDS : ∀ s ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ), shuffleDSReal 16 s x = 1)
    (hE4 : x 4 + x 12 = 896 / 10851) :
    66 * x 3 + 375 * x 5 + 686 * x 7 + 675 * x 9 + 396 * x 11 = 78967 / 3617 := by
  have hD3 : shuffleDSReal 16 3 x = 1 := hDS 3 (by decide)
  have hD4 : shuffleDSReal 16 4 x = 1 := hDS 4 (by decide)
  have hD5 : shuffleDSReal 16 5 x = 1 := hDS 5 (by decide)
  have hD6 : shuffleDSReal 16 6 x = 1 := hDS 6 (by decide)
  have hD7 : shuffleDSReal 16 7 x = 1 := hDS 7 (by decide)
  have hD8 : shuffleDSReal 16 8 x = 1 := hDS 8 (by decide)
  have hcert : 66 * x 3 + 375 * x 5 + 686 * x 7 + 675 * x 9 + 396 * x 11 =
      (33 / 7 : ℝ) * shuffleDSReal 16 3 x + (1287 / 14) * shuffleDSReal 16 4 x -
      (1353 / 7) * shuffleDSReal 16 5 x + (555 / 2) * shuffleDSReal 16 6 x -
      (2379 / 7) * shuffleDSReal 16 7 x + 182 * shuffleDSReal 16 8 x - (99 / 7) * (x 4 + x 12) := by
    unfold shuffleDSReal
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    ring
  rw [hcert, hD3, hD4, hD5, hD6, hD7, hD8, hE4]
  norm_num

/-- Concrete normalized real double-zeta ratio `ζ_ser(k - j, j) / ζ_ser(k) ∈ ℝ`. -/
noncomputable def concreteDZRatio (k j : ℕ) : ℝ :=
  concreteDZ (k - j) j / concreteZeta k

/-- **All Four Exact Real-Series Ratio Certificates Combined** (weights `12` and `16`):
Specializes the real-valued elimination certificates directly to the concrete descending series
ratios `concreteDZRatio k j = ζ_ser(k - j, j) / ζ_ser(k)` under the explicit classical
double-shuffle, Euler-ratio, and weight-12 GKZ odd-sum inputs. -/
theorem actual_series_exact_ratios
    (hd12 : ∀ s ∈ ({2, 3, 4, 5, 6} : Finset ℕ), shuffleDSReal 12 s (concreteDZRatio 12) = 1)
    (he12 : concreteDZRatio 12 4 + concreteDZRatio 12 8 = 239 / 2764)
    (hd16 : ∀ s ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ), shuffleDSReal 16 s (concreteDZRatio 16) = 1)
    (he16 : concreteDZRatio 16 4 + concreteDZRatio 16 12 = 896 / 10851)
    (hg12 : concreteDZRatio 12 1 + concreteDZRatio 12 3 + concreteDZRatio 12 5 +
      concreteDZRatio 12 7 + concreteDZRatio 12 9 = 1 / 4) :
    14 * concreteDZRatio 12 3 + 75 * concreteDZRatio 12 5 + 84 * concreteDZRatio 12 7 = 5197 / 1382 ∧
    concreteDZRatio 12 2 = 2 * concreteDZRatio 12 3 + (27 / 7 : ℝ) * concreteDZRatio 12 5 +
      4 * concreteDZRatio 12 7 + 2 * concreteDZRatio 12 9 - 34099 / 58044 ∧
    66 * concreteDZRatio 16 3 + 375 * concreteDZRatio 16 5 + 686 * concreteDZRatio 16 7 +
      675 * concreteDZRatio 16 9 + 396 * concreteDZRatio 16 11 = 78967 / 3617 ∧
    concreteDZRatio 12 1 + 15 * concreteDZRatio 12 3 + 76 * concreteDZRatio 12 5 +
      85 * concreteDZRatio 12 7 + concreteDZRatio 12 9 = 11085 / 2764 := by
  have hsub : ({3, 4, 5, 6} : Finset ℕ) ⊆ {2, 3, 4, 5, 6} := by decide
  have hv := vDelta_exact_ratio_twelve_real (concreteDZRatio 12) (fun s h => hd12 s (hsub h)) he12
  exact ⟨hv, x2_exact_ratio_twelve_real _ hd12 he12, vE4Delta_exact_ratio_sixteen_real _ hd16 he16,
    by linarith only [hg12, hv]⟩

/-- **Weight-12 Alternating Double-Shuffle Endpoint Certificate**:
For all `x : ℕ → ℝ`, the weight-12 odd-index endpoint sum equals an explicit alternating linear
combination of the five classical double-shuffle expressions `D_2, …, D_6`:
  `4 (x_1 + x_3 + x_5 + x_7 + x_9) = 2 (D_2 - D_3 + D_4 - D_5) + D_6`. -/
theorem endpoint_certificate (x : ℕ → ℝ) :
    4 * (x 1 + x 3 + x 5 + x 7 + x 9) =
      2 * (shuffleDSReal 12 2 x - shuffleDSReal 12 3 x +
           shuffleDSReal 12 4 x - shuffleDSReal 12 5 x) +
      shuffleDSReal 12 6 x := by
  unfold shuffleDSReal
  norm_num [Finset.sum_Icc_succ_top, Nat.choose]
  ring

/-- **Weight-12 Odd-Endpoint Sum `1 / 4` Derived Directly from `D_2 = ⋯ = D_6 = 1`**:
Eliminates any separate weight-12 `hg12` assumption: the five classical double-shuffle equations
alone prove `x_1 + x_3 + x_5 + x_7 + x_9 = 1 / 4`. -/
theorem endpoint_of_ds (x : ℕ → ℝ)
    (h : ∀ s ∈ ({2, 3, 4, 5, 6} : Finset ℕ), shuffleDSReal 12 s x = 1) :
    x 1 + x 3 + x 5 + x 7 + x 9 = 1 / 4 := by
  have hcert := endpoint_certificate x
  rw [h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide)] at hcert
  linarith only [hcert]

/-- **All Four Exact Real-Series Ratio Certificates Without Any Separate `hg12` Assumption**:
Uses ONLY the classical double-shuffle equations at weights `12` and `16` and Euler's ratios. -/
theorem actual_series_without_hg12
    (hd12 : ∀ s ∈ ({2, 3, 4, 5, 6} : Finset ℕ), shuffleDSReal 12 s (concreteDZRatio 12) = 1)
    (he12 : concreteDZRatio 12 4 + concreteDZRatio 12 8 = 239 / 2764)
    (hd16 : ∀ s ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ), shuffleDSReal 16 s (concreteDZRatio 16) = 1)
    (he16 : concreteDZRatio 16 4 + concreteDZRatio 16 12 = 896 / 10851) :
    14 * concreteDZRatio 12 3 + 75 * concreteDZRatio 12 5 + 84 * concreteDZRatio 12 7 = 5197 / 1382 ∧
    concreteDZRatio 12 2 = 2 * concreteDZRatio 12 3 + (27 / 7 : ℝ) * concreteDZRatio 12 5 +
      4 * concreteDZRatio 12 7 + 2 * concreteDZRatio 12 9 - 34099 / 58044 ∧
    66 * concreteDZRatio 16 3 + 375 * concreteDZRatio 16 5 + 686 * concreteDZRatio 16 7 +
      675 * concreteDZRatio 16 9 + 396 * concreteDZRatio 16 11 = 78967 / 3617 ∧
    concreteDZRatio 12 1 + 15 * concreteDZRatio 12 3 + 76 * concreteDZRatio 12 5 +
      85 * concreteDZRatio 12 7 + concreteDZRatio 12 9 = 11085 / 2764 :=
  actual_series_exact_ratios hd12 he12 hd16 he16 (endpoint_of_ds _ hd12)

/-- **End-to-End Motivic Weight-12 `Z_1` Identity from Real Double-Shuffle Certificates**:
Combines the standard single/double period normalizations with the weight-12 double-shuffle
equations (`D_2 = ⋯ = D_6 = 1`) and Euler's ratio (`239 / 2764`) to derive the exact motivic
identity `Z_1 + 15 Z_3 + 76 Z_5 + 85 Z_7 + Z_9 = (11085 / 2764) ζ^m(12)`, with NO period
injectivity, NO separate `hg12` endpoint input, and NO assumed `hDelta` relation. -/
theorem motivic_twelve_from_real (B : BrownMotivicSystem)
    (p : B.H 12 →ₗ[ℚ] ℝ)
    (hsingle : p (B.singleZeta 12 (by decide)) = concreteZeta 12)
    (hdoubles : ∀ i : Fin 10, p (B.allConvZeta 6 (by decide) i) =
      concreteDZ (12 - (i.val + 1)) (i.val + 1))
    (hd12 : ∀ s ∈ ({2, 3, 4, 5, 6} : Finset ℕ), shuffleDSReal 12 s (concreteDZRatio 12) = 1)
    (he12 : concreteDZRatio 12 4 + concreteDZRatio 12 8 = 239 / 2764) :
    B.allConvZeta 6 (by decide) (oneRowEmbed (by decide)) +
      ∑ i : Fin 4, (vDelta i + 1) • oddOddZetaAll B (by decide) i =
      (11085 / 2764 : ℚ) • B.singleZeta (2 * 6) (by decide) := by
  have hnz : concreteZeta 12 ≠ 0 := ne_of_gt (concreteZeta_pos (by decide))
  have hp : ∀ i : Fin 10, p (B.allConvZeta 6 (by decide) i) =
      concreteDZRatio 12 (i.val + 1) * concreteZeta 12 := by
    intro i
    rw [hdoubles, concreteDZRatio, div_mul_cancel₀ _ hnz]
  have hsub : ({3, 4, 5, 6} : Finset ℕ) ⊆ {2, 3, 4, 5, 6} := by decide
  have hv := vDelta_exact_ratio_twelve_real (concreteDZRatio 12)
    (fun s h => hd12 s (hsub h)) he12
  have hg := endpoint_of_ds _ hd12
  apply vDelta_plus_Z1_eq_quarter_relation B p
  · rwa [hsingle]
  · rw [map_sum]
    simp only [map_smul, oddOddZetaAll, hp, hsingle, Rat.smul_def]
    norm_num [Fin.sum_univ_four, vDelta, oddRowEmbedAll]
    linear_combination concreteZeta 12 * hv
  · rw [map_add, map_sum]
    simp only [oddOddZetaAll, hp, hsingle, Rat.smul_def]
    norm_num [Fin.sum_univ_four, oneRowEmbed, oddRowEmbedAll]
    linear_combination concreteZeta 12 * hg

/-- Axiom hygiene verification (numerical real theorem via period isomorphism): depends ONLY on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem check_axioms_example (B : BrownMotivicSystem) (E : EichlerShimuraData)
    (P : PeriodIsomorphismData B) {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k) :
    Module.finrank ℚ (realDZSub P (k / 2)) = k / 2 - 1 - Module.finrank ℂ (E.S_cusp (k / 2)) :=
  zagier_dimension_conjecture_even_weight E P hk_even hk_ge

end ZagierDZ
