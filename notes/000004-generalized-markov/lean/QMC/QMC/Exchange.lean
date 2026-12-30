module

public import QMC.Quadrature
public import QMC.Reversal

@[expose] public section

/-! Equality of actual worst-case errors under the signed coordinate exchange.
The weight must follow the coordinates for a general anisotropic space. -/

namespace QMC.Quadrature
open QMC.CF

variable {N : ℕ} {g t σ : ℤ} {W : Weight}

theorem worst_exchange (hn : 0 < N) (hσ : σ^2 = 1) (hgt : (N:ℤ) ∣ g*t-σ)
    (hw : ∀ h, 0 ≤ W h) (hs : Summable W) :
    worst N t (W ∘ (exchange σ hσ).symm) = worst N g W := by
  have ht : Summable (W ∘ (exchange σ hσ).symm) :=
    (exchange σ hσ).symm.summable_iff.mpr hs
  rw [worst_eq (W := W ∘ (exchange σ hσ).symm) hn t (fun h => hw _) ht, worst_eq hn g hw hs]
  congr 1
  unfold total
  rw [← (exchange σ hσ).tsum_eq]
  apply tsum_congr
  intro h
  unfold mass
  rw [if_congr (freq_exchange hσ hgt h) rfl rfl, Function.comp_apply,
    Equiv.symm_apply_apply]

theorem worst_exchange_abs (hn : 0 < N) (hσ : σ^2 = 1) (hgt : (N:ℤ) ∣ g*t-σ)
    (A : ℕ → ℕ → ℝ) (hw : ∀ m n, 0 ≤ A m n)
    (hs : Summable (fun h : Index => A h.1.natAbs h.2.natAbs)) :
    worst N t (fun h => A h.2.natAbs h.1.natAbs) =
      worst N g (fun h => A h.1.natAbs h.2.natAbs) := by
  have hσ' : σ.natAbs = 1 := by
    rcases sq_eq_one_iff.mp hσ with rfl|rfl <;> rfl
  have he : ((fun h : Index => A h.1.natAbs h.2.natAbs) ∘ (exchange σ hσ).symm) =
      (fun h : Index => A h.2.natAbs h.1.natAbs) := by
    ext h
    simp [exchange, Int.natAbs_mul, hσ']
  rw [← he]
  exact worst_exchange hn hσ hgt (fun _ => hw ..) hs

theorem worst_reverse (w : List ℤ) (hw : Good w)
    (hW : ∀ h, 0 ≤ W h) (hs : Summable W) :
    worst (q w.reverse).toNat (p w.reverse) (W ∘ (exchange (eps w) (eps_sq w)).symm)
      = worst (q w).toNat (p w) W := by
  rw [q_reverse]
  have hq := q_pos hw
  apply worst_exchange (by omega) (eps_sq w) _ hW hs
  rw [Int.toNat_of_nonneg hq.le]
  exact ⟨mat w 0 0, by rw [signed_inverse]; ring⟩

end QMC.Quadrature
