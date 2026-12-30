module

public import QMC.PeriodicOrder

@[expose] public section

/-! A multiplicative separation condition controls every digit. -/

namespace QMC.Periodic

variable {N g k u v a b : ℕ}

theorem Frame.modular (f : Frame N g u v a b) :
    N ∣ g*b+v ∨ g*b ≡ v [MOD N] := by
  obtain ⟨e, he, _, hz⟩ := f.orient
  change (N:ℤ) ∣ -e * v + g*b at hz
  rcases (show e = 1 ∨ e = -1 by omega) with h | h
  · right
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd, Nat.cast_mul, sub_eq_neg_add]
    simpa [h] using hz
  · left
    have h' : (N:ℤ) ∣ (g:ℤ)*b + v := by simpa [h,add_comm] using hz
    exact_mod_cast h'

private theorem digit_cap (hk : 2 ≤ k)
    (h : ∀ {x y : ℕ}, 0 < x → 0 < y → 2*x ≤ N → 2*y ≤ N →
      (N ∣ g*x+y ∨ g*x ≡ y [MOD N]) → N ≤ k*x*y)
    (f : Frame N g u v a b) (hv : 0 < v) :
    u/v ≤ k := by
  by_contra! hc
  have hb := f.pos
  have hu := (f.limits hv).1
  have h2 := (Nat.mul_le_mul_left (v*b) (hk.trans hc.le)).trans hu
  have h3 : 2*b ≤ N := by
    have hb' := Nat.le_mul_of_pos_left b hv
    omega
  have h4 : 2*v ≤ N := by
    have hv' := Nat.le_mul_of_pos_right v hb
    omega
  have hm : v*b * (u/v) ≤ v*b * k := by
    apply hu.trans
    rw [show v*b*k = k*b*v by ring]
    exact h hb hv h3 h4 f.modular
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left hm (Nat.mul_pos hv hb))) hc

theorem digits_of_separation (hk : 2 ≤ k) (hgN : g ≤ N)
    (h : ∀ {x y : ℕ}, 0 < x → 0 < y → 2*x ≤ N → 2*y ≤ N →
      (N ∣ g*x+y ∨ g*x ≡ y [MOD N]) → N ≤ k*x*y) :
    ∀ c ∈ digits N g, c ≤ k := by
  suffices ∀ u v a b, Frame N g u v a b → ∀ c ∈ digits u v, c ≤ k from
    this _ _ _ _ (init hgN)
  intro u v
  induction v using Nat.strong_induction_on generalizing u with
  | ind v ih =>
    intro a b f c hc
    by_cases hv : v = 0
    · rw [digits, dite_eq_left hv] at hc
      simp at hc
    have hp := Nat.pos_of_ne_zero hv
    rw [digits, dite_eq_right hv, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact digit_cap hk h f hp
    · exact ih _ (Nat.mod_lt u hp) _ _ _ (f.step hp) c hc

theorem digits_bound (hk : 3 ≤ k) (hgN : g < N)
    (h : ∀ {x y : ℕ}, 0 < x → 0 < y → 2*x ≤ N → 2*y ≤ N →
      (N ∣ g*x+y ∨ g*x ≡ y [MOD N]) → N ≤ 100*k*x*y) :
    ∀ c ∈ digits N g, c ≤ 100*k := by
  exact digits_of_separation (by omega) hgN.le h

end QMC.Periodic
