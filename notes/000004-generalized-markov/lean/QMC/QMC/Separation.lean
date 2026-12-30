module

public import QMC.Markov
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
# Uniform multiplicative separation on the generalized Markov tree

The inductive inequality keeps a quadratic reserve. Its loss at a Vieta
change pays for the difference between the products before and after the
change. The proof only uses arithmetic of natural numbers.
-/
namespace QMC.Markov

/-- Both relative signs are allowed. The u²+v² term is needed by descent. -/
def Good (k N a b : ℕ) : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v → 2*u ≤ N → 2*v ≤ N →
    (N ∣ a*u+b*v ∨ a*u ≡ b*v [MOD N]) →
    N*N + 75*k*(u*u+v*v) ≤ 100*k*u*v*N

variable {k t x y z w u v q a b : ℕ} {A B C : ℤ}

theorem Good.swap (h : Good k z x y) : Good k z y x := by
  intro u v hu hv hu' hv' he
  have hp : z ∣ x*v+y*u ∨ x*v ≡ y*u [MOD z] := by
    rcases he with he | he
    · left; rwa [add_comm]
    · exact Or.inr he.symm
  have hh := h v u hv hu hv' hu' hp
  rw [add_comm (v*v), mul_assoc (100*k), mul_comm v u, ← mul_assoc (100*k)] at hh
  exact hh

/-- Replacing one coefficient by its negative mod z preserves Good. -/
theorem Good.flip (h : Good k z x y) (hm : z ∣ y+w) : Good k z x w := by
  intro u v hu hv hu' hv' he
  apply h u v hu hv hu' hv'
  have h0 : y*v+w*v ≡ 0 [MOD z] := by
    rw [← add_mul]; exact (dvd_mul_of_dvd_left hm v).modEq_zero_nat
  rcases he with h1 | h1
  · right
    exact Nat.ModEq.add_right_cancel' _ (h1.modEq_zero_nat.trans h0.symm)
  · left
    rw [← Nat.modEq_zero_iff_dvd]
    exact (h1.add_right _).trans (by rw [add_comm]; exact h0)

private theorem coarse (hu : 0 < u) (hv : 0 < v) (hu' : 2*u ≤ z) (hv' : 2*v ≤ z)
    (hbad : ¬ z*z + 75*k*(u*u+v*v) ≤ 100*k*u*v*z) : 25*k*u*v < z := by
  have h₁ : 2*(u*u) ≤ z*u*v := by
    linarith only [Nat.mul_le_mul_right u hu', Nat.le_mul_of_pos_right (z*u) hv]
  have h₂ : 2*(v*v) ≤ z*v*u := by
    linarith only [Nat.mul_le_mul_right v hv', Nat.le_mul_of_pos_right (z*v) hu]
  have h₃ : u*u+v*v ≤ z*u*v := by linarith only [h₁,h₂]
  apply Nat.lt_of_mul_lt_mul_right (a := z)
  linarith only [Nat.mul_le_mul_left (75*k) h₃, hbad]

private theorem short (hk : 3 ≤ k) (hu : 0 < u) (hv : 0 < v) (hz : 0 < z)
    (hbad : 25*k*u*v < z) (hq : 0 < q) (hq' : z*q ≤ 2*(y*v)) :
    2*u ≤ y ∧ 2*q ≤ y := by
  have hlow := Nat.le_mul_of_pos_right z hq
  have hu' := Nat.mul_le_mul_right (u*v) hk
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hv
    linarith only [hbad,hq',hlow,hu',Nat.zero_le (u*v)]
  · have hv' : 4*v ≤ z := by
      linarith only [hbad,hu',Nat.le_mul_of_pos_left v hu,Nat.zero_le v]
    apply Nat.le_of_mul_le_mul_right _ hz
    linarith only [Nat.mul_le_mul_left y hv', hq']

/-- The congruence with opposite signs and equal integer products is harmless. -/
private theorem no_equal (hu : 0 < u) (hv : 0 < v) (hxy : Nat.Coprime x y)
    (hz : z ≤ k*x*y) (hbad : 25*k*u*v < z) : x*u ≠ y*v := by
  intro he
  have hyu : y ∣ u := hxy.symm.dvd_mul_left.mp (by rw [he]; exact dvd_mul_right _ _)
  have hxv : x ∣ v := hxy.dvd_mul_left.mp (by rw [← he]; exact dvd_mul_right _ _)
  have h := Nat.mul_le_mul (Nat.le_of_dvd hv hxv) (Nat.le_of_dvd hu hyu)
  linarith only [Nat.mul_le_mul_left k h, hz, hbad, Nat.zero_le (k*u*v)]

/-- Comparison when x*u+y*v=z*q. -/
private theorem transfer_plus (hy : 0 < y) (hxy : 2*x*y ≤ z) (hyz : 2*y ≤ z)
    (he : x*u+y*v=z*q)
    (h : y*y + 75*k*(u*u+q*q) ≤ 100*k*u*q*y) :
    z*z + 75*k*(u*u+v*v) ≤ 100*k*u*v*z := by
  have hpay : 100*x*y*z + 75*y*y ≤ 75*z*z := by
    linarith only [Nat.mul_le_mul_right z hxy, Nat.mul_le_mul hyz hyz, Nat.zero_le (z*z)]
  have hcomp : y*v ≤ z*q := by omega
  have hc := Nat.mul_le_mul hcomp hcomp
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hy)
  linarith only [Nat.mul_le_mul_right (z*z) h, Nat.mul_le_mul_left (75*k) hc,
    Nat.mul_le_mul_left (k*u*u) hpay, congrArg (· * (100*k*u*y*z)) he]

/-- Comparison when x*u+z*q=y*v. -/
private theorem transfer_minus (hy : 0 < y) (hu : 0 < u) (hyz : 2*y ≤ z)
    (hv' : 2*v ≤ z) (hq' : 2*q ≤ y)
    (he : x*u+z*q=y*v)
    (h : y*y + 75*k*(u*u+q*q) ≤ 100*k*u*q*y) :
    z*z + 75*k*(u*u+v*v) ≤ 100*k*u*v*z := by
  have hpay : 75*(y*v+z*q) ≤ 100*y*z*u := by
    linarith only [Nat.mul_le_mul_left y hv', Nat.mul_le_mul_left z hq',
      Nat.le_mul_of_pos_right (y*z) hu, Nat.zero_le (y*z)]
  have hc : y*y ≤ z*z := Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hy)
  linarith only [Nat.mul_le_mul_right (z*z) h, Nat.mul_le_mul_left (75*k*u*u) hc,
    Nat.mul_le_mul_left (k*x*u) hpay, congrArg (· * (100*k*u*y*z)) he,
    congrArg (· * (75*k*(y*v+z*q))) he]


private theorem transfer (hk : 3 ≤ k) (hy : 0 < y) (hz : 0 < z)
    (hxy : Nat.Coprime x y) (hlo : 2*x*y ≤ z) (hyz : 2*y ≤ z) (hhi : z ≤ k*x*y)
    (hold : Good k y x z) (hu : 0 < u) (hv : 0 < v) (hu' : 2*u ≤ z) (hv' : 2*v ≤ z)
    (he : z ∣ x*u+y*v ∨ x*u ≡ y*v [MOD z]) (hcomp : x*u ≤ y*v) :
    z*z + 75*k*(u*u+v*v) ≤ 100*k*u*v*z := by
  by_contra! hbad
  have hb := coarse hu hv hu' hv' (not_le.mpr hbad)
  apply not_le.mpr hbad
  rcases he with h | h
  · obtain ⟨q,hq⟩ := h
    have hq₀ : 0 < q := by
      by_contra! hn
      rw [show q=0 by omega, mul_zero] at hq
      have hpos := Nat.mul_pos hy hv
      omega
    obtain ⟨hu'',hq'⟩ := short (y := y) hk hu hv hz hb hq₀ (by omega)
    have hmod : x*u ≡ z*q [MOD y] := by
      rw [← hq]; exact Nat.left_modEq_add_iff.mpr (dvd_mul_right _ _)
    exact transfer_plus hy hlo hyz hq (hold u q hu hq₀ hu'' hq' (Or.inr hmod))
  · obtain ⟨q,hq⟩ := (Nat.modEq_iff_exists_eq_add hcomp).mp h
    have hn := no_equal hu hv hxy hhi hb
    have hq₀ : 0 < q := by
      by_contra! he
      rw [show q=0 by omega, mul_zero] at hq
      omega
    obtain ⟨hu'',hq'⟩ := short (y := y) hk hu hv hz hb hq₀ (by omega)
    have hmod : y ∣ x*u+z*q := by rw [← hq]; exact dvd_mul_right _ _
    exact transfer_minus hy hu hyz hv' hq' hq.symm (hold u q hu hq₀ hu'' hq' (Or.inl hmod))

private theorem mutate (hk : 3 ≤ k) (hx : 0 < x) (hy : 0 < y) (hw : w ≤ y)
    (hxy : Nat.Coprime x y) (he : w+z=k*x*y)
    (hold₁ : Good k x y w) (hold₂ : Good k y x w) :
    Good k z x y := by
  have hlo : 2*x*y ≤ z := by
    linarith only [Nat.mul_le_mul_right (x*y) hk, hw, Nat.le_mul_of_pos_left y hx, he]
  have hxz : 2*x ≤ z := by
    linarith only [Nat.le_mul_of_pos_right x hy, hlo]
  have hyz : 2*y ≤ z := by
    linarith only [Nat.le_mul_of_pos_left y hx, hlo]
  have hx' : x ∣ w+z := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hy' : y ∣ w+z := by rw [he]; exact dvd_mul_left _ _
  have hz : 0 < z := by omega
  have hhi : z ≤ k*x*y := by omega
  intro u v hu hv hu' hv' h
  rcases le_total (x*u) (y*v) with hcomp | hcomp
  · exact transfer hk hy hz hxy hlo hyz hhi (hold₂.flip hy') hu hv hu' hv' h hcomp
  · have h' : z ∣ y*v+x*u ∨ y*v ≡ x*u [MOD z] := by
      rcases h with h | h
      · left; rwa [add_comm]
      · exact .inr h.symm
    have ht := transfer hk hx hz hxy.symm (by linarith only [hlo]) hxz
      (by linarith only [hhi]) (hold₁.flip hx') hv hu hv' hu' h' hcomp
    linarith only [ht]

/-- All three coordinates satisfy the strengthened separation estimate. -/
theorem Path.all_good (p : Path k t x y z A B C) (hk : 3 ≤ k) :
    Good k x y z ∧ Good k y z x ∧ Good k z x y := by
  induction p with
  | root =>
    have h : Good k 1 1 1 := by
      intro u v hu hv hu' hv' _
      omega
    exact ⟨h,h,h⟩
  | left p he ih =>
    obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
    have hy := hx.trans_le hxy
    have hz := hy.trans_le hyz
    exact ⟨ih.2.1.flip (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
      (ih.2.2.swap.flip (by rw [he]; exact dvd_mul_left _ _)).swap,
      mutate hk hy hz (hxy.trans hyz) p.coprime.2.2 he ih.2.1 ih.2.2.swap⟩
  | right p he ih =>
    obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
    have hz := (hx.trans_le hxy).trans_le hyz
    exact ⟨ih.1.swap.flip (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
      (ih.2.2.flip (by rw [he]; exact dvd_mul_left _ _)).swap,
      mutate hk hx hz hyz p.coprime.2.1 he ih.1.swap ih.2.2⟩

theorem Path.good (p : Path k t x y z A B C) (hk : 3 ≤ k) : Good k z x y :=
  (p.all_good hk).2.2

/-- Lattice product separation in both sign conventions for a fixed generator. -/
theorem Path.separation (p : Path k t x y z A B C) (hk : 3 ≤ k)
    {g : ℕ} (hg : y*g ≡ x [MOD z]) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hu' : 2*u ≤ z) (hv' : 2*v ≤ z)
    (h : z ∣ g*u+v ∨ g*u ≡ v [MOD z]) : z ≤ 100*k*u*v := by
  have he : z ∣ x*u+y*v ∨ x*u ≡ y*v [MOD z] := by
    have h' := hg.symm.mul_right u
    rw [mul_assoc] at h'
    rcases h with h | h
    · left
      rw [← Nat.modEq_zero_iff_dvd]
      exact (h'.add_right _).trans (by rw [← mul_add]; exact (dvd_mul_of_dvd_right h y).modEq_zero_nat)
    · exact Or.inr (h'.trans (h.mul_left _))
  have hb := p.good hk u v hu hv hu' hv' he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < z by omega)
  exact (Nat.le_add_right _ _).trans hb

theorem Equation.separation (he : Equation k x y z) (hk : 3 ≤ k) (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y ≤ z) {g : ℕ} (hg : y*g ≡ x [MOD z]) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hu' : 2*u ≤ z) (hv' : 2*v ≤ z)
    (h : z ∣ g*u+v ∨ g*u ≡ v [MOD z]) : z ≤ 100*k*u*v := by
  obtain ⟨_,_,_,_,p⟩ := reachable hk hx hxy hyz he
  exact p.separation hk hg hu hv hu' hv' h



/-- Any congruence generator for a path is a unit modulo z. -/
theorem Path.generator_coprime (p : Path k t x y z A B C) {g : ℕ}
    (hg : y*g ≡ x [MOD z]) : Nat.Coprime g z := by
  have hd := Nat.gcd_dvd_right g z
  have he := (hg.dvd_iff hd).mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_left g z) y)
  exact (p.coprime.2.1.of_dvd_left he).eq_one_of_dvd hd

theorem Path.generator (p : Path k t x y z A B C) (hk : 3 ≤ k) (hz : 1 < z) :
    ∃! g : ℕ, 0 < g ∧ g < z ∧ Nat.Coprime g z ∧ y*g ≡ x [MOD z] := by
  obtain ⟨hx,hxy,_,hstrict⟩ := p.sorted hk
  have ht : t ≠ 0 := by
    intro h; subst t; cases p; omega
  have hxz := lt_of_le_of_lt hxy (hstrict ht)
  obtain ⟨g,hg,h⟩ := Nat.exists_mul_mod_eq_of_coprime x p.coprime.2.2 (by omega)
  have h0 : 0 < g := by
    by_contra! hn
    rw [show g = 0 by omega, mul_zero,Nat.zero_mod,Nat.mod_eq_of_lt hxz] at h
    omega
  refine ⟨g,⟨h0,hg,p.generator_coprime h,h⟩,?_⟩
  rintro g' ⟨_,hgl,_,hc⟩
  exact (Nat.ModEq.cancel_left_of_coprime p.coprime.2.2.symm (hc.trans (Nat.ModEq.symm h))).eq_of_lt_of_lt hgl hg

theorem Equation.generator (he : Equation k x y z) (hk : 3 ≤ k) (hx : 0 < x)
    (hxy : x ≤ y) (hyz : y < z) :
    ∃! g : ℕ, 0 < g ∧ g < z ∧ Nat.Coprime g z ∧ y*g ≡ x [MOD z] := by
  obtain ⟨_,_,_,_,p⟩ := reachable hk hx hxy hyz.le he
  exact p.generator hk (by omega)

/-- Product separation without restricting the representatives to a half-period. -/
theorem Path.separation_pos (p : Path k t x y z A B C) (hk : 3 ≤ k)
    {g : ℕ} (hg : y*g ≡ x [MOD z]) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : z ∣ g*u+v ∨ g*u ≡ v [MOD z]) : z ≤ 100*k*u*v := by
  by_cases hu' : 2*u ≤ z
  · by_cases hv' : 2*v ≤ z
    · exact p.separation hk hg hu hv hu' hv' h
    · linarith only [Nat.mul_le_mul_right (u*v) hk, Nat.le_mul_of_pos_left v hu, hv',hv]
  · linarith only [Nat.mul_le_mul_right (u*v) hk, Nat.le_mul_of_pos_right u hv, hu',hu]

end QMC.Markov

