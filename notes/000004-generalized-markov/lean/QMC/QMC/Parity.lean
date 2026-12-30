module

public import QMC.Branches

@[expose] public section

/-! The parity of the canonical Euclidean digit list and the half-interval
of the positive inverse. On the all-L branch the latter has period six. -/
namespace QMC.Markov
open QMC.Periodic

variable {a b c n g h k q t x y z w : ℕ}

private theorem half_step (ha : 0 < a) (hn : 2*a ≤ n) (hb : 0 < b)
    (h : b*g = a+n*q) : 2*g ≤ n ↔ 2*q < b := by
  constructor
  · intro hi
    by_contra! hu
    nlinarith only [ha,h,Nat.mul_le_mul_left b hi,Nat.mul_le_mul_left n hu]
  · intro hi
    apply Nat.le_of_mul_le_mul_left _ hb
    nlinarith only [h,hn,Nat.mul_le_mul_left n (show 2*q+1 ≤ b by omega)]

private theorem smaller (ha : a < n) (hq : q < b) (h : b*g = a+n*q) : g < n := by
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  nlinarith only [ha,h,Nat.mul_le_mul_left n (show q+1 ≤ b by omega)]

theorem parity_inverse (hg : 0 < g) (hgn : g < n) (hh : 0 < h) (hhn : h < n)
    (hinv : g*h ≡ 1 [MOD n]) : (digits n g).length % 2 = 1 ↔ 2*h ≤ n := by
  induction g using Nat.strong_induction_on generalizing n h with
  | ind g ih =>
    have hn : 1 < n := by omega
    by_cases h1 : g = 1
    · subst g
      rw [one_mul] at hinv
      rw [hinv.eq_of_lt_of_lt hhn hn,digits,dite_eq_right (by decide : (1:ℕ) ≠ 0),
        Nat.mod_one,digits,dite_eq_left rfl,List.length_cons,List.length_nil]
      omega
    let q := g*h/n
    have he : g*h = 1+n*q := by
      have he' := Nat.mod_add_div (g*h) n
      have hr : g*h%n = 1 := Eq.trans hinv (Nat.mod_eq_of_lt hn)
      rw [hr] at he'
      exact he'.symm
    have hq : q < g := by
      by_contra! h'
      nlinarith only [Nat.mul_lt_mul_of_pos_left hhn hg,he,Nat.mul_le_mul_left n h']
    have hq' : 0 < q := by
      by_contra! h'
      rw [Nat.eq_zero_of_le_zero h',mul_zero] at he
      have := Nat.le_mul_of_pos_right g hh
      omega
    have hi : (n%g)*(g-q) ≡ 1 [MOD g] := by
      refine (Nat.ModEq.mul_right _ (show n%g ≡ n [MOD g] from Nat.mod_mod n g)).trans ?_
      apply Nat.ModEq.add_right_cancel' (n*q)
      rw [← Nat.mul_add,Nat.sub_add_cancel hq.le,← he]
      exact (dvd_mul_left _ _).modEq_zero_nat.trans (dvd_mul_right _ _).modEq_zero_nat.symm
    have hr : 0 < n%g := by
      by_contra! hz
      rw [show n%g=0 by omega,zero_mul] at hi
      have h10 := hi.eq_of_lt_of_lt hg (by omega)
      omega
    have hi' := ih _ (Nat.mod_lt _ hg) hr (Nat.mod_lt _ hg)
      (Nat.sub_pos_of_lt hq) (show g-q < g by omega) hi
    rw [digits,dite_eq_right hg.ne',List.length_cons,half_step (by decide) (by omega) hg he]
    omega

private theorem lift_residue (ha : 0 < a) (hn : 2*a < n)
    (hu : h < b) (hx : x*h ≡ a [MOD b]) (hd : b ∣ x+n) :
    ∃ g, 0 < g ∧ g < n ∧ b*g ≡ a [MOD n] ∧ (2*g ≤ n ↔ 2*h < b) ∧ 2*g ≠ n := by
  have hd' : b ∣ a+n*h := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (hx.symm.add_right (n*h)).trans ?_
    rw [← add_mul]
    exact (dvd_mul_of_dvd_left hd h).modEq_zero_nat
  obtain ⟨g,hg⟩ := hd'
  have hgp : 0 < g := by
    by_contra! h0
    rw [show g=0 by omega,mul_zero] at hg
    omega
  refine ⟨g,hgp,smaller (by omega) hu hg.symm,?_,half_step ha hn.le (by omega) hg.symm,?_⟩
  · rw [← hg]
    exact Nat.add_mul_mod_self_left _ _ _
  · intro he
    have hq := (half_step ha hn.le (by omega) hg.symm).mp he.le
    nlinarith only [hn,hg,congrArg (b*·) he,Nat.mul_le_mul_left n (show 2*h+1 ≤ b by omega)]

/-- At (x,y,z), keep the generator, its inverse and a third residue modulo y. -/
private def ResiduesA (t x y z : ℕ) : Prop :=
  ∃ g h r : ℕ,
    0 < g ∧ g < z ∧ y*g ≡ x [MOD z] ∧ 2*g ≠ z ∧ (2*g ≤ z ↔ 1 ≤ t%6 ∧ t%6 ≤ 3) ∧
    0 < h ∧ h < z ∧ x*h ≡ y [MOD z] ∧ 2*h ≠ z ∧ (2*h ≤ z ↔ t%6 ≤ 2) ∧
    r < y ∧ x*r ≡ z [MOD y] ∧ 2*r ≠ y ∧ (2*r ≤ y ↔ t%6 ≤ 1 ∨ 5 ≤ t%6)

private theorem ResiduesA.step (h : ResiduesA t x y z) (hk : 4 ≤ k)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hw : x+w = k*y*z) :
    ResiduesA (t+1) y z w := by
  have hzw : 2*z < w := by
    have hk' : 4 ≤ k*y := hk.trans (Nat.le_mul_of_pos_right _ (by omega))
    have := Nat.mul_le_mul_right z hk'
    omega
  have hz : z ∣ x+w := by rw [hw]; exact dvd_mul_left _ _
  have hy : y ∣ x+w := by rw [hw]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨g,h,r,hg,hgz,hg',hg₂,hg₃,hh,hhz,hh',hh₂,hh₃,hr,hr',hr₂,hr₃⟩ := h
  obtain ⟨G,hG,hGw,hG',hG₂,hG₃⟩ := lift_residue (by omega) (by omega) hhz hh' hz
  obtain ⟨H,hH,hHw,hH',hH₂,hH₃⟩ := lift_residue (by omega) hzw hr hr' hy
  have hm : y*(z-g) ≡ w [MOD z] := by
    apply Nat.ModEq.add_left_cancel' (y*g)
    rw [← Nat.mul_add,Nat.add_sub_of_le hgz.le]
    exact (dvd_mul_left _ _).modEq_zero_nat.trans
      ((hg'.add_right w).trans hz.modEq_zero_nat).symm
  exact ⟨G,H,z-g,hG,hGw,hG',hG₃,by omega,hH,hHw,hH',hH₃,by omega,by omega,hm,by omega,by omega⟩

private theorem spineA_residues (hk : 4 ≤ k) (t : ℕ) :
    ResiduesA (t+1) (spineA k (t+1)).1 (spineA k (t+1)).2.1 (spineA k (t+1)).2.2 := by
  induction t with
  | zero =>
    simp only [spineA,mul_one]
    refine ⟨1,1,0,by omega,by omega,Nat.ModEq.refl _,by omega,by omega,
      by omega,by omega,Nat.ModEq.refl _,by omega,by omega,by omega,?_,by omega,by omega⟩
    exact (dvd_trans (dvd_refl 1) (one_dvd _)).modEq_zero_nat.symm
  | succ t ih =>
    have hk' : 3 ≤ k := by omega
    obtain ⟨hx,hxy,hyz,_⟩ := (spineA_path hk' (t+1)).sorted hk'
    have hv : (spineA k (t+1)).1 ≤ k*(spineA k (t+1)).2.1*(spineA k (t+1)).2.2 := by
      exact (hxy.trans hyz).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
    exact ih.step hk hx hxy hyz (Nat.add_sub_of_le hv)

/-- Canonical lengths on path A are odd exactly at depths 0, 1, 2 modulo
six, with the root excluded and the positive generator congruence. -/
theorem spineA_parity (hk : 4 ≤ k) (ht : 0 < t) (hp : spineA k t = (x,y,z))
    (hg : g < z) (hm : y*g ≡ x [MOD z]) :
    (digits z g).length % 2 = 1 ↔ t%6 ≤ 2 := by
  obtain _|t := t
  · omega
  have h := spineA_residues hk t
  have hc := (spineA_path (show 3 ≤ k by omega) (t+1)).coprime.2.2.symm
  rw [hp] at h hc
  change Nat.Coprime z y at hc
  change ResiduesA (t+1) x y z at h
  obtain ⟨G,H,_,hG,hGz,hG',_,_,hH,hHz,hH',_,hp',_⟩ := h
  have he := (Nat.ModEq.cancel_left_of_coprime hc (hm.trans hG'.symm)).eq_of_lt_of_lt hg hGz
  subst G
  have hinv : g*H ≡ 1 [MOD z] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rw [← Nat.mul_assoc,Nat.mul_one]
    exact (hm.mul_right H).trans hH'
  exact (parity_inverse hG hg hH hHz hinv).trans hp'

end QMC.Markov
