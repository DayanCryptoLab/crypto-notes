module

public import QMC.Covering
public import QMC.Middle

@[expose] public section

/-! # Explicit quasi-uniformity of grids with bounded partial quotients -/

noncomputable section
namespace QMC.Covering
open QMC.Geometry QMC.Periodic

variable {N g M : ℕ}

private theorem height_vs_norm {z : Geometry.Point} (hg : 0 < g) (hgN : g < N)
    (hz : dual N g z) (hne : z ≠ 0) : 2*height z ≤ normSq z := by
  have hn : 1 < N := by omega
  have ht : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  unfold normSq height
  by_cases hx : z.1 = 0
  · have hy : 2 ≤ z.2.natAbs := by
      by_contra! h
      have hv : z.2 = 1 ∨ z.2 = -1 := by omega
      have hdiv : (N:ℤ) ∣ (g:ℤ) := by
        rcases hv with h' | h' <;> simpa [dual,hx,h'] using hz
      exact (not_le_of_gt hgN) (Nat.le_of_dvd hg (by exact_mod_cast hdiv))
    rw [hx,Int.natAbs_zero,max_eq_right (by omega : 1 ≤ z.2.natAbs)]
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add,max_eq_left
      (by decide : (0 : ℕ) ≤ 1), one_mul]
    nlinarith
  by_cases hy : z.2 = 0
  · have hd : (N:ℤ) ∣ z.1 := by simpa [dual,hy] using hz
    have hdiv : N ∣ z.1.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hx' := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdiv
    rw [hy,Int.natAbs_zero,max_eq_right (by omega : 1 ≤ z.1.natAbs)]
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,max_eq_left
      (by decide : (0 : ℕ) ≤ 1), mul_one]
    nlinarith
  rw [max_eq_right (Int.natAbs_pos.mpr hx),max_eq_right (Int.natAbs_pos.mpr hy)]
  suffices 2*((z.1.natAbs:ℤ)*z.2.natAbs) ≤ (z.1.natAbs:ℤ)^2+(z.2.natAbs:ℤ)^2 by
    exact_mod_cast this
  nlinarith [sq_nonneg ((z.1.natAbs:ℤ)-z.2.natAbs)]

theorem reduced_lower (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g)
    (hM : ∀ c ∈ digits N g, c ≤ M) : 2*N ≤ (M+2)*R2 N g := by
  obtain ⟨z,hz,he⟩ := (shortest_R2 N g).1
  have hn : z ≠ 0 := by
    intro h
    exact hz.1.elim (fun h' => h' (congrArg Prod.fst h)) (fun h' => h' (congrArg Prod.snd h))
  have hl := prod_bound hgN hc hM (z := z) hz.2 hn
  have hh := height_vs_norm hg hgN (z := z) hz.2 hn
  rw [← he]
  calc
    _ ≤ 2*((M+2)*height z) := Nat.mul_le_mul_left 2 hl
    _ = (M+2)*(2*height z) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

private theorem mesh_ineq {A B C : ℝ} (h : Reduced A B C) :
    C*(A+C-2*B)/(A*C-B^2) ≤ 1+(A*C-B^2)/A^2 := by
  have hd := h.det_pos
  obtain ⟨hA,hB,hAB,hAC⟩ := h
  have h1 : 0 ≤ B*(A-B) := mul_nonneg hB (by linarith)
  have h2 : B*(A-B) ≤ 2*(A*C-B^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hAC hA.le]
  have h3 := mul_nonneg h1 (sub_nonneg.mpr h2)
  have hd' : 0 < C*A-B^2 := by rwa [mul_comm C]
  field_simp
  linarith

theorem mesh_upper (hn : 0 < N) (g : ℕ) :
    mesh N g ^ 2 ≤ 1+((N:ℝ)/R2 N g)^2 := by
  obtain ⟨u,v,hb,hr⟩ := exists_reduced (by exact_mod_cast hn : (0:ℤ)<N) g
  have hm : (R2 N g:ℝ) = (dot u u:ℝ) := by exact_mod_cast hb.minimum hn hr
  have hi := mesh_ineq hr
  rw [hb.area_real,Int.cast_natCast] at hi
  rw [hb.mesh_sq hn hr,hb.area_real,Int.cast_natCast,hm,div_pow]
  exact hi

theorem bounded_mesh (hg : 0 < g) (hgN : g < N) (hc : N.Coprime g)
    (hM : ∀ c ∈ digits N g, c ≤ M) :
    mesh N g ≤ √(1+(((M:ℝ)+2)/2)^2) := by
  have hn := hg.trans hgN
  have hR : 0 < (R2 N g:ℝ) := by
    obtain ⟨u,v,hb,hr⟩ := exists_reduced (by exact_mod_cast hn : (0:ℤ)<N) g
    exact_mod_cast (hb.minimum hn hr).symm ▸ hb.positive (by exact_mod_cast hn)
  have h1 : (N:ℝ)/R2 N g ≤ ((M:ℝ)+2)/2 := by
    rw [div_le_div_iff₀ hR (by norm_num),mul_comm]
    exact_mod_cast reduced_lower hg hgN hc hM
  exact Real.le_sqrt_of_sq_le ((mesh_upper hn g).trans
    (add_le_add_right (pow_le_pow_left₀ (by positivity) h1 2) _))

end QMC.Covering
