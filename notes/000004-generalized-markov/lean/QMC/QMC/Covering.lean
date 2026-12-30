module

public import QMC.ReducedBasis

@[expose] public section

/-! # Torus covering radius and mesh ratio

The point set is represented by all integer translates of (i/N,gi/N).
The lower bound quantifies over all centers in the plane, which represents
the flat torus without a boundary convention.
-/

noncomputable section
namespace QMC.Covering
open QMC.Geometry

def dualCover (N g : ℤ) (R : ℝ) : Prop :=
  ∀ X Y : ℝ, ∃ z : Point, lattice N g z ∧ (X-z.1)^2+(Y-z.2)^2 ≤ R

def gridCover (N g : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ X Y : ℝ, ∃ i : ℕ, i < N ∧ ∃ a b : ℤ,
    (X-(i:ℝ)/N-a)^2+(Y-(g:ℝ)*i/N-b)^2 ≤ r^2

def h2 (N g : ℕ) := sInf {r : ℝ | gridCover N g r}

def mesh (N g : ℕ) := h2 N g / q2 N g

variable {N g : ℕ} {u v : Point}

private theorem lifting (hN : 0 < N) (g : ℕ) (z : Point) :
    lattice N g z ↔ ∃ i : ℕ, i < N ∧ ∃ a b : ℤ,
      z.2 = (i:ℤ)+N*a ∧ -z.1 = (g:ℤ)*i+N*b := by
  have hn : (0:ℤ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨m,hm⟩
    let r := z.2 % N
    have hr : 0 ≤ r := Int.emod_nonneg _ hn.ne'
    have hr' : r < N := Int.emod_lt_of_pos _ hn
    have hx : z.2 = (r.toNat:ℤ)+N*(z.2/N) := by
      rw [Int.toNat_of_nonneg hr]
      exact (Int.emod_add_mul_ediv ..).symm
    refine ⟨r.toNat,by omega,z.2/N,(g:ℤ)*(z.2/N)-m,hx,?_⟩
    linear_combination -hm + (g:ℤ)*hx
  · rintro ⟨i,_,a,b,ha,hb⟩
    refine ⟨(g:ℤ)*a-b,?_⟩
    linear_combination (g:ℤ)*ha-hb

private theorem dist_scale (hN : 0 < N) (g i : ℕ) (a b : ℤ) (z : Point)
    (hx : z.2 = (i:ℤ)+N*a) (hy : -z.1 = (g:ℤ)*i+N*b) (X Y : ℝ) :
    (-(N:ℝ)*Y-z.1)^2+((N:ℝ)*X-z.2)^2 =
    (N:ℝ)^2*((X-(i:ℝ)/N-a)^2+(Y-(g:ℝ)*i/N-b)^2) := by
  rw [hx,show z.1 = -((g:ℤ)*i+N*b) by omega]
  push_cast
  field_simp
  ring

theorem grid_iff (hN : 0 < N) (g : ℕ) (r : ℝ) :
    gridCover N g r ↔ 0 ≤ r ∧ dualCover N g ((N:ℝ)^2*r^2) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h X Y
    obtain ⟨i,hi,a,b,hd⟩ := h (Y/N) (-X/N)
    let z : Point := (-((g:ℤ)*i+N*b),(i:ℤ)+N*a)
    have hy : -z.1 = (g:ℤ)*i+N*b := neg_neg _
    refine ⟨z,(lifting hN g z).mpr ⟨i,hi,a,b,rfl,hy⟩,?_⟩
    have he := dist_scale hN g i a b z rfl hy (Y/N) (-X/N)
    rw [show -(N:ℝ)*(-X/N) = X by field_simp,
        show (N:ℝ)*(Y/N) = Y by field_simp] at he
    exact he.trans_le (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  · intro h X Y
    obtain ⟨z,hz,hd⟩ := h (-(N:ℝ)*Y) ((N:ℝ)*X)
    obtain ⟨i,hi,a,b,hx,hy⟩ := (lifting hN g z).mp hz
    rw [dist_scale hN g i a b z hx hy X Y] at hd
    exact ⟨i,hi,a,b,le_of_mul_le_mul_left hd (by positivity)⟩

private theorem shift_form (u v z : Point) (x y : ℝ) (m n : ℤ)
    (hx : z.1 = u.1*m+v.1*n) (hy : z.2 = u.2*m+v.2*n) :
    ((u.1:ℝ)*x+v.1*y-z.1)^2+((u.2:ℝ)*x+v.2*y-z.2)^2 =
    form (dot u u) (dot u v) (dot v v) (x-m) (y-n) := by
  rw [← gram_form, hx, hy]
  push_cast
  ring

private theorem real_coordinates (hb : Basis N g u v) (hn : 0 < N) (X Y : ℝ) :
    ∃ x y : ℝ, (u.1:ℝ)*x+v.1*y=X ∧ (u.2:ℝ)*x+v.2*y=Y := by
  have hd : (det u v:ℝ) ≠ 0 := by
    have hd' : (det u v:ℝ)^2 = (N:ℝ)^2 := by exact_mod_cast hb.area
    intro he
    rw [he, zero_pow (by decide), eq_comm] at hd'
    exact (by positivity : (N:ℝ)^2 ≠ 0) hd'
  refine ⟨(X*v.2-Y*v.1)/det u v, (Y*u.1-X*u.2)/det u v,?_,?_⟩ <;>
    field_simp <;> unfold det <;> push_cast <;> ring

theorem Basis.cover_iff (hb : Basis N g u v) (hn : 0 < N) (R : ℝ) :
    dualCover N g R ↔ Covers (dot u u) (dot u v) (dot v v) R := by
  constructor
  · intro h x y
    obtain ⟨z,hz,hd⟩ := h ((u.1:ℝ)*x+v.1*y) ((u.2:ℝ)*x+v.2*y)
    obtain ⟨m,n,hx,hy⟩ := hb.coordinates (by exact_mod_cast hn) hz
    rw [shift_form u v z x y m n hx hy] at hd
    exact ⟨m,n,hd⟩
  · intro h X Y
    obtain ⟨x,y,rfl,rfl⟩ := real_coordinates hb hn X Y
    obtain ⟨m,n,hd⟩ := h x y
    refine ⟨_,hb.linear m n,?_⟩
    rw [shift_form u v _ x y m n rfl rfl]
    exact hd

theorem Basis.covering_radius (hb : Basis N g u v) (hn : 0 < N) (hr : Gram u v) :
    IsLeast {r : ℝ | gridCover N g r}
      (√(circumSq (dot u u) (dot u v) (dot v v)) / N) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hc : 0 ≤ circumSq (dot u u) (dot u v) (dot v v) := by
    obtain ⟨m,n,h⟩ := covering_bound hr 0 0
    exact (Reduced.form_nn hr _ _).trans h
  obtain ⟨lo,hi⟩ := circumcenter hr
  constructor
  · rw [Set.mem_ofPred_eq, grid_iff hn, hb.cover_iff hn,
      div_pow, Real.sq_sqrt hc, mul_div_cancel₀ _ (by positivity : (N:ℝ)^2 ≠ 0)]
    exact ⟨by positivity,lo⟩
  · intro r hr'
    rw [Set.mem_ofPred_eq, grid_iff hn, hb.cover_iff hn] at hr'
    have h := hi hr'.2
    rw [div_le_iff₀ hp, Real.sqrt_le_iff]
    exact ⟨mul_nonneg hr'.1 hp.le,by rw [mul_pow,mul_comm]; exact h⟩

theorem Basis.cover_eq (hb : Basis N g u v) (hn : 0 < N) (hr : Gram u v) :
    h2 N g = √(circumSq (dot u u) (dot u v) (dot v v)) / N :=
  (hb.covering_radius hn hr).csInf_eq

theorem Basis.mesh_sq (hb : Basis N g u v) (hn : 0 < N) (hr : Gram u v) :
    mesh N g ^2 = (dot v v:ℝ)*(dot u u+dot v v-2*(dot u v:ℝ)) /
      ((dot u u:ℝ)*dot v v-(dot u v:ℝ)^2) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hu : 0 < (dot u u:ℝ) := Reduced.pos hr
  have hd : 0 < (dot u u:ℝ)*dot v v-(dot u v:ℝ)^2 := Reduced.det_pos hr
  have hc : 0 ≤ circumSq (dot u u) (dot u v) (dot v v) := by
    obtain ⟨m,n,h⟩ := covering_bound hr 0 0
    exact (Reduced.form_nn hr _ _).trans h
  rw [mesh, hb.cover_eq hn hr, q2, ← Int.cast_natCast (R := ℝ) (R2 N g), hb.minimum hn hr,
    div_pow, div_pow, div_pow, Real.sq_sqrt hc, Real.sq_sqrt hu.le, circumSq]
  field_simp
  ring

theorem strict_mesh_sq (hn : 0 < N) (g : ℕ) : 4/3 < mesh N g ^2 := by
  have hn' : (0:ℤ) < N := by exact_mod_cast hn
  obtain ⟨u,v,hb,hr⟩ := exists_reduced hn' g
  rw [hb.mesh_sq hn hr]
  exact hb.strict_hex hn' hr

theorem strict_mesh (hn : 0 < N) (g : ℕ) : 2/√3 < mesh N g := by
  obtain ⟨u,v,hb,hr⟩ := exists_reduced (by exact_mod_cast hn : (0:ℤ)<N) g
  have hh : 0 ≤ h2 N g := by rw [hb.cover_eq hn hr]; positivity
  have hm : 0 ≤ mesh N g := by unfold mesh q2; positivity
  have he : (2/√3)^2 = 4/3 := by rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  nlinarith [strict_mesh_sq hn g]

end QMC.Covering
