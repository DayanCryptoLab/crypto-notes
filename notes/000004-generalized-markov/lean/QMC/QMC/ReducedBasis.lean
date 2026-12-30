module

public import QMC.Geometry
public import QMC.Circumcenter
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-! # Reduced dual bases, Euclidean minimum and strict hexagonal bound -/

noncomputable section
namespace QMC.Covering
open QMC.Geometry

def dot (u v : Point) : ℤ := u.1*v.1 + u.2*v.2

def det (u v : Point) : ℤ := u.1*v.2 - u.2*v.1

def lattice (N g : ℤ) (v : Point) := N ∣ v.1 + g*v.2

structure Basis (N g : ℤ) (u v : Point) : Prop where
  left : lattice N g u
  right : lattice N g v
  area : (det u v)^2 = N^2

def Gram (u v : Point) := Reduced (dot u u) (dot u v) (dot v v)

variable {N g : ℤ} {u v : Point}

theorem dot_sq (u : Point) : dot u u = (normSq u : ℤ) := by
  simp [normSq,dot,sq_abs,←sq]

theorem Basis.gram (h : Basis N g u v) :
    dot u u*dot v v - (dot u v)^2 = N^2 := by
  rw [← h.area]
  unfold dot det
  ring

theorem Basis.area_real (h : Basis N g u v) :
    (dot u u:ℝ)*dot v v - (dot u v:ℝ)^2 = (N:ℝ)^2 := by
  exact_mod_cast h.gram

theorem Basis.positive (h : Basis N g u v) (hN : 0 < N) : 0 < dot u u := by
  have hn := h.gram
  rw [dot_sq u] at hn ⊢
  by_contra! h'
  have hz : (normSq u:ℤ) = 0 := by omega
  rw [hz] at hn
  nlinarith [sq_nonneg (dot u v)]

private theorem Basis.swap (h : Basis N g u v) : Basis N g v u :=
  ⟨h.right,h.left,by rw [← h.area]; unfold det; ring⟩

private theorem Basis.neg (h : Basis N g u v) : Basis N g u (-v.1,-v.2) := by
  refine ⟨h.left,?_,?_⟩
  · change N ∣ -v.1+g*(-v.2)
    rw [mul_neg, ← neg_add]
    exact dvd_neg.mpr h.right
  · rw [← h.area]
    simp only [det]
    ring

private theorem Basis.sub (h : Basis N g u v) : Basis N g u (v.1-u.1,v.2-u.2) := by
  refine ⟨h.left,?_,?_⟩
  · change N ∣ v.1-u.1+g*(v.2-u.2)
    rw [show v.1-u.1+g*(v.2-u.2) = v.1+g*v.2-(u.1+g*u.2) by ring]
    exact dvd_sub h.right h.left
  · rw [← h.area]
    simp only [det]
    ring

private theorem minpair (N g : ℤ) :
    ∃ u v : Point, Basis N g u v ∧
      ∀ x y : Point, Basis N g x y → dot u u + dot v v ≤ dot x x + dot y y := by
  classical
  have hex : ∃ n : ℕ, ∃ u v : Point, Basis N g u v ∧ normSq u + normSq v = n := by
    refine ⟨_, (N,0), (-g,1), ⟨?_,?_,?_⟩, rfl⟩ <;> simp [lattice,det]
  obtain ⟨u,v,h,he⟩ := Nat.find_spec hex
  refine ⟨u,v,h,fun x y hxy => ?_⟩
  simp only [dot_sq]
  have hl := Nat.find_min' hex (m := normSq x+normSq y) ⟨x,y,hxy,rfl⟩
  omega

theorem exists_reduced (hN : 0 < N) (g : ℤ) :
    ∃ u v : Point, Basis N g u v ∧ Gram u v := by
  obtain ⟨u,v,h,hm⟩ := minpair N g
  obtain ⟨u,v,h,hm,hc⟩ : ∃ x y : Point, Basis N g x y ∧
      (∀ r s : Point, Basis N g r s → dot x x + dot y y ≤ dot r r + dot s s) ∧
      dot x x ≤ dot y y := by
    rcases le_total (dot u u) (dot v v) with h' | h'
    · exact ⟨u,v,h,hm,h'⟩
    · exact ⟨v,u,h.swap,fun r s h => by rw [add_comm]; exact hm r s h,h'⟩
  have choose (x y : Point) (hxy : Basis N g x y)
      (hsize : dot x x + dot y y = dot u u + dot v v)
      (horder : dot x x ≤ dot y y) (hs : 0 ≤ dot x y) : Gram x y := by
    have hsmall : 2*dot x y ≤ dot x x := by
      have hle := hm _ _ hxy.sub
      rw [← hsize] at hle
      simp only [dot] at hle ⊢
      linarith
    exact ⟨by exact_mod_cast hxy.positive hN, by exact_mod_cast hs,
      by exact_mod_cast hsmall, by exact_mod_cast horder⟩
  rcases le_total 0 (dot u v) with hn | hn
  · exact ⟨u,v,h,choose _ _ h rfl hc hn⟩
  · refine ⟨u,(-v.1,-v.2),h.neg,choose _ _ h.neg ?_ ?_ ?_⟩
    · simp [dot]
    · simpa [dot]
    · simp only [dot] at hn ⊢
      linarith

private theorem lattice.det_dvd {z w : Point} (hz : lattice N g z) (hw : lattice N g w) :
    N ∣ det z w := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨b,hb⟩ := hw
  refine ⟨a*w.2-b*z.2,?_⟩
  unfold det
  linear_combination w.2*ha - z.2*hb

theorem Basis.coordinates (h : Basis N g u v) (hN : 0 < N)
    {z : Point} (hz : lattice N g z) :
    ∃ m n : ℤ, z.1 = u.1*m+v.1*n ∧ z.2 = u.2*m+v.2*n := by
  have hd : det u v = N ∨ det u v = -N := sq_eq_sq_iff_eq_or_eq_neg.mp h.area
  have hn : det u v ≠ 0 := by omega
  have hdiv (k : ℤ) (hk : N ∣ k) : det u v ∣ k := by
    rcases hd with h' | h' <;> simpa [h']
  obtain ⟨m,hm⟩ := hdiv _ (hz.det_dvd h.right)
  obtain ⟨n,hn'⟩ := hdiv _ (h.left.det_dvd hz)
  refine ⟨m,n, mul_left_cancel₀ hn ?_, mul_left_cancel₀ hn ?_⟩
  · unfold det at hm hn' ⊢
    linear_combination u.1*hm + v.1*hn'
  · unfold det at hm hn' ⊢
    linear_combination u.2*hm + v.2*hn'

theorem Basis.linear (h : Basis N g u v) (m n : ℤ) :
    lattice N g (u.1*m+v.1*n,u.2*m+v.2*n) := by
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  refine ⟨a*m+b*n,?_⟩
  dsimp
  linear_combination m*ha+n*hb

theorem gram_form (u v : Point) (x y : ℝ) :
    ((u.1:ℝ)*x+v.1*y)^2 + ((u.2:ℝ)*x+v.2*y)^2 =
      form (dot u u) (dot u v) (dot v v) x y := by
  unfold dot form
  push_cast
  ring

theorem Basis.minimum {M b : ℕ} (h : Basis M b u v) (hM : 0 < M) (hr : Gram u v) :
    (R2 M b : ℤ) = dot u u := by
  have hM' : (0:ℤ) < M := by exact_mod_cast hM
  obtain ⟨⟨z,hz,hz'⟩,hl⟩ := shortest_R2 M b
  have hp := h.positive hM'
  refine le_antisymm ?_ ?_
  · rw [dot_sq]
    apply Int.ofNat_le.mpr
    apply hl u
    refine ⟨?_,h.left⟩
    by_contra! h0
    simp [dot,h0] at hp
  · obtain ⟨m,n,hx,hy⟩ := h.coordinates hM' (z := z) hz.2
    have hne : m ≠ 0 ∨ n ≠ 0 := by
      by_contra! h0
      simp [h0] at hx hy
      exact hz.1.elim (fun h => h hx) (fun h => h hy)
    have hm := shortest hr hne
    rw [← gram_form] at hm
    rw [← hz', ← dot_sq, show dot z z = (u.1*m+v.1*n)^2 + (u.2*m+v.2*n)^2 by
      unfold dot; rw [hx,hy]; ring]
    exact_mod_cast hm

theorem Basis.strict_hex (h : Basis N g u v) (hN : 0 < N) (hr : Gram u v) :
    4/3 < (dot v v:ℝ)*(dot u u+dot v v-2*(dot u v:ℝ)) /
      ((dot u u:ℝ)*dot v v-(dot u v:ℝ)^2) := by
  refine lt_of_le_of_ne (hex_bound hr) ?_
  intro he
  obtain ⟨h1,h2⟩ := (hex_eq hr).mp he.symm
  have hA : 0 < (dot u u : ℝ) := by exact_mod_cast h.positive hN
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hg := h.area_real
  rw [← h1, ← h2] at hg
  have hi : Irrational (√3) := by simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  apply hi
  refine ⟨(2*(N:ℚ)) / dot u u, ?_⟩
  push_cast
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2*(N:ℝ)/dot u u)]
  congr 1
  field_simp
  rw [← h2]
  nlinarith

end QMC.Covering
