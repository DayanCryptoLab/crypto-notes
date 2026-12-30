module

public import QMC.StarIntegral
public import QMC.Kernel

@[expose] public section

/-!
# Periodic L² discrepancy is an integral on wrapped rectangles
The endpoints u and v specify [u,v) if u ≤ v and [u,1) ∪ [0,v) if u > v.
At equal endpoints the interval is empty. Endpoints in each coordinate
are integrated independently on [0,1].
-/
namespace QMC.Star
noncomputable section

open MeasureTheory Set Finset

def arc (x u v : ℝ) : ℝ :=
  if u ≤ v then (if u ≤ x ∧ x < v then 1 else 0)
  else (if u ≤ x ∨ x < v then 1 else 0)

def arcLen (u v : ℝ) : ℝ := if u ≤ v then v-u else 1-u+v

def periodicD2 {ι : Type*} (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, ∫ w in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    (∑ i ∈ s, (arc (x i) u v * arc (y i) w z - arcLen u v * arcLen w z))^2

private def anchored (x u : ℝ) := hit x u - u
private def delta (x u v : ℝ) := anchored x v - anchored x u

private theorem arc_centered (x u v : ℝ) : arc x u v = arcLen u v + delta x u v := by
  unfold arc arcLen delta anchored hit
  split_ifs <;> first | linarith | grind

private theorem arcLen_off_diagonal {u v : ℝ} (h : v ≠ u) :
    arcLen u v = (1-u)+v-hit u v := by
  unfold arcLen hit
  rcases lt_or_gt_of_ne h with hl | hl <;> split_ifs <;> linarith

private theorem Avg.off_one {f h : ℝ → ℝ} {a : ℝ} (hf : Avg f a) (u : ℝ)
    (he : ∀ v, v ≠ u → f v = h v) : Avg h a := by
  have ha : f =ᵐ[volume] h := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) u] with v hv using he v hv
  exact ⟨hf.integrable.congr_ae (ae_restrict_of_ae ha),
    (intervalIntegral.integral_congr_ae
      (ha.mono (fun _ hv _ => hv.symm))).trans hf.value⟩

variable {x y u : ℝ}

private theorem avg_anchored (hx : x ∈ Icc (0:ℝ) 1) :
    Avg (anchored x) (1/2-x) := by
  exact ((avg_hit hx).sub avg_id).congr (by intro; rfl) (by ring)

private theorem avg_anchored_prod (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Avg (fun u => anchored x u * anchored y u) (kernel x y) := by
  refine ((((avg_hit_prod hx hy).sub (avg_hit_id hx)).sub (avg_hit_id hy)).add avg_sq).congr ?_ rfl
  intro v
  unfold anchored
  ring

private theorem avg_anchored_id (hx : x ∈ Icc (0:ℝ) 1) :
    Avg (fun u => u * anchored x u) (moment x) := by
  refine ((avg_hit_id hx).sub avg_sq).congr ?_ rfl
  intro v
  unfold anchored
  ring

private theorem avg_delta_prod (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Avg2 (fun u v => delta x u v * delta y u v)
      (2*(kernel x y - (1/2-x)*(1/2-y))) := by
  have h₁ := Avg2.tensor (Avg.const 1) (avg_anchored_prod hx hy)
  have h₂ := Avg2.tensor (avg_anchored hy) (avg_anchored hx)
  have h₃ := Avg2.tensor (avg_anchored hx) (avg_anchored hy)
  have h₄ := Avg2.tensor (avg_anchored_prod hx hy) (Avg.const 1)
  refine (((h₁.sub h₂).sub h₃).add h₄).congr ?_ (by ring)
  intro p q
  unfold delta
  ring

private theorem avg_len (hu : u ∈ Icc (0:ℝ) 1) : Avg (arcLen u) (1/2) := by
  have h : Avg (fun v => (1-u)+v-hit u v) (1/2) :=
    (((Avg.const (1-u)).add avg_id).sub (avg_hit hu)).congr (by intro; rfl) (by ring)
  exact h.off_one u (fun _ he => (arcLen_off_diagonal he).symm)

theorem avg_len_sq : Avg2 (fun u v => arcLen u v * arcLen u v) (1/3) := by
  have h (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      Avg (fun v => arcLen u v * arcLen u v) (1/3) := by
    have h₁ := (Avg.const ((1-u)^2)).add (avg_id.scale (2*(1-u)))
    have h₂ := (avg_hit hu).scale (1-2*(1-u))
    have h₃ := (avg_hit_id hu).scale 2
    have h₄ : Avg (fun v => ((1-u)+v-hit u v)*((1-u)+v-hit u v)) (1/3) := by
      refine (((h₁.add avg_sq).add h₂).sub h₃).congr ?_ (by ring)
      intro v
      unfold hit
      split <;> ring
    exact h₄.off_one u (fun v he => by rw [arcLen_off_diagonal he])
  exact ⟨fun u hu => (h u hu).integrable, (Avg.const (1/3)).on_Icc
    (fun u hu => (h u hu).value.symm)⟩

private theorem avg_max (hx : x ∈ Icc (0:ℝ) 1) :
    Avg (fun u => max u x) ((1+x^2)/2) := by
  refine (((Avg.const x).add (avg_hit_id hx)).sub ((avg_hit hx).scale x)).congr ?_ (by ring)
  intro v
  unfold hit
  split
  next h => rw [max_eq_left h.le]; ring
  next h => rw [max_eq_right (not_lt.mp h)]; ring

private theorem avg_kernel (hx : x ∈ Icc (0:ℝ) 1) :
    Avg (fun u => kernel u x) 0 := by
  have h₁ := ((Avg.const 1).sub (avg_max hx))
  have h₂ := (((Avg.const 1).sub avg_sq).mul_const (1/2))
  refine (((h₁.sub h₂).sub (Avg.const ((1-x^2)/2))).add (Avg.const (1/3))).congr ?_ ?_
  · intro v; unfold kernel; ring
  · ring

private theorem avg_len_anchored (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    Avg (fun v => arcLen u v * anchored x v)
      ((1-u)*(1/2-x) - kernel u x) := by
  have h₁ := (avg_anchored hx).scale (1-u)
  have h₂ := avg_anchored_prod hu hx
  exact (h₁.sub h₂).off_one u (fun _ he => by
    rw [arcLen_off_diagonal he]; unfold anchored; ring)

private theorem avg_len_delta (hx : x ∈ Icc (0:ℝ) 1) :
    Avg2 (fun u v => arcLen u v * delta x u v) 0 := by
  have h (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      Avg (fun v => arcLen u v * delta x u v)
       ((1-u)*(1/2-x) - kernel u x - 1/2 * anchored x u) := by
    refine ((avg_len_anchored hx hu).sub ((avg_len hu).mul_const (anchored x u))).congr ?_ rfl
    intro v; unfold delta; ring
  refine ⟨fun u hu => (h u hu).integrable, ?_⟩
  have h₁ := ((Avg.const 1).sub avg_id).mul_const (1/2-x)
  have h₂ := (avg_anchored hx).scale (1/2)
  have hs := (h₁.sub (avg_kernel hx)).sub h₂
  refine (Avg.congr hs (h := fun u => (1-u)*(1/2-x) - kernel u x - 1/2 * anchored x u)
      (fun _ => rfl) ?_).on_Icc (fun u hu => (h u hu).value.symm)
  linarith


variable {n g : ℕ}

private theorem Avg2.scale {F : ℝ → ℝ → ℝ} {r : ℝ} (h : Avg2 F r) (c : ℝ) :
    Avg2 (fun u v => c * F u v) (c*r) := by
  refine ⟨fun u hu => (h.inside u hu).const_mul c, ?_⟩
  simp only [intervalIntegral.integral_const_mul]
  exact h.outside.scale c

private theorem avg_len_arc (hx : x ∈ Icc (0:ℝ) 1) :
    Avg2 (fun u v => arcLen u v * arc x u v) (1/3) := by
  refine (avg_len_sq.add (avg_len_delta hx)).congr ?_ (by ring)
  intro p q; rw [arc_centered]; ring

private theorem avg_arc_lattice (hn : 0 < n) (a i j : ℕ) :
    Avg2 (fun u v => arc (point n a i) u v * arc (point n a j) u v)
      (1/3 + b n a (diff n i j)) := by
  have hx := point_mem hn a i
  have hy := point_mem hn a j
  have h := ((avg_len_sq.add (avg_len_delta hx)).add (avg_len_delta hy)).add (avg_delta_prod hx hy)
  refine h.congr ?_ ?_
  · intro p q; rw [arc_centered,arc_centered]; ring
  · rw [kernel_eq hn]
    unfold t
    ring

private def arcError (n g i : ℕ) (u v w z : ℝ) : ℝ :=
  arc (point n 1 i) u v * arc (point n g i) w z - arcLen u v * arcLen w z

/-- Pair product after integration over the endpoints of the second arc. -/
private def reduced (n g i j : ℕ) (u v : ℝ) : ℝ :=
    (1/3 + b n g (diff n i j)) *
       (arc (point n 1 i) u v * arc (point n 1 j) u v) -
    (1/3) * (arcLen u v * arc (point n 1 i) u v) -
    (1/3) * (arcLen u v * arc (point n 1 j) u v) +
    (1/3) * (arcLen u v * arcLen u v)

private theorem integrate_vertical (hn : 0 < n) (g i j : ℕ) (u v : ℝ) :
    Avg2 (fun w z => arcError n g i u v w z * arcError n g j u v w z) (reduced n g i j u v) := by
  have h₁ := (avg_arc_lattice hn g i j).scale (arc (point n 1 i) u v * arc (point n 1 j) u v)
  have h₂ := (avg_len_arc (point_mem hn g i)).scale (arcLen u v * arc (point n 1 i) u v)
  have h₃ := (avg_len_arc (point_mem hn g j)).scale (arcLen u v * arc (point n 1 j) u v)
  have h₄ := avg_len_sq.scale (arcLen u v * arcLen u v)
  refine (((h₁.sub h₂).sub h₃).add h₄).congr ?_ ?_
  · intro r s; unfold arcError; ring
  · unfold reduced; ring

private def periodicPair (n g i j : ℕ) : ℝ :=
  b n 1 (diff n i j) * b n g (diff n i j) + b n 1 (diff n i j) / 3 + b n g (diff n i j) / 3

private theorem integrate_horizontal (hn : 0 < n) (g i j : ℕ) :
    Avg2 (reduced n g i j) (periodicPair n g i j) := by
  have h₁ := (avg_arc_lattice hn 1 i j).scale (1/3 + b n g (diff n i j))
  have h₂ := (avg_len_arc (point_mem hn 1 i)).scale (1/3)
  have h₃ := (avg_len_arc (point_mem hn 1 j)).scale (1/3)
  have h₄ := avg_len_sq.scale (1/3)
  refine (((h₁.sub h₂).sub h₃).add h₄).congr (fun _ _ => rfl) ?_
  unfold periodicPair
  ring

private theorem inner_value (hn : 0 < n) (g : ℕ) (u v : ℝ) :
    (∫ w in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
       (∑ i ∈ range n, arcError n g i u v w z)^2) =
      ∑ i ∈ range n, ∑ j ∈ range n, reduced n g i j u v := by
  have h := Avg2.sum (range n)
    (fun i w z => ∑ j ∈ range n, arcError n g i u v w z * arcError n g j u v w z)
    (fun i => ∑ j ∈ range n, reduced n g i j u v) (fun i _ =>
      Avg2.sum (range n) (fun j w z => arcError n g i u v w z * arcError n g j u v w z)
        (fun j => reduced n g i j u v) (fun j _ => integrate_vertical hn g i j u v))
  exact (h.congr (H := fun w z => (∑ i ∈ range n, arcError n g i u v w z)^2)
    (fun _ _ => by rw [sq, sum_mul_sum]) rfl).outside.value

private theorem periodic_pair_total (hn : 0 < n) (hg : n.Coprime g) :
    (∑ i ∈ range n, ∑ j ∈ range n, periodicPair n g i j) = V n g := by
  have h {a : ℕ} (ha : n.Coprime a) :
      (∑ i ∈ range n, ∑ j ∈ range n, b n a (diff n i j)) = 1/6 := by
    rw [sum_comm]
    simp only [b_diff_sum hn ha, sum_const, card_range, nsmul_eq_mul]
    field_simp
  unfold periodicPair V
  simp only [sum_add_distrib, ← Finset.sum_div, b_pair hn, h (Nat.coprime_one_right n), h hg]
  ring

/-- Periodic L² discrepancy on the torus before normalization by n².
The derivation starts at the fourfold integral of the actual rectangle discrepancy. -/
theorem periodic_D2_eq (hn : 0 < n) (hg : n.Coprime g) :
    periodicD2 (range n) (point n 1) (point n g) = V n g := by
  have h := Avg2.sum (range n) (fun i u v => ∑ j ∈ range n, reduced n g i j u v)
    (fun i => ∑ j ∈ range n, periodicPair n g i j)
    (fun i _ => Avg2.sum (range n) (reduced n g i) (periodicPair n g i)
      (fun j _ => integrate_horizontal hn g i j))
  exact (h.congr (H := fun u v => ∫ w in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    (∑ i ∈ range n, arcError n g i u v w z)^2)
    (fun u v => (inner_value hn g u v).symm) (periodic_pair_total hn hg)).outside.value

end
end QMC.Star

