module

public import QMC.Window

@[expose] public section

/-! Reindexing the smoothed block sum by a basis of the original lattice. -/

noncomputable section

namespace QMC.Window
open QMC.Periodic

variable {N g a b u v c d : ℕ} {s : ℝ} {e : ℤ}

/-- The next quotient is prescribed. This includes a final digit 1,
where the preceding Euclidean division has remainder equal to the divisor. -/
theorem step (h : Frame N g u v a b)
    (hc : 1 ≤ c) (hd : d ≤ v) (hu : u = d+c*v) :
    Frame N g v d b (a+c*b) := by
  have hb : b ≤ a+c*b := by
    have := Nat.mul_le_mul_right b hc
    omega
  refine ⟨h.pos.trans_le hb,hb,hd,?_,?_⟩
  · rw [h.det,hu]
    ring
  · obtain ⟨e,he,h1,h2⟩ := h.orient
    refine ⟨-e, by simpa using he, h2, ?_⟩
    have h3 := dvd_add h1 (dvd_mul_of_dvd_right h2 (c:ℤ))
    unfold dual at h1 h2 ⊢
    simp only [hu,Nat.cast_add,Nat.cast_mul] at h3 ⊢
    convert h3 using 1
    ring

def coord (u v a b : ℕ) (e : ℤ) (z : Point) : Point :=
  (e*(z.1*u-z.2*v),z.1*a+z.2*b)

theorem coord_dual (h1 : dual N g (e*u, a)) (h2 : dual N g (-e*v, b)) (z : Point) :
    dual N g (coord u v a b e z) := by
  have h3 := dvd_add (dvd_mul_of_dvd_right h1 z.1) (dvd_mul_of_dvd_right h2 z.2)
  unfold dual coord
  convert h3 using 1
  ring

theorem coord_inj (h : Frame N g u v a b) (hN : 0 < N) (he : e.natAbs = 1) :
    Function.Injective (coord u v a b e) := by
  have he0 : e ≠ 0 := by omega
  have hd : (N:ℤ) = (u:ℤ)*b+(v:ℤ)*a := by exact_mod_cast h.det
  have hd' : (N:ℤ) ≠ 0 := by omega
  rintro ⟨r,t⟩ ⟨r',t'⟩ hrt
  have hx := mul_left_cancel₀ he0 (show e*(r*u-t*v) = e*(r'*u-t'*v) from congrArg Prod.fst hrt)
  have hy : r*a+t*b = r'*a+t'*b := congrArg Prod.snd hrt
  apply Prod.ext
  · change r = r'
    apply mul_left_cancel₀ hd'
    rw [hd]
    linear_combination (b:ℤ)*hx + (v:ℤ)*hy
  · change t = t'
    apply mul_left_cancel₀ hd'
    rw [hd]
    linear_combination (u:ℤ)*hy - (a:ℤ)*hx

theorem coord_surj (h : Frame N g u v a b) (hN : 0 < N) (he : e.natAbs = 1)
    (h1 : dual N g (e*u, a)) (h2 : dual N g (-e*v, b))
    {z : Point} (hz : dual N g z) : z ∈ Set.range (coord u v a b e) := by
  have he' : e * e = 1 := by
    have : e = 1 ∨ e = -1 := by omega
    rcases this with h' | h' <;> rw [h'] <;> decide
  have hd : (N : ℤ) = (u : ℤ) * b + (v : ℤ) * a := by exact_mod_cast h.det
  have hd' : (N : ℤ) ≠ 0 := by omega
  have d1 : (N : ℤ) ∣ e*z.1*b + (v : ℤ)*z.2 := by
    have h' := dvd_mul_of_dvd_right (det_dvd hz h2) e
    convert h' using 1
    linear_combination -(v : ℤ)*z.2*he'
  have d2 : (N : ℤ) ∣ (u : ℤ)*z.2 - e*z.1*a := by
    have h' := dvd_mul_of_dvd_right (det_dvd h1 hz) e
    convert h' using 1
    linear_combination -(u : ℤ)*z.2*he'
  obtain ⟨r, hr⟩ := d1
  obtain ⟨t, ht⟩ := d2
  refine ⟨(r,t),Prod.ext ?_ ?_⟩
  · have hx : e * z.1 = r*u-t*v := by
      apply mul_left_cancel₀ hd'
      linear_combination (u:ℤ) * hr - (v:ℤ)*ht + e*z.1*hd
    change e*(r*u-t*v) = z.1
    rw [← hx,← mul_assoc,he',one_mul]
  · change r*a+t*b = z.2
    apply mul_left_cancel₀ hd'
    linear_combination -(a:ℤ)*hr - (b:ℤ)*ht - z.2*hd

/-- The scale cutoff is applied to the second coordinate only. -/
def above (N g : ℕ) (s : ℝ) (b : ℕ) (z : Point) : ℝ :=
  (N:ℝ)^s * mass N g s z * ramp ((z.2:ℝ)/b)

theorem above_bounds (N g : ℕ) (s : ℝ) (b : ℕ) (z : Point) :
    0 ≤ above N g s b z ∧ above N g s b z ≤ (N:ℝ)^s * mass N g s z := by
  have hp := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) s) (mass_nonneg N g s z)
  exact ⟨mul_nonneg hp (ramp_bounds _).1,mul_le_of_le_one_right hp (ramp_bounds _).2⟩

theorem mass_sum (N g : ℕ) (hs : 1 < s) : Summable (mass N g s) := by
  apply Summable.of_nonneg_of_le (mass_nonneg N g s) _ (QMC.Quadrature.mixed_summable hs)
  intro z
  simp only [mass, QMC.Quadrature.mixed, weight]
  split <;> first | exact le_rfl | positivity

theorem above_sum (N g : ℕ) (hs : 1 < s) (b : ℕ) : Summable (above N g s b) :=
  Summable.of_nonneg_of_le (fun z => (above_bounds N g s b z).1)
    (fun z => (above_bounds N g s b z).2) ((mass_sum N g hs).mul_left _)

theorem cast_abs (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem score_real {z : Point} (hx : 0 < z.1.natAbs) (hy : 0 < z.2.natAbs) :
    score N s z = ((N:ℝ) / (|(z.1:ℝ)| * |(z.2:ℝ)|))^s := by
  rw [score,height,max_eq_right hx,max_eq_right hy,Nat.cast_mul,cast_abs,cast_abs]


theorem tile_coord (h : Frame N g u v a b) (hv : 0 < v)
    (hc : 1 ≤ c) (hcu : c*v ≤ u)
    (he : e.natAbs = 1) (z : Point) (hz : dual N g (coord u v a b e z)) :
    tile s c ((u:ℝ)/v) ((a:ℝ)/b) z.1 z.2 =
      above N g s b (coord u v a b e z) - above N g s (a+c*b) (coord u v a b e z) := by
  let w := coord u v a b e z
  have hb := h.pos
  have hb' : 0 < (b:ℝ) := by positivity
  have hv' : 0 < (v:ℝ) := by positivity
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hc0 : 0 < (c:ℝ) := by linarith
  have hB : 1 ≤ (c:ℝ)+a/b := by linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) a) hb'.le]
  have hy : (z.1:ℝ)*(a/b)+z.2 = (w.2:ℝ)/b := by
    unfold w coord
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    field_simp
  have hy' : (w.2:ℝ)/b/(c+a/b) = (w.2:ℝ)/((↑(a+c*b:ℕ)):ℝ) := by
    push_cast
    field_simp
    ring
  have hx : |(z.1:ℝ)*(u/v)-z.2| = |(w.1:ℝ)| / v := by
    have he' : |(e:ℝ)| = 1 := by rw [← cast_abs,he]; norm_num
    unfold w coord
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, abs_mul, he', one_mul]
    conv_rhs => rhs; rw [← abs_of_pos hv']
    rw [← abs_div]
    congr 1
    field_simp
  have hU : (u:ℝ)/v + (a:ℝ)/b = (N:ℝ)/((v:ℝ)*b) := by
    rw [h.det]
    push_cast
    field_simp
  unfold tile
  dsimp only
  rw [hy,hy',hx,hU]
  change _ = above N g s b w - above N g s (a+c*b) w
  rw [above,above,← mul_sub,mul_comm]
  by_cases h0 : ramp ((w.2:ℝ)/b) - ramp ((w.2:ℝ)/(↑(a+c*b:ℕ):ℝ)) = 0
  · rw [h0,mul_zero,mul_zero]
  apply congrArg (fun x => x * (ramp ((w.2:ℝ)/b) - ramp ((w.2:ℝ)/(↑(a+c*b:ℕ):ℝ))))
  rw [← hy'] at h0
  have hi := interval hB h0
  have hwa : |(w.2:ℝ)/b| = |(w.2:ℝ)| / b := by rw [abs_div,abs_of_pos hb']
  have hy0 : 0 < w.2.natAbs := by
    have hl := hi.1
    rw [hwa,← cast_abs,lt_div_iff₀ hb'] at hl
    by_contra! h1
    rw [Nat.eq_zero_of_le_zero h1,Nat.cast_zero] at hl
    linarith
  have hne : w ≠ 0 := by intro heq; rw [heq] at hy0; simp at hy0
  have hy1 : w.2.natAbs < a+u/v*b := by
    have hu' : c ≤ u/v := (Nat.le_div_iff_mul_le hv).mpr hcu
    apply lt_of_lt_of_le _ (Nat.add_le_add_left (Nat.mul_le_mul_right b hu') a)
    have hl := hi.2
    rw [hwa,← cast_abs,div_lt_iff₀ hb',add_mul,div_mul_cancel₀ _ hb'.ne'] at hl
    exact_mod_cast (show (w.2.natAbs:ℝ) < a+(c:ℝ)*b by linarith)
  have hx1 := h.gap hv hz hne hy1
  have hx2 : 1 ≤ |(w.1:ℝ)| / v := by
    rw [← cast_abs,le_div_iff₀ hv',one_mul]
    exact_mod_cast hx1
  rw [mass,ite_eq_left (show dual N g w ∧ w ≠ 0 from ⟨hz,hne⟩),
    ← score_eq,score_real (hv.trans_le hx1) hy0, max_eq_right hx2, max_eq_right hi.1.le,
    hwa]
  congr 1
  rw [div_mul_div_comm,div_div_div_cancel_right₀ (by positivity)]


def cutoff (N g : ℕ) (s : ℝ) (b : ℕ) := ∑' z : Point, above N g s b z

/-- Exact identity for one digit, in the original unbounded lattice. -/
theorem block_sum (h : Frame N g u v a b) (hN : 0 < N) (hv : 0 < v)
    (hc : 1 ≤ c) (hcu : c*v ≤ u) (hs : 1 < s) :
    (∑' r : ℤ, ∑' t : ℤ, tile s c ((u:ℝ)/v) ((a:ℝ)/b) r t) =
      cutoff N g s b - cutoff N g s (a+c*b) := by
  obtain ⟨e,he,h1,h2⟩ := h.orient
  let A := coord u v a b e
  have hi : Function.Injective A := coord_inj h hN he
  let f := above N g s b - above N g s (a+c*b)
  have hsum : Summable f := (above_sum N g hs b).sub (above_sum N g hs (a+c*b))
  have hin : Function.support f ⊆ Set.range A := by
    intro z hz
    by_cases hd : dual N g z
    · exact coord_surj h hN he h1 h2 hd
    · exact (hz (by simp [f,above,mass,hd])).elim
  have heq := (hsum.comp_injective hi).tsum_prod
  change (∑' z, f (A z)) = ∑' r : ℤ, ∑' t : ℤ, f (A (r,t)) at heq
  rw [hi.tsum_eq hin] at heq
  calc
    _ = ∑' r : ℤ, ∑' t : ℤ, f (A (r,t)) :=
      tsum_congr fun r => tsum_congr fun t =>
        tile_coord h hv hc hcu he (r,t) (coord_dual h1 h2 _)
    _ = ∑' z, f z := heq.symm
    _ = _ := (above_sum N g hs b).tsum_sub (above_sum N g hs (a+c*b))

end QMC.Window
