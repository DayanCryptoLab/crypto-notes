module

public import QMC.Dedekind
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite sawtooth identities

The distribution identity and the correlation over a common period are
proved directly by reindexing integers; no Fourier convergence is used.
-/

namespace QMC.Markov

open Finset

variable {n m x y z a b g : ℕ}

/-- Split a complete system of residues into grids of arithmetic progressions. -/
theorem split_grid (x y : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (x*y), f j = ∑ r ∈ range x, ∑ i ∈ range y, f (r+x*i) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ (fun i => f (_ + x*i)) y]
    rw [sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun r _ => congrArg f (Nat.add_comm _ _))

/-- Reindex a full period by any invertible affine change of variable. -/
theorem permute_grid (hn : 0 < n) (hc : Nat.Coprime n a) (b : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f ((b + a*i)%n) = ∑ j ∈ range n, f j := by
  let p : ℕ → ℕ := fun i => (b+a*i)%n
  have h : Set.InjOn p ↑(range n) := by
    intro i hi j hj h
    exact (Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel' b h)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have he : (range n).image p = range n := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨r,_,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (Nat.mod_lt _ hn)
    · exact (card_image_iff.mpr h).ge
  exact (sum_image (f := f) h).symm.trans (by rw [he])

theorem saw_congr {i j : ℕ} (h : i ≡ j [MOD n]) : saw n i = saw n j := by
  unfold Nat.ModEq at h
  unfold saw
  rw [h]

@[simp] theorem saw_mod (n i : ℕ) : saw n (i%n) = saw n i :=
  saw_congr (Nat.mod_mod i n)

@[simp] theorem saw_zero (n : ℕ) : saw n 0 = 0 := by simp [saw]

@[simp] theorem saw_one (i : ℕ) : saw 1 i = 0 := by simp [saw,Nat.mod_one]

theorem saw_period (n i j : ℕ) : saw n (i+n*j) = saw n i :=
  saw_congr (Nat.add_mul_mod_self_left i n j)

theorem saw_scale (hc : 0 < m) (n r : ℕ) : saw (m*n) (m*r) = saw n r := by
  unfold saw
  rw [Nat.mul_mod_mul_left]
  simp only [Nat.mul_eq_zero, Nat.ne_of_gt hc, false_or, Nat.cast_mul]
  split
  · rfl
  · rw [mul_div_mul_left _ _ (by positivity : (m:ℝ) ≠ 0)]

theorem saw_neg (hn : 0 < n) (h : n ∣ a+b) : saw n b = -saw n a := by
  have ha := Nat.mod_lt a hn
  have hb := Nat.mod_lt b hn
  have hw : a%n+b%n = 0 ∨ a%n+b%n = n := by
    have he := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod] at he
    by_cases hle : n ≤ a%n+b%n
    · rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)] at he
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at he
      omega
  unfold saw
  split
  · split
    · simp
    · omega
  · split
    · omega
    · have he : ((a%n:ℕ):ℝ) + ((b%n:ℕ):ℝ) = n := by exact_mod_cast (by omega : a%n+b%n=n)
      field_simp
      linarith

theorem dedekind_swap (n a b : ℕ) : dedekind n a b = dedekind n b a := by
  unfold dedekind
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem dedekind_neg (hn : 0 < n) (h : n ∣ a+b) (x : ℕ) :
    dedekind n x b = -dedekind n x a := by
  unfold dedekind
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have h' : n ∣ a*i+b*i := by rw [← add_mul]; exact dvd_mul_of_dvd_left h i
  rw [saw_neg hn h', mul_neg]

theorem dedekind_eq_s (hn : 0 < n) (hc : Nat.Coprime n a) (hg : a*g ≡ b [MOD n]) :
    dedekind n a b = s g n := by
  simp only [s, dedekind, one_mul]
  rw [← permute_grid hn hc 0 (fun i => saw n i * saw n (g*i))]
  apply sum_congr rfl
  intro i _
  simp only [zero_add, saw_mod]
  have h : g*(a*i%n) ≡ b*i [MOD n] := by
    apply Nat.ModEq.trans (Nat.ModEq.mul_left g (show a*i%n ≡ a*i [MOD n] from Nat.mod_mod _ _))
    rw [← mul_assoc, mul_comm g a]
    exact hg.mul_right _
  rw [saw_congr h]

private theorem lin_sum (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem sq_sum (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)^2) = (n:ℝ)*(n-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem saw_basic {j : ℕ} (hj : j < n) :
    saw n j = (j:ℝ)/n - 1/2 + if j = 0 then 1/2 else 0 := by
  unfold saw
  rw [Nat.mod_eq_of_lt hj]
  split
  · subst j; simp
  · simp

private theorem sum_div (f : ℕ → ℝ) (d : ℝ) (t : Finset ℕ) :
    (∑ i ∈ t, f i) / d = ∑ i ∈ t, f i / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem saw_mean (hn : 0 < n) : (∑ i ∈ range n, saw n i) = 0 := by
  rw [sum_congr (s₂ := range n) rfl (fun i hi => saw_basic (mem_range.mp hi)),
    sum_add_distrib, sum_sub_distrib, ← sum_div, lin_sum, sum_const, card_range, nsmul_eq_mul,
    sum_ite_eq', ite_eq_left (mem_range.mpr hn)]
  field_simp
  ring

theorem saw_mean_mul (hn : 0 < n) (hc : Nat.Coprime n a) :
    (∑ i ∈ range n, saw n (a*i)) = 0 := by
  have h := permute_grid hn hc 0 (saw n)
  simpa only [zero_add,saw_mod,saw_mean hn] using h

theorem saw_square (hn : 0 < n) :
    (∑ i ∈ range n, saw n i * saw n i) = ((n:ℝ)-1)*(n-2)/(12*n) := by
  have h (i : ℕ) (hi : i ∈ range n) :
      saw n i * saw n i =
      (i:ℝ)^2 / (n:ℝ)^2 - (i:ℝ)/n + 1/4 - if i = 0 then 1/4 else 0 := by
    rw [saw_basic (mem_range.mp hi)]
    split
    · subst i; norm_num
    · ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div,
    lin_sum, sq_sum, sum_const, card_range, nsmul_eq_mul, sum_ite_eq', ite_eq_left (mem_range.mpr hn)]
  field_simp
  ring


/-- Raabe distribution for the periodic first Bernoulli function. -/
theorem saw_dist (hx : 0 < x) (hy : 0 < y) {r : ℕ} (hr : r < x) :
    ∑ i ∈ range y, saw (x*y) (r+x*i) = saw x r := by
  have h (i : ℕ) (hi : i ∈ range y) :
      saw (x*y) (r+x*i) = ((r:ℝ)+x*i)/(x*y : ℝ) - 1/2 +
      if i = 0 then (if r = 0 then 1/2 else 0) else 0 := by
    have hlt : r + x*i < x*y := by
      have ht := Nat.mul_le_mul_left x (show i+1 ≤ y from mem_range.mp hi)
      rw [Nat.mul_succ] at ht
      omega
    rw [saw_basic hlt, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    by_cases hi' : i=0
    · simp [hi']
    · have hne : r+x*i ≠ 0 := by
        have := Nat.mul_pos hx (Nat.pos_of_ne_zero hi')
        omega
      rw [ite_eq_right hi', ite_eq_right hne]
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_add_distrib,
    ← mul_sum, lin_sum, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, sum_ite_eq',
    ite_eq_left (mem_range.mpr hy), saw_basic hr]
  congr 1
  field_simp
  ring

/-- Distribution on a possibly shifted residue grid, with coprime stride. -/
theorem saw_stride (hx : 0 < x) (hy : 0 < y) (hc : Nat.Coprime y z) (r : ℕ) :
    ∑ i ∈ range y, saw (x*y) (r+x*z*i) = saw x r := by
  have h := permute_grid hy hc (r/x) (fun i => saw (x*y) (r%x + x*i))
  rw [saw_dist hx hy (Nat.mod_lt _ hx), saw_mod] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  apply saw_congr
  have h' : x*((r/x+z*i)%y) ≡ x*(r/x+z*i) [MOD x*y] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  have h'' := h'.add_left (r%x)
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, ← Nat.mul_assoc] at h''
  exact h''.symm

theorem saw_mean_repeated (hn : 0 < n) (m : ℕ) :
    ∑ i ∈ range (n*m), saw n i = 0 := by
  rw [split_grid]
  simp only [saw_period, sum_const, card_range, nsmul_eq_mul, ← mul_sum, saw_mean hn, mul_zero]

/-- Orthogonality on two grids with common factor x, by reducing each
arithmetic progression first along the z coordinate, then the y coordinate. -/
theorem saw_cross (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hc : Nat.Coprime y z) :
    (∑ j ∈ range (x*y*z), saw (x*y) j * saw (x*z) j) =
      ((x:ℝ)-1)*(x-2)/(12*x) := by
  rw [split_grid (x*y) z]
  simp only [saw_period, ← mul_sum, saw_stride hx hz hc.symm]
  rw [split_grid x y]
  simp only [saw_period x, ← sum_mul]
  rw [← saw_square hx]
  apply sum_congr rfl
  intro i hi
  rw [saw_dist hx hy (mem_range.mp hi)]

/-- A sum restricted to jumps at integral multiples of x. -/
theorem jumps (hx : 0 < x) (y : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (x*y), (if j%x = 0 then 1 else 0 : ℝ) * f j) =
    ∑ i ∈ range y, f (x*i) := by
  rw [split_grid, sum_comm]
  apply sum_congr rfl
  intro i _
  have he : (∑ r ∈ range x, (if (r+x*i)%x = 0 then 1 else 0 : ℝ) * f (r+x*i)) =
      ∑ r ∈ range x, if r = 0 then f (r+x*i) else 0 := by
    apply sum_congr rfl
    intro r hr
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hr)]
    split <;> simp
  rw [he, sum_ite_eq', ite_eq_left (mem_range.mpr hx), zero_add]

end QMC.Markov

