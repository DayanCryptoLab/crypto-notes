module

public import QMC.Analytic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Finite continued fractions, signed reversal and repeated blocks

The digit list `w` does not include the leading zero.
`p w` and `q w` are read off the second column of the matrix product.
All arithmetic identities hold before restricting to positive digits.
-/

open Matrix Filter Topology
namespace QMC.CF

def digit (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, a]

def mat : List ℤ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | a :: w => digit a * mat w

def p (w : List ℤ) := mat w 0 1
def q (w : List ℤ) := mat w 1 1

def Good (w : List ℤ) := ∀ a ∈ w, (1 : ℤ) ≤ a

variable {u v w : List ℤ} {a c : ℤ}

@[simp] theorem p_nil : p [] = 0 := by simp [p,mat]
@[simp] theorem q_nil : q [] = 1 := by simp [q,mat]

theorem mat_append (u v : List ℤ) : mat (u ++ v) = mat u * mat v := by
  induction u with
  | nil => simp [mat]
  | cons a u ih => simp only [List.cons_append, mat, ih, Matrix.mul_assoc]

theorem single (a : ℤ) : mat [a] = digit a := by simp [mat]

theorem prepend (a : ℤ) (w : List ℤ) :
    p (a :: w) = q w ∧ q (a :: w) = p w + a * q w := by
  simp [p,q,mat,digit,Matrix.mul_apply,Fin.sum_univ_two]

theorem append_step (w : List ℤ) (a : ℤ) :
    mat (w ++ [a]) 0 0 = p w ∧ mat (w ++ [a]) 1 0 = q w ∧
    p (w ++ [a]) = mat w 0 0 + a * p w ∧ q (w ++ [a]) = mat w 1 0 + a * q w := by
  simp [p,q,mat_append,single,digit,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem det (w : List ℤ) : (mat w).det = (-1 : ℤ)^w.length := by
  induction w with
  | nil => simp [mat]
  | cons a w ih =>
    rw [mat, Matrix.det_mul, ih, digit, Matrix.det_fin_two_of, List.length_cons, pow_succ]
    ring

theorem cassini (w : List ℤ) :
    mat w 0 0 * q w - p w * mat w 1 0 = (-1 : ℤ)^w.length := by
  simpa only [p,q,Matrix.det_fin_two] using det w

theorem mat_reverse (w : List ℤ) : mat w.reverse = (mat w)ᵀ := by
  induction w with
  | nil => simp [mat]
  | cons a w ih =>
    rw [List.reverse_cons, mat_append, single, ih, mat, Matrix.transpose_mul]
    have h : (digit a)ᵀ = digit a := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h]

theorem q_reverse (w : List ℤ) : q w.reverse = q w := by
  simp [q,mat_reverse]

theorem p_reverse (w : List ℤ) : p w.reverse = mat w 1 0 := by
  simp [p,mat_reverse]

theorem Good.tail (h : Good (a :: w)) : Good w :=
  fun _ h' => h _ (List.mem_cons_of_mem _ h')

theorem Good.reverse (h : Good w) : Good w.reverse :=
  fun _ h' => h _ (List.mem_reverse.mp h')

theorem Good.append (hu : Good u) (hv : Good v) : Good (u ++ v) := by
  intro b hb
  rcases List.mem_append.mp hb with hu' | hv'
  · exact hu _ hu'
  · exact hv _ hv'

theorem Good.cons (hw : Good w) (ha : 1 ≤ a) : Good (a :: w) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact hw b hb

theorem bounds (hw : Good w) : 0 ≤ p w ∧ p w ≤ q w ∧ 0 < q w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨hp,_,hq⟩ := ih hw.tail
    rw [(prepend _ _).1,(prepend _ _).2]
    have ha := hw a List.mem_cons_self
    have := mul_le_mul_of_nonneg_right ha hq.le
    omega

theorem q_pos (hw : Good w) : 0 < q w := (bounds hw).2.2

theorem q_growth (hw : Good w) : (w.length : ℤ) ≤ q w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hp := ih hw.tail
    have ha := hw a List.mem_cons_self
    have := mul_le_mul_of_nonneg_right ha (q_pos hw.tail).le
    rw [(prepend _ _).2]
    cases w with
    | nil => simp_all
    | cons b v =>
      have hp' : 0 < p (b :: v) := by rw [(prepend _ _).1]; exact q_pos hw.tail.tail
      simp only [List.length_cons] at hp ⊢
      omega

/-- Evaluation as a finite continued fraction with leading digit zero. -/
noncomputable def value : List ℤ → ℝ
  | [] => 0
  | b :: v => 1 / ((b : ℝ) + value v)

theorem value_eq (hw : Good w) : value w = (p w : ℝ) / q w := by
  induction w with
  | nil => simp [value]
  | cons b v ih =>
    have hq : 0 < (q v : ℝ) := by exact_mod_cast q_pos hw.tail
    rw [value,ih hw.tail,(prepend _ _).1,(prepend _ _).2]
    push_cast
    conv_lhs => rw [← mul_div_cancel_right₀ (b : ℝ) hq.ne', ← add_div, div_div_eq_mul_div]
    rw [one_mul, add_comm ((b : ℝ) * (q v : ℝ))]

/-- The reversed numerator is a signed inverse. -/
def eps (w : List ℤ) : ℤ := -(-1 : ℤ)^w.length

theorem eps_sq (w : List ℤ) : (eps w)^2 = 1 := by
  unfold eps
  rw [neg_sq, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem eps_abs (w : List ℤ) : |eps w| = 1 := by
  simp [eps, abs_pow]

theorem signed_inverse (w : List ℤ) :
    p w * p w.reverse = q w * mat w 0 0 + eps w := by
  rw [p_reverse]
  unfold eps
  linear_combination -cassini w

theorem modular_inverse (w : List ℤ) : q w ∣ p w * (eps w * p w.reverse) - 1 := by
  refine ⟨eps w * mat w 0 0, ?_⟩
  linear_combination eps w * signed_inverse w + eps_sq w

theorem coprime (w : List ℤ) : IsCoprime (p w) (q w) := by
  obtain ⟨m,hm⟩ := modular_inverse w
  refine ⟨eps w * p w.reverse, -m, ?_⟩
  linear_combination hm

section Duality
open QMC.Analytic

variable {N g t s : ℤ}

/-- Signed coordinate interchange. -/
def exchange (s : ℤ) (hs : s^2 = 1) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun h := (s * h.2, h.1)
  invFun h := (h.2, s * h.1)
  left_inv := by
    rintro ⟨x,y⟩
    simp [← mul_assoc, ← sq, hs]
  right_inv := by
    rintro ⟨x,y⟩
    simp [← mul_assoc, ← sq, hs]

theorem freq_exchange (hs : s^2 = 1) (hgt : N ∣ g*t-s) (h : ℤ × ℤ) :
    freq N t (exchange s hs h) ↔ freq N g h := by
  rcases h with ⟨x,y⟩
  obtain ⟨m,hm⟩ := hgt
  have hs' : s ≠ 0 := by intro hz; simp [hz] at hs
  change ((s*y ≠ 0 ∨ x ≠ 0) ∧ N ∣ s*y+t*x) ↔ ((x ≠ 0 ∨ y ≠ 0) ∧ N ∣ x+g*y)
  have hn : (s*y ≠ 0 ∨ x ≠ 0) ↔ (x ≠ 0 ∨ y ≠ 0) := by simp [hs', or_comm]
  rw [hn]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨s*(g*z-m*x), ?_⟩
    linear_combination s*g*hz - s*x*hm - (x+g*y)*hs
  · rintro ⟨z,hz⟩
    refine ⟨t*z-m*y, ?_⟩
    linear_combination t*hz - y*hm

theorem freq_transpose (hinv : N ∣ g*t-1) (x y : ℤ) :
    freq N t (y,x) ↔ freq N g (x,y) := by
  simpa [exchange] using freq_exchange (s := 1) (by norm_num) hinv (x,y)

theorem freq_reverse (w : List ℤ) (x y : ℤ) :
    freq (q w.reverse) (p w.reverse) (eps w*y,x) ↔ freq (q w) (p w) (x,y) := by
  rw [q_reverse]
  exact freq_exchange (eps_sq w) ⟨mat w 0 0, by rw [signed_inverse]; ring⟩ (x,y)

noncomputable def weighted (N g : ℤ) (W : ℕ → ℕ → ℝ) (h : ℤ × ℤ) : ℝ :=
  if freq N g h then W h.1.natAbs h.2.natAbs else 0

theorem weighted_exchange (hs : s^2 = 1) (hgt : N ∣ g*t-s)
    (W : ℕ → ℕ → ℝ) (h : ℤ × ℤ) :
    weighted N t (Function.swap W) (exchange s hs h) = weighted N g W h := by
  have hs' : s.natAbs = 1 := by
    have h' : s = 1 ∨ s = -1 := by
      exact sq_eq_one_iff.mp hs
    rcases h' with rfl | rfl <;> rfl
  unfold weighted
  rw [if_congr (freq_exchange hs hgt h) rfl rfl]
  simp [Function.swap,exchange,Int.natAbs_mul,hs']

theorem weighted_summable_iff (hs : s^2 = 1) (hgt : N ∣ g*t-s)
    (W : ℕ → ℕ → ℝ) :
    Summable (weighted N t (Function.swap W)) ↔ Summable (weighted N g W) := by
  rw [← (exchange s hs).summable_iff]
  simp only [Function.comp_def, weighted_exchange hs hgt]

theorem weighted_tsum (hs : s^2 = 1) (hgt : N ∣ g*t-s) (W : ℕ → ℕ → ℝ) :
    ∑' h, weighted N t (Function.swap W) h = ∑' h, weighted N g W h := by
  rw [← (exchange s hs).tsum_eq]
  exact tsum_congr (weighted_exchange hs hgt W)

theorem reversal_tsum (w : List ℤ) (W : ℕ → ℕ → ℝ) :
    ∑' h, weighted (q w.reverse) (p w.reverse) (Function.swap W) h =
      ∑' h, weighted (q w) (p w) W h := by
  rw [q_reverse]
  exact weighted_tsum (eps_sq w) ⟨mat w 0 0, by rw [signed_inverse]; ring⟩ W

theorem energy_reverse (w : List ℤ) (ω : ℝ) :
    energy (q w.reverse) (p w.reverse) ω = energy (q w) (p w) ω := by
  have h := reversal_tsum w (fun i j => ω ^ (i+j))
  have hs : Function.swap (fun i j : ℕ => ω ^ (i+j)) = (fun i j : ℕ => ω ^ (i+j)) := by
    funext i j
    exact congrArg (fun m : ℕ => ω ^ m) (Nat.add_comm _ _)
  rw [hs] at h
  exact h

end Duality

section Blocks
open QMC.Analytic

/-- The digit word A,c,A repeats A in the same order. -/
def block (w : List ℤ) (c : ℤ) := w ++ (c :: w)
def coeff (w : List ℤ) (c : ℤ) := p w + c * q w + mat w 1 0

theorem q_block (w : List ℤ) (c : ℤ) :
    q (block w c) = q w * coeff w c := by
  rw [block,q,mat_append,Matrix.mul_apply,Fin.sum_univ_two]
  change mat w 1 0 * p (c :: w) + q w * q (c :: w) = q w * coeff w c
  rw [(prepend _ _).1,(prepend _ _).2,coeff]
  ring

theorem p_block (w : List ℤ) (c : ℤ) :
    p (block w c) = p w * coeff w c - eps w := by
  have hc := cassini w
  rw [block,p,mat_append,Matrix.mul_apply,Fin.sum_univ_two]
  change mat w 0 0 * p (c :: w) + p w * q (c :: w) = p w * coeff w c - eps w
  rw [(prepend _ _).1,(prepend _ _).2,coeff,eps]
  linear_combination hc

theorem block_identity (w : List ℤ) (c : ℤ) :
    q w + p (block w c) * (eps w * q w) = q (block w c) * (eps w * p w) := by
  rw [q_block,p_block]
  linear_combination -q w * eps_sq w

theorem block_frequency (hw : Good w) (c : ℤ) :
    freq (q (block w c)) (p (block w c)) (q w,eps w * q w) :=
  ⟨Or.inl (q_pos hw).ne', eps w*p w, block_identity w c⟩

theorem diagonal_length (hw : Good w) :
    (len (q w,eps w * q w) : ℤ) = 2*q w := by
  simp only [len, Nat.cast_add,Int.natCast_natAbs,abs_mul,eps_abs,one_mul,
    abs_of_pos (q_pos hw),two_mul]

theorem q_block_lower (hw : Good w) (c : ℤ) : c * (q w)^2 ≤ q (block w c) := by
  have hp := (bounds hw).1
  have ht := (bounds hw.reverse).1
  rw [p_reverse] at ht
  rw [q_block]
  unfold coeff
  nlinarith [mul_nonneg (q_pos hw).le (add_nonneg hp ht)]

theorem exists_shortest {N g : ℤ} (hN : 0 < N) : ∃ M : ℕ, shortest N g M := by
  classical
  have hex : ∃ m : ℕ, ∃ h, freq N g h ∧ len h = m :=
    ⟨len (N,0), (N,0), ⟨Or.inl hN.ne',by simp⟩,rfl⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun h hh => Nat.find_min' hex ⟨h,hh,rfl⟩⟩

theorem block_normalized (hw : Good w) (hc : 1 ≤ c) :
    (q w : ℝ) / √(q (block w c) : ℝ) ≤ 1 / √(c : ℝ) := by
  have hN : 0 < (q (block w c) : ℝ) := by
    exact_mod_cast q_pos (hw.append (hw.cons hc))
  have hc' : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hq : 0 < (q w : ℝ) := by exact_mod_cast q_pos hw
  have hb : (c : ℝ) * (q w : ℝ)^2 ≤ (q (block w c) : ℝ) := by
    exact_mod_cast q_block_lower hw c
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  have := Real.sqrt_le_sqrt hb
  rwa [Real.sqrt_mul hc'.le,Real.sqrt_sq hq.le] at this

theorem block_rate (hw : Good w) (hc : 1 ≤ c) {ω : ℝ} (hω : 0 < ω) (hω' : ω < 1) :
    rate (q (block w c)) (p (block w c)) ω ≤ (q w : ℝ) / √(q (block w c) : ℝ) := by
  have hN : 0 < q (block w c) := q_pos (hw.append (hw.cons hc))
  obtain ⟨M,hM⟩ := exists_shortest (g := p (block w c)) hN
  have hl : (M : ℝ) ≤ 2 * (q w : ℝ) := by
    have hl' : (M : ℤ) ≤ 2 * q w := by
      rw [← diagonal_length hw]
      exact_mod_cast hM.2 _ (block_frequency hw c)
    exact_mod_cast hl'
  refine (rate_bound hN hω hω' hM).2.trans ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), ← mul_div_right_comm, mul_comm _ (2 : ℝ)]
  exact div_le_div_of_nonneg_right hl (Real.sqrt_nonneg _)

end Blocks

section Periodic

/-- Concatenation of n copies of a word. -/
def copies (w : List ℤ) (n : ℕ) := (List.replicate n w).flatten

/-- The first m letters of the periodic expansion with nonempty period w. -/
def periodic (w : List ℤ) (m : ℕ) := (copies w (m+1)).take m

theorem copies_add (w : List ℤ) (r s : ℕ) :
    copies w (r+s) = copies w r ++ copies w s := by
  simp only [copies,List.replicate_add,List.flatten_append]

theorem copies_succ (w : List ℤ) (r : ℕ) :
    copies w (r+1) = copies w r ++ w := by
  rw [copies_add]
  simp [copies]

theorem copies_length (w : List ℤ) (r : ℕ) :
    (copies w r).length = r * w.length := by
  induction r with
  | zero => simp [copies]
  | succ r ih => rw [copies_succ,List.length_append,ih,Nat.succ_mul]

theorem copies_reverse (w : List ℤ) (r : ℕ) :
    (copies w r).reverse = copies w.reverse r := by
  simp [copies,List.reverse_flatten]

theorem Good.copies_good (hw : Good w) (r : ℕ) : Good (copies w r) := by
  induction r with
  | zero => simp [Good,copies]
  | succ r ih =>
    rw [copies_succ]
    exact ih.append hw

theorem Good.periodic_good (hw : Good w) (m : ℕ) : Good (periodic w m) :=
  fun _ h => hw.copies_good (m+1) _ (List.mem_of_mem_take h)

theorem periodic_length (hw : 0 < w.length) (m : ℕ) :
    (periodic w m).length = m := by
  rw [periodic,List.length_take,copies_length,min_eq_left]
  exact Nat.le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_right _ hw)

theorem periodic_take {r m : ℕ} (hr : r ≤ m+1) (hm : m ≤ r*w.length) :
    periodic w m = (copies w r).take m := by
  have hx := Nat.add_sub_of_le hr
  unfold periodic
  conv_lhs => rw [← hx, copies_add]
  rw [List.take_append_of_le_length (by rw [copies_length]; exact hm)]

theorem periodic_whole (hw : 0 < w.length) (r : ℕ) :
    periodic w (r*w.length) = copies w r := by
  rw [periodic_take (r := r) (Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ hw)) le_rfl,
    List.take_of_length_le (copies_length _ _).le]

theorem periodic_reverse (hw : 0 < w.length) (r : ℕ) :
    periodic w.reverse (r*w.length) = (periodic w (r*w.length)).reverse := by
  rw [periodic_whole hw, copies_reverse]
  have hw' : 0 < w.reverse.length := by simpa
  simpa using periodic_whole hw' r

/-- Delete the final digit of j+1 periods. -/
def firstHalf (w : List ℤ) (c : ℤ) (j : ℕ) := copies (w ++ [c]) j ++ w

theorem firstHalf_length (w : List ℤ) (c : ℤ) (j : ℕ) :
    (firstHalf w c j).length + 1 = (j+1)*(w.length+1) := by
  simp [firstHalf,copies_length]
  ring

theorem firstHalf_append (w : List ℤ) (c : ℤ) (j : ℕ) :
    copies (w ++ [c]) (j+1) = firstHalf w c j ++ [c] := by
  rw [copies_succ, firstHalf, List.append_assoc]

theorem firstHalf_periodic (w : List ℤ) (c : ℤ) (j : ℕ) :
    periodic (w ++ [c]) ((j+1)*(w.length+1)-1) = firstHalf w c j := by
  have hx := firstHalf_length w c j
  have hy := Nat.le_mul_of_pos_right (j+1) (by omega : 0 < w.length+1)
  rw [periodic_take (r := j+1) (by omega) (by simp),firstHalf_append]
  apply List.take_left'
  omega

/-- For every period length p, the indices 2(j+1)p-1 yield A,c,A.
Here c is the final digit in the period. -/
theorem periodic_block (w : List ℤ) (c : ℤ) (j : ℕ) :
    periodic (w ++ [c]) (2*(j+1)*(w.length+1)-1) = block (firstHalf w c j) c := by
  have hx := firstHalf_length w c j
  have hy := Nat.le_mul_of_pos_right (2*(j+1)) (by omega : 0 < w.length+1)
  rw [periodic_take (r := 2*(j+1)) (by omega) (by simp),
    two_mul, copies_add,firstHalf_append]
  have hrep : (firstHalf w c j ++ [c]) ++ (firstHalf w c j ++ [c]) =
      block (firstHalf w c j) c ++ [c] := by simp [block]
  rw [hrep]
  apply List.take_left'
  simp only [block,List.length_append,List.length_cons]
  rw [add_mul]
  omega

theorem Good.firstHalf_good (hw : Good w) (hc : 1 ≤ c) (j : ℕ) : Good (firstHalf w c j) :=
  ((hw.append ((show Good [] by simp [Good]).cons hc)).copies_good j).append hw

end Periodic

section Density
open QMC.Analytic

/-- The guaranteed indices below X. Other indices may also have a diagonal. -/
def indices (p X : ℕ) := (Finset.range X).filter (fun n => 2*p ∣ n+1)

theorem count_indices {r : ℕ} (hr : 0 < r) (X : ℕ) :
    (indices r X).card = X / (2*r) := by
  let d := 2*r
  have hd : 0 < d := by unfold d; omega
  let step : ℕ → ℕ := fun j => d*(j+1)-1
  have hinj : Function.Injective step := by
    intro j k hjk
    have hj := Nat.mul_pos hd (Nat.succ_pos j)
    have hk := Nat.mul_pos hd (Nat.succ_pos k)
    change d*(j+1)-1 = d*(k+1)-1 at hjk
    have h := congrArg (fun n : ℕ => n+1) hjk
    simp only [Nat.sub_add_cancel hj,Nat.sub_add_cancel hk] at h
    exact Nat.succ.inj (Nat.mul_left_cancel hd h)
  have heq : indices r X = (Finset.range (X/d)).image step := by
    ext n
    simp only [indices,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
    change (n < X ∧ d ∣ n+1) ↔ ∃ j, j < X/d ∧ step j = n
    constructor
    · rintro ⟨hn,j,hj⟩
      cases j with
      | zero => simp at hj
      | succ j =>
        refine ⟨j,(Nat.le_div_iff_mul_le hd).mpr ?_,?_⟩
        · rw [Nat.mul_comm, ← hj]
          omega
        · dsimp [step]
          omega
    · rintro ⟨j,hj,rfl⟩
      have hp := Nat.mul_pos hd (Nat.succ_pos j)
      have hle : (j+1)*d ≤ X := (Nat.le_div_iff_mul_le hd).mp hj
      rw [Nat.mul_comm] at hle
      change d*(j+1)-1 < X ∧ d ∣ d*(j+1)-1+1
      have hx : d*(j+1)-1+1 = d*(j+1) := Nat.sub_add_cancel hp
      exact ⟨Nat.lt_of_succ_le (hx.le.trans hle), j+1, hx⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem density_indices {r : ℕ} (hr : 0 < r) :
    Tendsto (fun X => ((indices r X).card : ℝ) / X) atTop (𝓝 (1 / (2 * (r : ℝ)))) := by
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hlo := hz.const_sub (1 / (2 * (r : ℝ)))
  rw [sub_zero] at hlo
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hd : 0 < 2*r := by omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with X hX
    have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
    have hx : (X : ℝ) < (2*r : ℝ)*((↑(X/(2*r)) : ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ X hd
    rw [count_indices hr]
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with X hX
    have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
    have hx : (↑(X/(2*r)) : ℝ)*(2*r : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self X (2*r)
    rw [count_indices hr]
    field_simp
    linarith

theorem periodic_witness (hw : Good w) (hc : 1 ≤ c) {m : ℕ}
    (hm : 2*(w.length+1) ∣ m+1) :
    let v := periodic (w ++ [c]) m
    let b := periodic (w ++ [c]) (m/2)
    freq (q v) (p v) (q b, eps b*q b) ∧ c*(q b)^2 ≤ q v := by
  obtain ⟨j,hj⟩ := hm
  cases j with
  | zero => simp at hj
  | succ j =>
    have hj' : m+1 = 2*((j+1)*(w.length+1)) := by rw [hj]; ring
    have hm : m = 2*(j+1)*(w.length+1)-1 := by rw [mul_assoc]; omega
    have hk : m/2 = (j+1)*(w.length+1)-1 := by omega
    dsimp only
    rw [hk,hm,periodic_block,firstHalf_periodic]
    exact ⟨block_frequency (hw.firstHalf_good hc j) c,q_block_lower (hw.firstHalf_good hc j) c⟩

/-- A uniform lower bound avoids any convention on the supremum of
an empty subset of the reals when taking the lower limit. -/
theorem rate_lower {N g : ℤ} (hn : 0 < N) {ω : ℝ} (hω : 0 < ω) (hω' : ω < 1) :
    -((|Real.log (factor ω)| + 2) / (-Real.log ω)) ≤ rate N g ω := by
  obtain ⟨m,hm⟩ := exists_shortest (g := g) hn
  have hθ := neg_pos.mpr (Real.log_neg hω hω')
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast (show (1:ℤ) ≤ N by omega)
  have hs := Real.one_le_sqrt.mpr hn'
  have hp : 0 < √(N : ℝ) := by linarith
  have hln := Real.log_le_sub_one_of_pos hp
  rw [Real.log_sqrt (by linarith)] at hln
  have h1 : Real.log (factor ω) / √(N : ℝ) ≤ |Real.log (factor ω)| := by
    rw [div_le_iff₀ hp]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs)
  have h2 : Real.log N / √(N : ℝ) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have h3 := div_le_div_of_nonneg_right (add_le_add h1 h2) hθ.le
  have h4 : 0 ≤ (m : ℝ) / √(N : ℝ) / 2 := by positivity
  exact le_trans (by linarith) (rate_bound hn hω hω' hm).1

theorem periodic_rate_bound (hw : Good w) (hc : 1 ≤ c) {ω : ℝ} (hω : 0 < ω) (hω' : ω < 1) :
    liminf (fun m => let B := periodic (w ++ [c]) m; rate (q B) (p B) ω) atTop ≤
    1 / √(c : ℝ) := by
  have hg : Good (w ++ [c]) := hw.append ((show Good [] by simp [Good]).cons hc)
  refine liminf_le_of_frequently_le ?_
    ⟨-((|Real.log (factor ω)| + 2) / (-Real.log ω)), eventually_map.mpr
      (Eventually.of_forall (fun m => rate_lower (q_pos (hg.periodic_good m)) hω hω'))⟩
  apply frequently_atTop.mpr
  intro j
  have hm := Nat.le_mul_of_pos_right (2*(j+1)) (by omega : 0 < w.length+1)
  refine ⟨2*(j+1)*(w.length+1)-1,by omega,?_⟩
  dsimp only
  rw [periodic_block]
  exact (block_rate (hw.firstHalf_good hc j) hc hω hω').trans
    (block_normalized (hw.firstHalf_good hc j) hc)

/-- Whole periods suffice to equate two existing limits of any statistic
invariant under finite reversal. No assertion of existence is needed here. -/
theorem limits_agree {F : List ℤ → ℝ} (hF : ∀ v, F v.reverse = F v)
    (hw : 0 < w.length) {L R : ℝ}
    (hl : Tendsto (fun m => F (periodic w m)) atTop (𝓝 L))
    (hr : Tendsto (fun m => F (periodic w.reverse m)) atTop (𝓝 R)) : L = R := by
  have ht : Tendsto (fun j => j*w.length) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => Nat.le_mul_of_pos_right j hw) tendsto_id
  exact tendsto_nhds_unique (hl.comp ht)
    ((hr.comp ht).congr (fun j => by simp only [Function.comp_apply, periodic_reverse hw, hF]))

end Density

end QMC.CF
