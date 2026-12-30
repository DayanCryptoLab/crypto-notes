module

public import QMC.Kernel

@[expose] public section

/-! # A common finite expansion for plain and reflected rules -/
namespace QMC.Star
open Finset QMC.Markov
noncomputable section

def gram (u : ℕ → ℝ) (B : ℕ → ℕ → ℝ) (i j : ℕ) :=
  u i * u j + B i j / 2

def mu (u v : ℕ → ℝ) (i : ℕ) := (u i - v i) / 2

def model (n : ℕ) (x z y w : ℕ → ℝ) (B C : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    pair (mu x z i) (mu x z j) (gram x B i j)
         (mu y w i) (mu y w j) (gram y C i j)

def bd (n a : ℕ) (i j : ℕ) := b n a (diff n i j)

def refl (n a : ℕ) (i j : ℕ) := (bd n a i j + b n a (i+j)) / 2

variable {n g a : ℕ}

structure Marginal (n : ℕ) (x z : ℕ → ℝ) (B : ℕ → ℕ → ℝ) : Prop where
  sx : ∑ i ∈ range n, x i = 1/2
  sz : ∑ i ∈ range n, z i = 1/(6*n)
  symm : ∀ i j, B i j = B j i
  row : ∀ i, ∑ j ∈ range n, B i j = 1/(6*n)

theorem ordinary (hn : 0 < n) (ha : n.Coprime a) :
    Marginal n (t n a) (b n a) (bd n a) := by
  refine ⟨sum_t hn ha,sum_b hn ha,b_symm hn a,fun i => ?_⟩
  exact (sum_congr rfl fun j _ => b_symm hn a i j).trans (b_diff_sum hn ha i)

theorem reflected (hn : 0 < n) (ha : n.Coprime a) :
    Marginal n e (b n a) (refl n a) := by
  have m := ordinary hn ha
  refine ⟨sum_e hn, m.sz, fun i j => ?_, fun i => ?_⟩
  · unfold refl; rw [m.symm, add_comm i j]
  · have h := shift hn i (b n a)
    simp only [b_mod, m.sz] at h
    unfold refl
    rw [← sum_quot, sum_add_distrib, m.row, h]
    ring

variable {x y z w : ℕ → ℝ} {B C : ℕ → ℕ → ℝ}

theorem Marginal.row_gram (m : Marginal n x z B) (i : ℕ) :
    ∑ j ∈ range n, gram x B i j = x i / 2 + 1/(12*n) := by
  unfold gram
  rw [sum_add_distrib, ← mul_sum, m.sx, ← sum_quot, m.row]
  ring

theorem Marginal.total_gram (m : Marginal n x z B) (hn : 0<n) :
    (∑ i ∈ range n, ∑ j ∈ range n, gram x B i j) = 1/3 := by
  simp_rw [m.row_gram]
  rw [sum_add_distrib, ← sum_quot, m.sx, sum_const, card_range, nsmul_eq_mul]
  field_simp; ring

theorem Marginal.total_mu (m : Marginal n x z B) :
    ∑ i ∈ range n, mu x z i = (1/2 - 1/(6*n)) / 2 := by
  unfold mu; rw [← sum_quot, sum_sub_distrib,m.sx,m.sz]

theorem Marginal.mixed (m : Marginal n x z B) (d : Marginal n y w C)
    (hyz : (∑ i ∈ range n, z i * y i) = 1/12) :
    (∑ i ∈ range n, ∑ j ∈ range n, (mu x z i + mu x z j) * gram y C i j) =
       (∑ i ∈ range n, x i*y i)/2 - 1/24 + (1/2 - 1/(6*n))/(12*n) := by
  have sw : (∑ i ∈ range n, ∑ j ∈ range n, mu x z j * gram y C i j) =
      ∑ i ∈ range n, ∑ j ∈ range n, mu x z i * gram y C i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [gram,gram, d.symm, mul_comm (y j) (y i)]
  have alg (i : ℕ) :
      mu x z i * (y i / 2 + 1/(12*n)) =
      (x i*y i - z i*y i)/4 + mu x z i * (1/(12*n)) := by unfold mu; ring
  simp_rw [add_mul,sum_add_distrib]
  rw [sw]
  simp_rw [← mul_sum,d.row_gram,alg,sum_add_distrib,← sum_quot,sum_sub_distrib,hyz,
    ← sum_mul,m.total_mu]
  ring

theorem Marginal.product (m : Marginal n x z B) (d : Marginal n y w C) :
    (∑ i ∈ range n, ∑ j ∈ range n, mu x z i * mu y w j) =
      ((1/2 - 1/(6*n)) / 2)^2 := by
  simp_rw [← mul_sum, d.total_mu, ← sum_mul, m.total_mu]
  ring

theorem tensor_product (n : ℕ) (x y : ℕ → ℝ) (B C : ℕ → ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range n, gram x B i j * gram y C i j) =
      (∑ i ∈ range n, x i*y i)^2 +
      (∑ i ∈ range n, ∑ j ∈ range n, B i j * (y i*y j))/2 +
      (∑ i ∈ range n, ∑ j ∈ range n, C i j * (x i*x j))/2 +
      (∑ i ∈ range n, ∑ j ∈ range n, B i j * C i j)/4 := by
  have h (i j : ℕ) :
      gram x B i j * gram y C i j =
      (x i*y i)*(x j*y j) + B i j * (y i*y j)/2 +
      C i j * (x i*x j)/2 + B i j*C i j/4 := by unfold gram; ring
  simp_rw [h,sum_add_distrib,← sum_quot,← mul_sum,← sum_mul,sq]

set_option maxHeartbeats 800000 in
theorem expansion (hn : 0<n) (m : Marginal n x z B) (d : Marginal n y w C)
    (hyz : (∑ i ∈ range n, z i * y i) = 1/12)
    (hxw : (∑ i ∈ range n, w i * x i) = 1/12) :
    model n x z y w B C =
      ((∑ i ∈ range n, x i*y i) + 1/2)^2 + 1/72 - 1/(72*(n:ℝ)^2) +
      (∑ i ∈ range n, ∑ j ∈ range n, B i j * (y i*y j))/2 +
      (∑ i ∈ range n, ∑ j ∈ range n, C i j * (x i*x j))/2 +
      (∑ i ∈ range n, ∑ j ∈ range n, B i j * C i j)/4 := by
  have comm : (∑ i ∈ range n, ∑ j ∈ range n, mu x z j * mu y w i) =
      ∑ i ∈ range n, ∑ j ∈ range n, mu x z i * mu y w j := sum_comm
  have sy : (∑ i ∈ range n, y i * x i) = ∑ i ∈ range n, x i * y i :=
    sum_congr rfl fun i _ => mul_comm _ _
  unfold model pair
  simp only [sum_add_distrib, ← sum_quot]
  rw [comm,m.product d,m.mixed d hyz,d.mixed m hxw,sy,m.total_gram hn,d.total_gram hn,
    tensor_product]
  ring

theorem lattice_model (hn : 0<n) (hg : n.Coprime g) :
    model n (t n 1) (b n 1) (t n g) (b n g) (bd n 1) (bd n g) =
      3/4 * V n g + (s g n + 3/4)^2 - 5/72 + 1/(72*(n:ℝ)^2) := by
  have h1 := Nat.coprime_one_right n
  have eq (a c : ℕ) (ha : n.Coprime a) (hc : n.Coprime c) :
      (∑ i ∈ range n, b n a i * t n c i) = 1/12 := by
    exact (sum_congr rfl fun i _ => mul_comm _ _).trans (sum_tb hn hc ha)
  have hp : P n g 1 = P n 1 g := sum_congr rfl fun i _ => mul_comm _ _
  rw [expansion hn (ordinary hn h1) (ordinary hn hg) (eq _ _ h1 hg) (eq _ _ hg h1)]
  unfold bd
  rw [sum_tt hn h1 hg,corr_b hn hg h1,corr_b hn h1 hg,b_pair hn,hp,V,s]
  ring

end
end QMC.Star
