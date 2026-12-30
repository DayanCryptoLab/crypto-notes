module

public import QMC.Grid
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Grid correlations by a finite difference calculation -/
namespace QMC.Star
open Finset QMC.Markov
noncomputable section

variable {n a c i j : ℕ}

def point (n a i : ℕ) : ℝ := ((a*i%n : ℕ) : ℝ) / n
def t (n a i : ℕ) := 1/2 - point n a i
def b (n a i : ℕ) := t n a i ^ 2 - 1/12
def e (i : ℕ) : ℝ := if i = 0 then 1/2 else 0
def opp (n i : ℕ) := n - i%n
def diff (n i j : ℕ) := i + opp n j
def P (n a c : ℕ) := ∑ i ∈ range n, b n a i * b n c i
def V (n g : ℕ) := (n:ℝ)*P n 1 g + 1/9

lemma point_mem (hn : 0 < n) (a i : ℕ) : point n a i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by unfold point; positivity, ?_⟩
  exact (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast (Nat.mod_lt (a*i) hn).le)

@[simp] theorem b_zero (n a : ℕ) : b n a 0 = 1/6 := by
  norm_num [b,t,point]
@[simp] theorem t_zero (n a : ℕ) : t n a 0 = 1/2 := by
  norm_num [t,point]
theorem t_congr (a : ℕ) (h : i ≡ j [MOD n]) : t n a i = t n a j := by
  simp only [t,point, show a*i%n=a*j%n from h.mul_left a]
theorem b_congr (a : ℕ) (h : i ≡ j [MOD n]) : b n a i = b n a j := by
  rw [b,b,t_congr a h]
@[simp] theorem t_mod (n a i : ℕ) : t n a (i%n) = t n a i := t_congr a (Nat.mod_mod _ _)
@[simp] theorem b_mod (n a i : ℕ) : b n a (i%n) = b n a i := b_congr a (Nat.mod_mod _ _)

theorem opp_add (hn : 0<n) (i : ℕ) : n ∣ i + opp n i := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← Nat.add_mod_mod]
  simp [opp, Nat.add_sub_of_le (Nat.mod_lt i hn).le]

theorem opp_coprime (hn : 0<n) (ha : n.Coprime a) : n.Coprime (opp n a) := by
  exact Nat.coprime_iff_gcd_eq_one.mpr (by
    have hc := Nat.gcd_dvd_left n (opp n a)
    have hd := Nat.gcd_dvd_right n (opp n a)
    have hu := dvd_trans hc (opp_add hn a)
    have he : n.gcd (opp n a) ∣ a := by simpa using Nat.dvd_sub hu hd
    exact (ha.of_dvd_right he).symm.eq_one_of_dvd hc)

theorem t_saw (ha : n.Coprime a) (hi : i < n) :
    t n a i = e i - saw n (a*i) := by
  have h : a*i%n = 0 ↔ i = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ha.dvd_mul_left]
    exact ⟨fun h => by simpa [Nat.mod_eq_of_lt hi] using Nat.mod_eq_zero_of_dvd h,
      by simp +contextual⟩
  unfold t point saw e
  simp only [h]
  split
  next he => simp [he]
  next => ring

theorem b_saw (ha : n.Coprime a) (hi : i < n) :
    b n a i = saw n (a*i)*saw n (a*i) + e i / 2 - 1/12 := by
  rw [b,t_saw ha hi]
  by_cases hi' : i=0
  · simp [hi', e]; ring
  · simp [e,hi']; ring

theorem t_neg (hn : 0 < n) (ha : n.Coprime a) (hi : i<n) :
    t n (opp n a) i = 2 * e i - t n a i := by
  have hd : n ∣ a*i + opp n a*i := by rw [← add_mul]; exact dvd_mul_of_dvd_left (opp_add hn a) _
  rw [t_saw (opp_coprime hn ha) hi,t_saw ha hi,saw_neg hn hd]
  ring

theorem b_neg (hn : 0 < n) (ha : n.Coprime a) (i : ℕ) :
    b n (opp n a) i = b n a i := by
  have hd : n ∣ a*(i%n) + opp n a*(i%n) := by
    rw [← add_mul]; exact dvd_mul_of_dvd_left (opp_add hn a) _
  rw [← b_mod n (opp n a) i, ← b_mod n a i, b_saw ha (Nat.mod_lt i hn),
      b_saw (opp_coprime hn ha) (Nat.mod_lt i hn),saw_neg hn hd, neg_mul_neg]

theorem sum_e (hn : 0<n) : (∑ i ∈ range n, e i) = 1/2 := by
  simp [e,hn]
theorem sum_e_mul (hn : 0<n) (f : ℕ → ℝ) : (∑ i ∈ range n, e i * f i) = f 0 / 2 := by
  simp [e, ite_mul, hn]
  ring

theorem sum_t (hn : 0<n) (ha : n.Coprime a) : (∑ i ∈ range n, t n a i) = 1/2 := by
  rw [sum_congr (s₂ := range n) rfl (fun i hi => t_saw ha (mem_range.mp hi)),
    sum_sub_distrib,sum_e hn,saw_mean_mul hn ha,sub_zero]

theorem sum_quot {ι : Type*} (f : ι → ℝ) (d : ℝ) (r : Finset ι) :
    (∑ i ∈ r, f i) / d = ∑ i ∈ r, f i / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem sum_b (hn : 0<n) (ha : n.Coprime a) : (∑ i ∈ range n, b n a i) = 1/(6*n) := by
  have p := permute_grid hn ha 0 (fun i => saw n i * saw n i)
  simp only [zero_add,saw_mod,saw_square hn] at p
  rw [sum_congr (s₂ := range n) rfl (fun i hi => b_saw ha (mem_range.mp hi)),
    sum_sub_distrib,sum_add_distrib,p, ← sum_quot, sum_e hn, sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem sum_tt (hn : 0<n) (ha : n.Coprime a) (hc : n.Coprime c) :
    (∑ i ∈ range n, t n a i * t n c i) = dedekind n a c + 1/4 := by
  have h (i : ℕ) (hi : i ∈ range n) :
      t n a i * t n c i = saw n (a*i)*saw n (c*i)+e i/2 := by
    rw [t_saw ha (mem_range.mp hi),t_saw hc (mem_range.mp hi)]
    by_cases h0 : i=0
    · simp [h0,e]; ring
    · simp [e,h0]
  rw [sum_congr rfl h,sum_add_distrib,← sum_quot,sum_e hn,dedekind]
  ring

theorem mul_opp (hn : 0<n) (a i : ℕ) : a * opp n i ≡ opp n a * i [MOD n] := by
  apply Nat.ModEq.add_left_cancel' (a*i)
  rw [← mul_add, ← add_mul]
  exact Nat.ModEq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (opp_add hn i) a))
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (opp_add hn a) i)).symm

theorem t_opp (hn : 0<n) (a i : ℕ) : t n a (opp n i) = t n (opp n a) i := by
  unfold t point
  rw [show a * opp n i % n = opp n a * i % n from mul_opp hn a i]
theorem b_opp (hn : 0<n) (ha : n.Coprime a) (i : ℕ) : b n a (opp n i) = b n a i := by
  rw [← b_neg hn ha i,b,b,t_opp hn]

lemma neg_perm (hn : 0 < n) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f ((opp n i)%n) = ∑ i ∈ range n, f i := by
  rw [← permute_grid hn (opp_coprime hn (Nat.coprime_one_right n)) 0 f]
  refine sum_congr rfl ?_
  intro i _
  have h := mul_opp hn 1 i
  rw [one_mul] at h
  rw [zero_add, show opp n i % n = opp n 1 * i % n from h]

theorem sum_tb (hn : 0<n) (ha : n.Coprime a) (hc : n.Coprime c) :
    (∑ i ∈ range n, t n a i * b n c i) = 1/12 := by
  have h := neg_perm hn (fun i => t n a i * b n c i)
  simp only [t_mod, b_mod, t_opp hn, b_opp hn hc] at h
  rw [sum_congr (s₂ := range n) rfl (fun i hi =>
    congrArg (· * b n c i) (t_neg hn ha (mem_range.mp hi)))] at h
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,sum_e_mul hn,b_zero] at h
  linarith

theorem shift (hn : 0<n) (j : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, f ((j+i)%n)) = ∑ i ∈ range n, f i := by
  simpa only [one_mul] using permute_grid hn (Nat.coprime_one_right n) j f

/-- If the interval wraps around the circle then the difference of t-values
jumps by one. Its square is affine in the difference on both pieces. -/
lemma wrap (hn : 0<n) (a i j : ℕ) :
    t n a (i+j) - t n a j = -point n a i ∨
    t n a (i+j) - t n a j = 1 - point n a i := by
  unfold t point
  rw [Nat.mul_add, Nat.add_mod]
  by_cases h : a*i%n + a*j%n < n
  · left; rw [Nat.mod_eq_of_lt h, Nat.cast_add]; ring
  · right
    have hi := Nat.mod_lt (a*i) hn
    have hj := Nat.mod_lt (a*j) hn
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.cast_sub (by omega), Nat.cast_add]
    field_simp
    ring

theorem corr (hn : 0<n) (ha : n.Coprime a) (i : ℕ) :
    (∑ j ∈ range n, t n a (i+j) * t n a j) = (n:ℝ) * b n a i / 2 + 1/(6*n) := by
  have h (j : ℕ) : t n a (i+j) * t n a j =
      (b n a (i+j) + b n a j + b n a i)/2 -
      t n a i * (t n a (i+j) - t n a j) := by
    rcases wrap hn a i j with h|h <;>
      unfold b <;> unfold t at * <;> rw [show 1/2 - point n a (i+j) =
      1/2 - point n a j + _ from sub_eq_iff_eq_add'.mp h] <;> ring
  have hs := shift hn i (t n a)
  have hb := shift hn i (b n a)
  simp only [t_mod,b_mod] at hs hb
  simp_rw [h]
  rw [sum_sub_distrib, ← sum_quot, sum_add_distrib, sum_add_distrib,
      sum_const,card_range,nsmul_eq_mul, ← mul_sum,sum_sub_distrib,hs,hb,sum_b hn ha]
  ring

end
end QMC.Star
