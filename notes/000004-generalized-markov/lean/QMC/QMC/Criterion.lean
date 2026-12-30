module

public import QMC.Alternating
public import QMC.Branches

@[expose] public section

/-! # A necessary and sufficient criterion on arbitrary sequences of solutions -/
noncomputable section
namespace QMC.Markov
open Real Filter QMC.Star

/-- A sequence of sorted vertices with their genuine paths and generators.
No condition on continued-fraction digits or discrepancy is part of this structure. -/
structure Family (k : ℕ) where
  depth : ℕ → ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ
  N : ℕ → ℕ
  U : ℕ → ℤ
  W : ℕ → ℤ
  H : ℕ → ℤ
  g : ℕ → ℕ
  path : ∀ i, Path k (depth i) (x i) (y i) (N i) (U i) (W i) (H i)
  pos : ∀ i, 0 < g i
  lt : ∀ i, g i < N i
  gen : ∀ i, y i * g i ≡ x i [MOD N i]
  grow : Tendsto (fun i => (N i:ℝ)) atTop atTop

def logarithmic (N : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, f i ≤ K * log (N i)

def optimal (N : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ᶠ i in atTop, log (N i) / 1024 ≤ f i) ∧ logarithmic N f

/-- Equivalent to H² = O(log N), formulated for a genuine pointwise bound. -/
def small (N : ℕ → ℕ) (H : ℕ → ℤ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, |(H i:ℝ)| ≤ K * √(log (N i))

variable {k : ℕ} (p : Family k)

theorem Family.log_growth : Tendsto (fun i => log (p.N i)) atTop atTop :=
  tendsto_log_atTop.comp p.grow

theorem Family.lower (p : Family k) :
    ∀ᶠ i in atTop, log (p.N i) / 1024 ≤ raw (p.N i) (p.g i) := by
  exact (p.log_growth.eventually (eventually_ge_atTop 160)).mono (fun i h =>
    raw_lower (p.pos i) (p.lt i) ((p.path i).generator_coprime (p.gen i)).symm h)

theorem Family.reflection (p : Family k) (hk : 3 ≤ k) :
    optimal p.N (fun i => sym (p.N i) (p.g i)) := by
  have h (i : ℕ) := sym_order (p.pos i) (p.lt i) ((p.path i).generator_coprime (p.gen i)).symm
    ((p.path i).bounded_digits hk (p.lt i) (p.gen i))
  have hp := cap_pos (100*k)
  refine ⟨Eventually.of_forall fun i => (h i).1, 2*(cap (100*k)+3), by positivity, ?_⟩
  filter_upwards [p.log_growth.eventually (eventually_ge_atTop 1)] with i hl
  apply (h i).2.trans
  nlinarith

theorem Family.leading (p : Family k) (hk : 3 ≤ k) :
    ∀ᶠ i in atTop, |raw (p.N i) (p.g i) - (amplitude k (p.H i))^2| ≤
      (2 * remainderConst k) * log (p.N i) := by
  filter_upwards [p.log_growth.eventually (eventually_ge_atTop 1)] with i hl
  apply ((p.path i).star_estimate hk (p.pos i) (p.lt i) (p.gen i)).trans
  nlinarith [remainder_pos k]

theorem Family.classical_optimal (p : Family 3) :
    optimal p.N (fun i => raw (p.N i) (p.g i)) := by
  refine ⟨p.lower, 2 * remainderConst 3, mul_pos (by norm_num) (remainder_pos _), ?_⟩
  filter_upwards [p.leading (by norm_num)] with i hi
  simpa [amplitude] using (abs_le.mp hi).2

theorem Family.criterion (p : Family k) (hk : 4 ≤ k) :
    optimal p.N (fun i => raw (p.N i) (p.g i)) ↔ small p.N p.H := by
  have hp := remainder_pos k
  have hc : 0 < (k:ℝ)-3 := by
    have : (4:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk' : 3 ≤ k := by omega
  constructor
  · rintro ⟨_,K,hK,h⟩
    refine ⟨6 * √(K + 2 * remainderConst k) / ((k:ℝ)-3), by positivity, ?_⟩
    filter_upwards [h,p.leading hk'] with i h₁ h₂
    have hu : (amplitude k (p.H i))^2 ≤ (K + 2 * remainderConst k) * log (p.N i) := by
      linarith [(abs_le.mp h₂).1]
    have hz := sqrt_le_sqrt hu
    rw [sqrt_sq_eq_abs, sqrt_mul (by positivity),amplitude,abs_div,
      abs_mul,abs_of_pos hc,abs_of_pos (by norm_num : (0:ℝ)<6)] at hz
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  · rintro ⟨K,hK,h⟩
    refine ⟨p.lower, ((k:ℝ)-3)^2 * K^2 / 36 + 2 * remainderConst k, by positivity, ?_⟩
    filter_upwards [h,p.leading hk', p.log_growth.eventually (eventually_ge_atTop 0)] with i h₁ h₂ hl
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs, mul_pow, sq_sqrt hl] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ((k:ℝ)-3))
    rw [abs_le,amplitude] at h₂
    linarith

theorem Family.comparison (p : Family k) (hk : 3 ≤ k) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in atTop,
      let L := log (p.N i)
      let T := L + ((k:ℝ)-3)^2 * (p.H i:ℝ)^2
      T ≤ B * raw (p.N i) (p.g i) ∧ raw (p.N i) (p.g i) ≤ B * T := by
  let R := remainderConst k
  have hp : 0 < R := remainder_pos k
  refine ⟨1100 + 74000*R,by linarith,?_⟩
  filter_upwards [p.lower,p.leading hk,p.log_growth.eventually (eventually_ge_atTop 0)]
    with i hl hu h0
  dsimp only
  rw [abs_le,amplitude] at hu
  have hs := mul_nonneg (sq_nonneg ((k:ℝ)-3)) (sq_nonneg (p.H i:ℝ))
  have hu' := mul_le_mul_of_nonneg_left hl hp.le
  have hz := mul_nonneg hp.le h0
  have hz' := mul_nonneg hp.le hs
  change 0 ≤ log (p.N i) at h0
  change 0 ≤ R * log (p.N i) at hz
  unfold R at *
  constructor <;> linarith

end QMC.Markov
