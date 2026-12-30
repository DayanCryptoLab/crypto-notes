module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Analytic Korobov error: a summable envelope and a uniform logarithmic estimate
We sum over the whole integer plane. The congruence and deletion of zero are
tested explicitly. The geometric majorant is valid for every modulus. -/
noncomputable section
namespace QMC.Analytic
open Filter Real Topology

def freq (N g : ℤ) (h : ℤ × ℤ) : Prop :=
  (h.1 ≠ 0 ∨ h.2 ≠ 0) ∧ N ∣ h.1 + g * h.2

instance (N g : ℤ) (h : ℤ × ℤ) : Decidable (freq N g h) := by
  unfold freq
  infer_instance

def len (h : ℤ × ℤ) : ℕ := h.1.natAbs + h.2.natAbs

def shortest (N g : ℤ) (M : ℕ) : Prop :=
  (∃ h, freq N g h ∧ len h = M) ∧ ∀ h, freq N g h → M ≤ len h

def term (N g : ℤ) (q : ℝ) (h : ℤ × ℤ) : ℝ :=
  if freq N g h then q ^ len h else 0

def energy (N g : ℤ) (q : ℝ) : ℝ := ∑' h, term N g q h

def error (N g : ℤ) (q : ℝ) : ℝ := √(energy N g q)

def rate (N g : ℤ) (q : ℝ) : ℝ :=
  -log (error N g q) / (-log q * √(N : ℝ))

variable {q : ℝ} {M : ℕ} {N g : ℤ}

lemma term_nn (hq : 0 < q) (h : ℤ × ℤ) : 0 ≤ term N g q h := by
  unfold term
  split <;> positivity

private def tail (q : ℝ) (M : ℕ) (z : ℤ) := q ^ (z.natAbs - M)

private theorem tail_sum (hq : 0 < q) (hq' : q < 1) (M : ℕ) :
    HasSum (tail q M) (2 * ((1-q)⁻¹ + M) - 1) := by
  have h : HasSum (fun n : ℕ => q ^ (n - M)) ((1-q)⁻¹ + M) := by
    have part : (∑ i ∈ Finset.range M, q ^ (i - M)) = (M : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (by
        intro i hi
        rw [Nat.sub_eq_zero_of_le (Finset.mem_range.mp hi).le, pow_zero])]
      simp
    have hs : HasSum (fun n : ℕ => q ^ ((n+M) - M)) ((1-q)⁻¹) := by
      simpa using hasSum_geometric_of_lt_one hq.le hq'
    simpa only [part] using (hasSum_nat_add_iff (f := fun n => q ^ (n - M)) M).mp hs
  have h₁ : HasSum (fun n : ℕ => tail q M n) ((1-q)⁻¹ + M) := by simpa [tail] using h
  have h₂ : HasSum (fun n : ℕ => tail q M (-n : ℤ)) ((1-q)⁻¹ + M) := by simpa [tail] using h
  simpa [tail, two_mul] using HasSum.of_nat_of_neg (f := tail q M) h₁ h₂

private lemma major (hq : 0 < q) (hq' : q < 1)
    (lo : ∀ h, freq N g h → M ≤ len h) (h : ℤ × ℤ) :
    term N g q h ≤ q ^ M * (tail q M h.1 * tail q M h.2) := by
  unfold term tail
  split
  next hh =>
    rw [← pow_add, ← pow_add]
    apply pow_le_pow_of_le_one hq.le hq'.le
    have := lo h hh
    unfold len at *
    omega
  next => positivity

theorem analytic_sum (hq : 0 < q) (hq' : q < 1)
    (lo : ∀ h, freq N g h → M ≤ len h) :
    Summable (term N g q) ∧ energy N g q ≤ q^M * (2 * ((1-q)⁻¹ + M) - 1)^2 := by
  have a := tail_sum hq hq' M
  have b : 0 ≤ tail q M := fun i => pow_nonneg hq.le _
  have c := a.summable.mul_of_nonneg a.summable b b
  have u := c.mul_left (q ^ M)
  have v := Summable.of_nonneg_of_le (term_nn hq) (major hq hq' lo) u
  refine ⟨v, (v.tsum_le_tsum (major hq hq' lo) u).trans_eq ?_⟩
  rw [tsum_mul_left, ← a.summable.tsum_mul_tsum a.summable c, a.tsum_eq, sq]

theorem lower (hq : 0 < q) (hq' : q < 1) (hM : shortest N g M) :
    2 * q^M ≤ energy N g q := by
  obtain ⟨⟨⟨x,y⟩, hh, hl⟩, lo⟩ := hM
  have hn : freq N g (-x,-y) := by
    simp only [freq] at hh ⊢
    exact ⟨by simpa using hh.1, by rw [mul_neg, ← neg_add]; exact dvd_neg.mpr hh.2⟩
  have hd : (x,y) ≠ (-x,-y) := by
    simp only [ne_eq, Prod.mk.injEq]
    simp only [freq] at hh
    omega
  have ls : len (-x,-y) = M := by simpa [len] using hl
  have h := (analytic_sum hq hq' lo).1.sum_le_tsum {(x,y),(-x,-y)}
    (fun i _ => term_nn hq i)
  rw [Finset.sum_pair hd] at h
  simpa only [term, ite_eq_left hh, ite_eq_left hn, hl, ls, two_mul, energy] using h

theorem len_le (hn : 0 < N) (hM : shortest N g M) : (M : ℝ) ≤ (N : ℝ) := by
  have h := hM.2 (N,0) ⟨Or.inl hn.ne', by simp⟩
  have h' : M ≤ N.natAbs := by simpa [len] using h
  have h'' : (M : ℤ) ≤ N := by omega
  exact_mod_cast h''

def factor (q : ℝ) := 2 * ((1-q)⁻¹ + 1)

theorem log_bound (hn : 0 < N) (hq : 0 < q) (hq' : q < 1) (hM : shortest N g M) :
    (-log q) * M / 2 - (log (factor q) + log N) ≤ -log (error N g q) ∧
    -log (error N g q) ≤ (-log q) * M / 2 := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h2 : 0 < (N : ℝ) := by linarith
  have h3 : 0 < (1-q)⁻¹ := by positivity
  have h4 : 0 < factor q := by unfold factor; positivity
  have lb : q^M ≤ energy N g q := by
    linarith [lower hq hq' hM, pow_pos hq M]
  have pos := lt_of_lt_of_le (pow_pos hq M) lb
  have hu : energy N g q ≤ q^M * (factor q * N)^2 := by
    apply (analytic_sum hq hq' hM.2).2.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
    apply sq_le_sq'
    · unfold factor
      nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, one_le_inv₀ (by linarith : 0 < 1-q) |>.mpr (by linarith : 1-q ≤ 1), (Nat.cast_nonneg (α := ℝ) M)]
    · unfold factor
      nlinarith [len_le hn hM, mul_le_mul_of_nonneg_left h1 h3.le]
  have l := log_le_log (pow_pos hq _) lb
  have u := log_le_log pos hu
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul h4.ne' h2.ne'] at u
  rw [log_pow] at l
  rw [error, log_sqrt pos.le]
  constructor <;> push_cast at * <;> linarith


/-- Uniform normalized comparison; the available short vector (N,0)
controls the prefactor without any Diophantine condition. -/
theorem rate_bound (hn : 0 < N) (hq : 0 < q) (hq' : q < 1) (hM : shortest N g M) :
    (M : ℝ) / √(N : ℝ) / 2 -
      ((log (factor q) / √(N : ℝ) + log N / √(N : ℝ)) / (-log q)) ≤ rate N g q ∧
    rate N g q ≤ (M : ℝ) / √(N : ℝ) / 2 := by
  obtain ⟨lo, hi⟩ := log_bound hn hq hq' hM
  have h1 : 0 < -log q := neg_pos.mpr (log_neg hq hq')
  have h2 : 0 < √(N : ℝ) := by positivity
  have h := mul_pos h1 h2
  unfold rate
  constructor
  · apply (le_div_iff₀ h).mpr
    refine le_trans (le_of_eq ?_) lo
    have hne : log q ≠ 0 := (log_neg hq hq').ne
    field_simp
    ring
  · apply (div_le_iff₀ h).mpr
    refine le_trans hi (le_of_eq ?_)
    field_simp

/-- Along any subsequence having a limit for the length divided by √N,
the normalized negative logarithm of the actual error has half that limit. -/
theorem rate_limit {D G : ℕ → ℤ} {m : ℕ → ℕ} {L : ℝ}
    (hq : 0 < q) (hq' : q < 1)
    (hd : Tendsto (fun k => (D k : ℝ)) atTop atTop)
    (hm : ∀ᶠ k in atTop, shortest (D k) (G k) (m k))
    (hl : Tendsto (fun k => (m k : ℝ) / √(D k : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun k => rate (D k) (G k) q) atTop (𝓝 (L/2)) := by
  have hlog : Tendsto (fun k => log (D k) / √(D k : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp hd
  have hc := (Real.tendsto_sqrt_atTop.comp hd).const_div_atTop (log (factor q))
  have h0 := (hc.add hlog).div_const (-log q)
  have hhalf := hl.div_const 2
  have hlow := hhalf.sub h0
  simp only [Function.comp_def, zero_add, zero_div, sub_zero] at hlow
  have hb := (hm.and (hd.eventually (eventually_gt_atTop 0))).mono
    (fun k h => rate_bound (by exact_mod_cast h.2 : 0 < D k) hq hq' h.1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhalf
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end QMC.Analytic
