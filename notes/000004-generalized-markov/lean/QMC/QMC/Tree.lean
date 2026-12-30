module

public import QMC.Star
public import QMC.PeriodicIntegral
public import QMC.Separation
public import QMC.Drift
public import QMC.PeriodicDigits
public import QMC.PeriodicBridge

@[expose] public section

/-! # Discrepancy on the entire generalized Markov tree
The uniform estimates here start with the defining integrals. Their only
hypotheses are arithmetic. No Diophantine approximation theorem is assumed.
-/
noncomputable section
namespace QMC.Star
open Real QMC.Markov QMC.Periodic

variable {n g M : ℕ}

theorem V_eq_periodic (n g : ℕ) : V n g = Periodic.V n g := by
  simp [V,P,b,t,point,Periodic.V,bern]

def cap (M : ℕ) : ℝ :=
  4 * Z 2 * (1 + Z 2 + ((M:ℝ)+2)^2 * (1 + 1/log (3/2))) + 1

theorem cap_pos (M : ℕ) : 0 < cap M := by
  have hz := Z_nonneg (s := 2)
  have hl := Real.log_pos (show (1:ℝ)<3/2 by norm_num)
  unfold cap
  positivity

theorem V_bounds (hg : 0 < g) (hgn : g < n) (hc : n.Coprime g)
    (hM : ∀ c ∈ digits n g, c ≤ M) :
    log n / 512 ≤ V n g ∧ V n g ≤ cap M * (1 + log n) := by
  rw [V_eq_periodic]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := log_nonneg hn
  have hz := Z_nonneg (s := 2)
  have hu := V_upper hg hgn hc hM
  rw [rpow_two] at hu
  refine ⟨V_lower hg hgn hc, hu.trans ?_⟩
  have hq := Real.log_pos (show (1:ℝ)<3/2 by norm_num)
  unfold cap
  have hh : 0 ≤ 4 * Z 2 * ((1+Z 2) * log n + ((M:ℝ)+2)^2 * (log n + 1/log (3/2))) :=
    by positivity
  simp only [div_eq_mul_inv] at hh ⊢; linarith only [hh, hl]

theorem sym_order (hg : 0 < g) (hgn : g < n) (hc : n.Coprime g)
    (hM : ∀ c ∈ digits n g, c ≤ M) :
    log n / 1024 ≤ sym n g ∧ sym n g ≤ (cap M + 3)*(1 + log n) := by
  have hn := hg.trans hgn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 ≤ (n:ℝ)^2 := by nlinarith
  obtain ⟨hl,hu⟩ := V_bounds hg hgn hc hM
  rw [sym_eq hn hc]
  have ha : 0 ≤ 1/(24*(n:ℝ)^2) := by positivity
  have hb : 1/(24*(n:ℝ)^2) ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd : 1/(8*(n:ℝ)^2) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : 0 ≤ 1/(8*(n:ℝ)^2) := by positivity
  have hv := log_nonneg hn'
  split <;> constructor <;> linarith

/-- The lower bound only needs coprimality. -/
theorem raw_lower (hg : 0 < g) (hgn : g < n) (hc : n.Coprime g)
    (hl : 160 ≤ log n) : log n / 1024 ≤ raw n g := by
  rw [raw_eq (hg.trans hgn) hc, V_eq_periodic]
  linarith [V_lower hg hgn hc, sq_nonneg (s g n + 3/4),
    show 0 ≤ 1/(72*(n:ℝ)^2) by positivity]

end QMC.Star
namespace QMC.Markov
open Real QMC.Star

variable {k t x y z g : ℕ} {A B C : ℤ}

theorem Path.bounded_digits (p : Path k t x y z A B C) (hk : 3 ≤ k)
    (hgz : g < z) (h : y*g ≡ x [MOD z]) :
    ∀ c ∈ Periodic.digits z g, c ≤ 100*k :=
  Periodic.digits_bound hk hgz (fun hu hv hu' hv' h' => p.separation hk h hu hv hu' hv' h')

theorem Path.score_bound (p : Path k t x y z A B C) (hk : 3 ≤ k) :
    |(C:ℝ)| ≤ log (z:ℝ) / log 2 := by
  have hpow : 2^t ≤ z := (Nat.pow_le_pow_left (show 2 ≤ k-1 by omega) t).trans (p.height hk)
  have h2 := log_le_log (by positivity : (0:ℝ)<2^t) (by exact_mod_cast hpow : (2:ℝ)^t ≤ z)
  rw [log_pow] at h2
  have hu : |(C:ℝ)| ≤ (t:ℝ) := by exact_mod_cast p.count.2.2
  exact hu.trans ((le_div_iff₀ (log_pos (by norm_num))).mpr h2)

def amplitude (k : ℕ) (C : ℤ) := ((k:ℝ)-3)*C/6
def remainderConst (k : ℕ) : ℝ :=
  cap (100*k) + 1 + (k:ℝ)^2 * (1 + 2/log 2)

theorem remainder_pos (k : ℕ) : 0 < remainderConst k := by
  have := cap_pos (100*k)
  have := log_pos (show (1:ℝ)<2 by norm_num)
  unfold remainderConst
  positivity

theorem Path.shift_square (p : Path k t x y z A B C) (hk : 3 ≤ k)
    (hg : y*g ≡ x [MOD z]) :
    |(s g z + 3/4)^2 - (amplitude k C)^2| ≤
      (k:ℝ)^2 * (1 + 2/log 2) * (1 + log z) := by
  have hkr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h2 := log_pos (show (1:ℝ)<2 by norm_num)
  have hu := p.score_bound hk
  have h0 : 0 ≤ log (z:ℝ) := by
    obtain ⟨hx,hxy,hyz,_⟩ := p.sorted hk
    exact log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hc : |amplitude k C| ≤ (k:ℝ)*(log z / log 2) := by
    rw [amplitude, abs_div, abs_mul,abs_of_nonneg (sub_nonneg.mpr hkr), abs_of_pos (by norm_num : (0:ℝ)<6)]
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) k), abs_nonneg (C:ℝ)]
  have he : |s g z + 3/4 - amplitude k C| ≤ k := by
    have hb := p.drift hk hg
    rw [abs_le] at hb ⊢
    unfold amplitude
    constructor <;> linarith
  have hr : |s g z + 3/4 + amplitude k C| ≤ k + 2*((k:ℝ)*(log z / log 2)) := by
    rw [abs_le] at hc he ⊢
    constructor <;> linarith
  rw [sq_sub_sq, mul_comm, abs_mul]
  refine (mul_le_mul he hr (abs_nonneg _) (by positivity)).trans ?_
  have hp : 0 ≤ (k:ℝ)^2 * (log z + 2/log 2) := by positivity
  simp only [div_eq_mul_inv] at hp ⊢; linarith only [hp]

/-- Quantitative main term for every path, with a uniform O_k(1+log z)
remainder evaluated at the actual squared discrepancy integral. -/
theorem Path.star_estimate (p : Path k t x y z A B C) (hk : 3 ≤ k)
    (hg : 0 < g) (hgz : g < z) (h : y*g ≡ x [MOD z]) :
    |raw z g - (amplitude k C)^2| ≤ remainderConst k * (1+log z) := by
  have hcop := (p.generator_coprime h).symm
  have hz := hg.trans hgz
  have hn : (1:ℝ) ≤ z := by exact_mod_cast hz
  have ht : 1 ≤ (z:ℝ)^2 := by nlinarith
  obtain ⟨hl,hu⟩ := V_bounds hg hgz hcop (p.bounded_digits hk hgz h)
  have hp := p.shift_square hk h
  have hx : 1/(72*(z:ℝ)^2) ≤ 1/72 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [raw_eq hz hcop,abs_le]
  rw [abs_le] at hp
  unfold remainderConst
  constructor <;> linarith [log_nonneg hn, show (0:ℝ) ≤ 1/(72*(z:ℝ)^2) by positivity]

theorem Equation.all_solutions (he : Equation k x y z) (hk : 3 ≤ k)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y < z) (hg : 0 < g)
    (hgz : g < z) (h : y*g ≡ x [MOD z]) :
    ∃ t A B C, Path k t x y z A B C ∧
      |raw z g - ((k:ℝ)-3)^2 * (C:ℝ)^2 / 36| ≤ remainderConst k * (1+log z) ∧
      log z / 1024 ≤ sym z g ∧ sym z g ≤ (cap (100*k) + 3)*(1+log z) := by
  obtain ⟨t,A,B,C,p⟩ := reachable hk hx hxy hyz.le he
  refine ⟨t,A,B,C,p,?_,sym_order hg hgz (p.generator_coprime h).symm (p.bounded_digits hk hgz h)⟩
  have hs := p.star_estimate hk hg hgz h
  simpa only [amplitude,div_pow,mul_pow,show (6:ℝ)^2=36 by norm_num] using hs

end QMC.Markov
