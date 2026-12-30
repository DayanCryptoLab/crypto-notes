module

public import QMC.Parity
public import QMC.SpineDigits
public import QMC.Criterion

@[expose] public section

/-! Two sequences at the same k, both always odd in canonical length,
with different discrepancy orders. -/
noncomputable section
namespace QMC.Markov
open Real Filter QMC.Star QMC.Periodic

variable {k : ℕ}

private theorem chooseFamily (hk : 4 ≤ k)
    (d x y N : ℕ → ℕ) (U W H : ℕ → ℤ) (hd : ∀ i, i+1 ≤ d i)
    (p : ∀ i, Path k (d i) (x i) (y i) (N i) (U i) (W i) (H i)) :
    ∃ F : Family k, F.depth = d ∧ F.x = x ∧ F.y = y ∧ F.N = N := by
  have hk' : 3 ≤ k := by omega
  have h (i : ℕ) : i+1 < N i :=
    (show i+1 < 2^(i+1) from Nat.lt_two_pow_self).trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (hd i)).trans
        ((Nat.pow_le_pow_left (by omega : 2 ≤ k-1) _).trans ((p i).height hk')))
  have hg (i : ℕ) := ((p i).generator hk' (show 1 < N i by have := h i; omega)).exists
  choose g hg using hg
  have ht : Tendsto (fun i => (N i:ℝ)) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ))
      (fun i => by exact_mod_cast (show i ≤ N i by have := h i; omega))
      tendsto_natCast_atTop_atTop
  exact ⟨⟨d,x,y,N,U,W,H,g,p,fun i => (hg i).1,fun i => (hg i).2.1,
    fun i => (hg i).2.2.2,ht⟩,rfl,rfl,rfl,rfl⟩

/-- A subsequence of A and the whole positive-depth branch B give two
genuine families of solutions, each with canonical odd lengths only. -/
theorem odd_families (hk : 4 ≤ k) :
    ∃ a b : Family k,
      (∀ i, spineA k (6*i+1) = (a.x i,a.y i,a.N i) ∧
        (digits (a.N i) (a.g i)).length % 2 = 1) ∧
      (∀ i, spineB k (i+1) = (b.y i,b.N i) ∧ b.x i = 1 ∧
        (digits (b.N i) (b.g i)).length % 2 = 1) ∧
      optimal a.N (fun i => raw (a.N i) (a.g i)) ∧
      ¬ optimal b.N (fun i => raw (b.N i) (b.g i)) := by
  have hk' : 3 ≤ k := by omega
  obtain ⟨a,_,ax,ay,az⟩ := chooseFamily hk (fun i => 6*i+1) _ _ _ _ _ _
    (fun _ => by omega) (fun i => spineA_path hk' (6*i+1))
  obtain ⟨b,_,bx,by',bz⟩ := chooseFamily hk (fun i => i+1) _ _ _ _ _ _
    (fun _ => le_rfl) (fun i => spineB_path hk' (i+1))
  have ha (i : ℕ) : spineA k (6*i+1) = (a.x i,a.y i,a.N i) := by rw [ax,ay,az]
  have hb (i : ℕ) : spineB k (i+1) = (b.y i,b.N i) := by rw [by',bz]
  have hbg (i : ℕ) : b.y i * b.g i ≡ 1 [MOD b.N i] := by simpa only [bx] using b.gen i
  refine ⟨a,b,fun i => ⟨ha i,(spineA_parity hk (by omega) (ha i) (a.lt i) (a.gen i)).mpr
    (by omega)⟩,?_,⟨a.lower,4*remainderConst k,by have := remainder_pos k; positivity,?_⟩,?_⟩
  · intro i
    have h := b.lt i
    have h' := hbg i
    rw [by',bz] at h'
    rw [bz] at h
    obtain ⟨he,_⟩ := spineB_digits_unique hk' i h h'
    refine ⟨hb i,by rw [bx],?_⟩
    rw [bz,he,spineB_length hk' i]
    omega
  · filter_upwards [a.log_growth.eventually (eventually_ge_atTop 1)] with i hi
    apply (spineA_estimate hk' (ha i) (a.pos i) (a.lt i) (a.gen i)).trans
    nlinarith [remainder_pos k]
  · rintro ⟨_,K,_,hK⟩
    let C := ((k:ℝ)-3)^2 / (144 * (log (rho k))^2)
    have hc : 0 < C := by
      have h1 : 0 < (k:ℝ)-3 := by linarith [show (4:ℝ) ≤ k by exact_mod_cast hk]
      have h2 := log_pos (show 1 < rho k by linarith [rho_ge hk'])
      unfold C
      positivity
    obtain ⟨i,hI,hJ,hL⟩ := (hK.and
      ((b.log_growth.eventually (eventually_ge_atTop 1)).and
       (b.log_growth.eventually (eventually_gt_atTop ((K+4*remainderConst k)/C))))).exists
    have h := (abs_le.mp (spineB_estimate hk' (hb i) (b.pos i) (b.lt i) (hbg i))).1
    change -(2*remainderConst k*(1+log (b.N i))) ≤ raw (b.N i) (b.g i) - C*log (b.N i)^2 at h
    have hj : 1 ≤ log (b.N i) := hJ
    have hl : (K+4*remainderConst k)/C < log (b.N i) := hL
    rw [div_lt_iff₀ hc] at hl
    nlinarith only [h,hI,mul_lt_mul_of_pos_right hl (show 0 < log (b.N i) by linarith),
      mul_le_mul_of_nonneg_left hj (remainder_pos k).le]

end QMC.Markov
