module

public import QMC.Tree

@[expose] public section

/-!
# Two explicit families

The all-R path preserves the entry 1 and the maxima satisfy a second-order
recurrence. The all-L path cycles the changed labels; all signed scores
are periodic with period six. No assumption on the parity of the length
of the continued fraction is needed.
-/

namespace QMC.Markov
open Real QMC.Star

variable {k t x y z g : ℕ}

def spineB (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | t+1 => let (y,z) := spineB k t; (z,k*z-y)

def spineA (k : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,1)
  | t+1 => let (x,y,z) := spineA k t; (y,z,k*y*z-x)

def cycleA (t : ℕ) : ℤ := if t%6 ≥ 3 then 1 else 0
def cycleB (t : ℕ) : ℤ := if 2 ≤ t%6 ∧ t%6 ≤ 4 then -1 else 0
def cycleC (t : ℕ) : ℤ := if 1 ≤ t%6 ∧ t%6 ≤ 3 then 1 else 0

theorem spineA_path (hk : 3 ≤ k) (t : ℕ) :
    Path k t (spineA k t).1 (spineA k t).2.1 (spineA k t).2.2 (cycleA t) (cycleB t) (cycleC t) := by
  induction t with
  | zero => exact Path.root
  | succ t ih =>
    obtain ⟨hx,hxy,hyz,_⟩ := ih.sorted hk
    have hy : 0 < k*(spineA k t).2.1 := Nat.mul_pos (by omega) (by omega)
    have hx' := (hxy.trans hyz).trans (Nat.le_mul_of_pos_left _ hy)
    have h₁ : cycleA (t+1) = -cycleB t := by unfold cycleA cycleB; split_ifs <;> omega
    have h₂ : cycleB (t+1) = -cycleC t := by unfold cycleB cycleC; split_ifs <;> omega
    have h₃ : cycleC (t+1) = 1-cycleA t := by unfold cycleC cycleA; split_ifs <;> omega
    rw [h₁,h₂,h₃]
    exact ih.left (Nat.add_sub_of_le hx')

theorem spineB_path (hk : 3 ≤ k) (t : ℕ) :
    Path k t 1 (spineB k t).1 (spineB k t).2 0 (-(t / 2 : ℕ) : ℤ) (((t+1)/2 : ℕ) : ℤ) := by
  induction t with
  | zero => exact Path.root
  | succ t ih =>
    obtain ⟨_,_,hyz,_⟩ := ih.sorted hk
    have h := hyz.trans (Nat.le_mul_of_pos_left _ (show 0 < k by omega))
    have hv := Nat.add_sub_of_le h
    have h' := ih.right (w := k*(spineB k t).2-(spineB k t).1) (by rw [Nat.mul_one]; exact hv)
    rw [neg_zero, show (1 : ℤ)-(-(t / 2 : ℕ) : ℤ) = ((((t+1)+1)/2 : ℕ) : ℤ) by omega] at h'
    simpa only [Nat.mul_one, spineB] using h'

theorem spineB_rec (hk : 3 ≤ k) (t : ℕ) :
    (spineB k (t+2)).2 + (spineB k t).2 = k*(spineB k (t+1)).2 := by
  obtain ⟨_,_,hyz,_⟩ := (spineB_path hk (t+1)).sorted hk
  have h := hyz.trans (Nat.le_mul_of_pos_left _ (show 0 < k by omega))
  exact Nat.sub_add_cancel h

noncomputable section

def rho (k : ℕ) := ((k:ℝ)+√((k:ℝ)^2-4))/2

theorem rho_ge (hk : 3 ≤ k) : 2 ≤ rho k := by
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have h := Real.sqrt_le_sqrt (show 1 ≤ (k:ℝ)^2-4 by nlinarith)
  rw [Real.sqrt_one] at h
  unfold rho
  linarith

theorem rho_eq (hk : 3 ≤ k) : rho k ^ 2 + 1 = k * rho k := by
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have h := Real.sq_sqrt (show 0 ≤ (k:ℝ)^2-4 by nlinarith)
  unfold rho
  nlinarith only [h]

theorem spineB_linear (hk : 3 ≤ k) (t : ℕ) :
    rho k * (spineB k t).2 - (spineB k t).1 = (rho k-1)*(rho k)^t := by
  induction t with
  | zero => simp [spineB]
  | succ t ih =>
    obtain ⟨_,_,hyz,_⟩ := (spineB_path hk t).sorted hk
    have h := hyz.trans (Nat.le_mul_of_pos_left _ (show 0 < k by omega))
    rw [spineB, pow_succ]
    simp only [Nat.cast_sub h, Nat.cast_mul]
    linear_combination (rho k) * ih - ((spineB k t).2:ℝ) * rho_eq hk

theorem spineB_pow (hk : 3 ≤ k) (t : ℕ) :
    (rho k)^t / 2 ≤ (spineB k t).2 ∧ ((spineB k t).2:ℝ) ≤ (rho k)^t := by
  have h := spineB_linear hk t
  have hr := rho_ge hk
  have hr₀ : 0 < rho k := by linarith
  obtain ⟨_,_,hyz,_⟩ := (spineB_path hk t).sorted hk
  have hz : ((spineB k t).1:ℝ) ≤ (spineB k t).2 := by exact_mod_cast hyz
  constructor
  · apply le_of_mul_le_mul_left _ hr₀
    linarith only [h, mul_le_mul_of_nonneg_right hr (pow_nonneg hr₀.le t),
      Nat.cast_nonneg (α:=ℝ) (spineB k t).1]
  · apply le_of_mul_le_mul_left _ (show 0 < rho k - 1 by linarith)
    linarith only [h,hz]

theorem spineB_log (hk : 3 ≤ k) (t : ℕ) :
    (t:ℝ)*log (rho k) - log 2 ≤ log (spineB k t).2 ∧
    log (spineB k t).2 ≤ (t:ℝ)*log (rho k) := by
  have hr := rho_ge hk
  have hr₀ : 0 < rho k := by linarith
  obtain ⟨hl,hu⟩ := spineB_pow hk t
  have hpos : 0 < rho k ^ t / 2 := by positivity
  have h₁ := Real.log_le_log hpos hl
  have h₂ := Real.log_le_log (hpos.trans_le hl) hu
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h₁
  rw [Real.log_pow] at h₂
  exact ⟨h₁,h₂⟩


private theorem remainder_lower (k : ℕ) :
    (k:ℝ)^2 * (1 + 2/log 2) ≤ remainderConst k := by
  unfold remainderConst
  linarith only [cap_pos (100*k)]

private theorem square_shift (hk : 3 ≤ k) (t : ℕ) :
    |(amplitude k (((t+1)/2 : ℕ) : ℤ))^2 -
      ((k:ℝ)-3)^2 / (144 * (log (rho k))^2) * (log (spineB k t).2)^2| ≤
      remainderConst k * (1+log (spineB k t).2) := by
  let c : ℝ := (((t+1)/2 : ℕ):ℝ)
  let L := log (spineB k t).2
  let R := log (rho k)
  have h₀ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hR : log 2 ≤ R := Real.log_le_log (by norm_num) (rho_ge hk)
  have hR₀ : 0 < R := h₀.trans_le hR
  obtain ⟨hl,hu⟩ := spineB_log hk t
  change (t:ℝ)*R - log 2 ≤ L at hl
  change L ≤ (t:ℝ)*R at hu
  have hc₁ : (t:ℝ) ≤ 2*c := by
    unfold c; exact_mod_cast (show t ≤ 2*((t+1)/2) by omega)
  have hc₂ : 2*c ≤ (t:ℝ)+1 := by
    unfold c; exact_mod_cast (show 2*((t+1)/2) ≤ t+1 by omega)
  have hc₀ : 0 ≤ c := by unfold c; positivity
  have hL₀ : 0 ≤ L := by
    obtain ⟨_,h₁,h₂,_⟩ := (spineB_path hk t).sorted hk
    exact log_nonneg (by exact_mod_cast h₁.trans h₂)
  have hc₃ : c ≤ L/log 2 := by
    have h := (spineB_path hk t).score_bound hk
    rw [Int.cast_natCast, abs_of_nonneg hc₀] at h
    exact h
  have hd : L/(2*R) ≤ c := by
    apply (div_le_iff₀ (by positivity : 0 < 2*R)).mpr
    linarith only [hu,mul_le_mul_of_nonneg_right hc₁ hR₀.le]
  have hd' : c - L/(2*R) ≤ 1 := by
    rw [sub_le_comm, le_div_iff₀ (by positivity : 0 < 2*R)]
    linarith only [hl,hR,mul_le_mul_of_nonneg_right hc₂ hR₀.le]
  have hq : 0 ≤ L/(2*R) := by positivity
  have hk₀ : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 0 ≤ ((k:ℝ)-3)^2/36 := by positivity
  have h₂ : ((k:ℝ)-3)^2/36 ≤ (k:ℝ)^2 := by nlinarith
  have he : (amplitude k (((t+1)/2 : ℕ) : ℤ))^2 -
      ((k:ℝ)-3)^2 / (144 * (log (rho k))^2) * (log (spineB k t).2)^2 =
      ((k:ℝ)-3)^2/36 * ((c-L/(2*R))*(c+L/(2*R))) := by
    simp only [amplitude, Int.cast_natCast, c, L, R]; ring
  rw [he,abs_of_nonneg (mul_nonneg h₁ (mul_nonneg (sub_nonneg.mpr hd) (by positivity)))]
  have h₃ : (c-L/(2*R))*(c+L/(2*R)) ≤ (1+2/log 2)*(1+L) := by
    apply le_trans (mul_le_of_le_one_left (by positivity : 0 ≤ c+L/(2*R)) hd')
    rw [show (1+2/log 2)*(1+L) = 1+L+2/log 2 + 2*(L/log 2) by ring]
    linarith only [hd,hc₃,hL₀,show 0 ≤ 2/log 2 by positivity]
  apply (mul_le_mul h₂ h₃ (mul_nonneg (sub_nonneg.mpr hd) (by positivity)) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (remainder_lower k) (by change 0 ≤ 1+L; positivity)

/-- Sharp quadratic coefficient on the alternating two-label branch. -/
theorem spineB_estimate (hk : 3 ≤ k) (ht : spineB k t = (y,z))
    (hg : 0 < g) (hgz : g < z) (h : y*g ≡ 1 [MOD z]) :
    |raw z g - ((k:ℝ)-3)^2 / (144 * (log (rho k))^2) * (log z)^2| ≤
      2 * remainderConst k * (1+log z) := by
  have p := spineB_path hk t
  have hs := square_shift hk t
  rw [ht] at p hs
  have he := p.star_estimate hk hg hgz h
  apply le_trans (abs_sub_le _ ((amplitude k (((t+1)/2 : ℕ) : ℤ))^2) _)
  exact (add_le_add he hs).trans (by simp only; exact le_of_eq (by ring))

/-- The cyclic branch attains the logarithmic upper bound. -/
theorem spineA_estimate (hk : 3 ≤ k) (ht : spineA k t = (x,y,z))
    (hg : 0 < g) (hgz : g < z) (h : y*g ≡ x [MOD z]) :
    raw z g ≤ 2 * remainderConst k * (1+log z) := by
  have p := spineA_path hk t
  rw [ht] at p
  have he := (abs_le.mp (p.star_estimate hk hg hgz h)).2
  have hk₀ : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have ha : (amplitude k (cycleC t))^2 ≤ (k:ℝ)^2 := by
    unfold amplitude cycleC
    split <;> push_cast <;> nlinarith
  have h₀ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hk₂ : (k:ℝ)^2 ≤ remainderConst k := by
    apply le_trans _ (remainder_lower k)
    exact le_mul_of_one_le_right (by positivity) (by linarith [show 0 ≤ 2/log 2 by positivity])
  have hz := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega) : (1:ℝ) ≤ z)
  linarith only [he, ha, hk₂, mul_nonneg (remainder_pos k).le hz]

end
end QMC.Markov

