module

public import QMC.Continuant
public import QMC.PeriodicLimit

@[expose] public section

/-! # Denominator growth in terms of the larger root of the period matrix -/
noncomputable section
namespace QMC.Window
open QMC.CF Real Filter Topology
variable {w : List ℤ} {T : ℝ}

def tr (w : List ℤ) : ℝ := mat w 0 0 + (q w:ℝ)
def perron (w : List ℤ) : ℝ :=
  (tr w + √(tr w ^ 2 - 4 * (-1:ℝ)^w.length)) / 2

theorem growth_with_tail (hw : Good w) (hT : T ∈ Set.Icc (0:ℝ) 1) (D : ℝ) :
    cost growth w D T = log ((mat w 1 0:ℝ)*T + q w) := by
  induction w generalizing D with
  | nil => simp [cost,mat]
  | cons c w ih =>
    have h2 : mat (c :: w) 1 0 = mat w 0 0 + c * mat w 1 0 := by
      simp [mat,digit,Matrix.mul_apply,Fin.sum_univ_two]
    have hd := tail_den_pos hw.tail hT.1
    have hc : 1 ≤ (c:ℝ) := by exact_mod_cast hw _ List.mem_cons_self
    have ha : 0 < (c:ℝ)+act w T := by linarith [(act_mem hw.tail hT).1]
    rw [cost,ih hw.tail, growth,← log_mul ha.ne' hd.ne', act_matrix hw.tail hT.1,
      add_mul,div_mul_cancel₀ _ hd.ne',h2,(prepend ..).2]
    push_cast
    congr 1
    ring

theorem perron_eq (hw : Good w) (hl : 0 < w.length) :
    perron w = (mat w 1 0:ℝ) * alpha w + q w ∧ 1 < perron w := by
  let L : ℝ := (mat w 1 0:ℝ) * alpha w + q w
  have ht := alpha_mem hw
  have hL : 0 < L := tail_den_pos hw ht.1
  have hcost := growth_pos hw hl
  rw [mean,growth_with_tail hw ht] at hcost
  have hln : 0 < log L := by
    have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < w.length)).mp hcost
    rw [zero_mul] at hh
    exact hh
  have h1 : 1 < L := (log_pos_iff hL.le).mp hln
  have hα : alpha w * L = (mat w 0 0:ℝ) * alpha w + p w := by
    exact (eq_div_iff hL.ne').mp ((alpha_fixed hw).symm.trans (act_matrix hw ht.1))
  have hdet : (mat w 0 0:ℝ) * (q w:ℝ) - (p w:ℝ) * (mat w 1 0:ℝ) = (-1:ℝ)^w.length := by
    exact_mod_cast cassini w
  have hchar : L^2 - tr w * L + (-1:ℝ)^w.length = 0 := by
    rw [← hdet,tr]
    unfold L at *
    linear_combination (mat w 1 0:ℝ) * hα
  have hs : (-1:ℝ)^w.length ≤ 1 := by
    exact (le_abs_self _).trans_eq (by simp [abs_pow])
  have hpos : 0 ≤ 2*L - tr w := by
    have : 0 ≤ (2*L - tr w)*L := by nlinarith
    exact nonneg_of_mul_nonneg_left this hL
  have he : tr w ^ 2 - 4 * (-1:ℝ)^w.length = (2*L-tr w)^2 := by linarith only [hchar]
  have hp : perron w = L := by rw [perron,he,sqrt_sq hpos]; ring
  exact ⟨hp,hp.symm ▸ h1⟩

theorem log_period (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n : ℕ => log (denom (periodic w n)) / n)
      atTop (𝓝 (log (perron w) / w.length)) := by
  have h := growth_limit hw hl
  rw [mean,growth_with_tail hw (alpha_mem hw), ← (perron_eq hw hl).1] at h
  exact h

end QMC.Window
