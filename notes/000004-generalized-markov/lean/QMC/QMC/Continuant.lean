module

public import QMC.CesaroBasic

@[expose] public section

/-! The exact tail error, the prefix-suffix product and the failed square-root inference. -/
namespace QMC.CF
variable {l r w : List ℤ} {T : ℝ}

theorem cut (l r : List ℤ) :
    q (l ++ r) = q l * q r + p l.reverse * p r := by
  rw [q, mat_append, Matrix.mul_apply, Fin.sum_univ_two, p_reverse]
  exact add_comm _ _

theorem cut_le (hl : Good l) (hr : Good r) :
    q l * q r.reverse ≤ q (l ++ r) := by
  rw [q_reverse,cut]
  exact le_add_of_nonneg_right (mul_nonneg (bounds hl.reverse).1 (bounds hr).1)

theorem cut_example :
    q [3,2] = 7 ∧ p [3,2] = 2 ∧ q [3] = 3 ∧ q [3,2] < q [3]^2 := by
  norm_num [(prepend _ _).1, (prepend _ _).2]

theorem tail_den_pos (hw : Good w) (hT : 0 ≤ T) :
    0 < (mat w 1 0:ℝ) * T + (q w:ℝ) := by
  have ht : 0 ≤ (mat w 1 0:ℝ) := by rw [← p_reverse]; exact_mod_cast (bounds hw.reverse).1
  have hq : 0 < (q w:ℝ) := by exact_mod_cast q_pos hw
  positivity

theorem act_matrix (hw : Good w) (hT : 0 ≤ T) :
    act w T = ((mat w 0 0:ℝ)*T + p w) / ((mat w 1 0:ℝ)*T + q w) := by
  induction w with
  | nil => simp [act, mat]
  | cons a w ih =>
    have h1 : mat (a :: w) 0 0 = mat w 1 0 := by
      simp [mat, digit, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : mat (a :: w) 1 0 = mat w 0 0 + a * mat w 1 0 := by
      simp [mat,digit,Matrix.mul_apply,Fin.sum_univ_two]
    have hd := tail_den_pos hw.tail hT
    rw [act, ih hw.tail, h1,h2,(prepend ..).1,(prepend ..).2,add_div' _ _ _ hd.ne']
    push_cast
    rw [one_div,inv_div]
    congr 1
    ring

theorem tail_error (hw : Good w) (hT : 0 ≤ T) :
    act w T - (p w : ℝ) / (q w : ℝ) =
      (-1:ℝ)^w.length * T / ((q w:ℝ) * ((mat w 1 0:ℝ)*T + q w)) := by
  have hd := tail_den_pos hw hT
  have hq : 0 < (q w:ℝ) := by exact_mod_cast q_pos hw
  have h : (mat w 0 0:ℝ) * (q w:ℝ) - p w * (mat w 1 0:ℝ) = (-1:ℝ)^w.length := by
    exact_mod_cast cassini w
  rw [act_matrix hw hT, ← h]
  rw [div_sub_div _ _ hd.ne' hq.ne']
  congr 1 <;> ring

end QMC.CF
