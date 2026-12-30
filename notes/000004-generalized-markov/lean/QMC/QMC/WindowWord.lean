module

public import QMC.WindowRemainder
public import QMC.CesaroBasic

@[expose] public section

/-! Finite-word identities. All positive digit words are permitted, including
the prefixes ending in 1, with no implicit shift to a different word. -/

noncomputable section

namespace QMC.Window
open QMC.Periodic QMC.CF

variable {N g a b : ℕ} {s : ℝ} {w : List ℤ} {c : ℤ}

def denom (w : List ℤ) := (q w).toNat
def numer (w : List ℤ) := (p w).toNat

theorem num_cast (hw : Good w) : (numer w : ℤ) = p w :=
  Int.toNat_of_nonneg (CF.bounds hw).1

theorem den_cast (hw : Good w) : (denom w : ℤ) = q w :=
  Int.toNat_of_nonneg (q_pos hw).le

theorem den_real (hw : Good w) : (denom w : ℝ) = (q w:ℝ) := by
  rw [← Int.cast_natCast,den_cast hw]

theorem num_real (hw : Good w) : (numer w : ℝ) = (p w:ℝ) := by
  rw [← Int.cast_natCast,num_cast hw]

theorem den_pos (hw : Good w) : 0 < denom w := by
  exact_mod_cast (show 0 < (denom w : ℤ) by rw [den_cast hw]; exact q_pos hw)

theorem num_le (hw : Good w) : numer w ≤ denom w :=
  Int.toNat_le_toNat (CF.bounds hw).2.1

theorem num_den_coprime (hw : Good w) : (denom w).Coprime (numer w) := by
  rw [← Nat.isCoprime_iff_coprime,den_cast hw,num_cast hw]
  exact (coprime w).symm

theorem num_cons (c : ℤ) (w : List ℤ) : numer (c::w) = denom w := by
  unfold numer denom
  rw [(prepend c w).1]

theorem den_cons (hw : Good (c::w)) : denom (c::w) = numer w + c.toNat * denom w := by
  have hc := hw c List.mem_cons_self
  have hq := q_pos hw.tail
  unfold denom numer
  rw [(prepend c w).2,Int.toNat_add (CF.bounds hw.tail).1
    (mul_nonneg (by omega) hq.le),Int.toNat_mul (by omega) hq.le]

theorem num_lt (hw : Good w) (hl : 2 ≤ w.length) :
    0 < numer w ∧ numer w < denom w := by
  have hq := q_growth hw
  have hd : 2 ≤ denom w := by
    unfold denom
    omega
  have hc := num_den_coprime hw
  have h := num_le hw
  have hp : 0 < numer w := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.coprime_zero_right] at hc
    omega
  refine ⟨hp,lt_of_le_of_ne h ?_⟩
  intro he
  rw [he] at hc
  have : denom w = 1 := by simpa [Nat.Coprime] using hc
  omega

theorem quotient (hw : Good (c::w)) :
    (c:ℝ) + act w 0 = (denom (c::w):ℝ) / denom w := by
  have hq : 0 < (q w:ℝ) := by exact_mod_cast q_pos hw.tail
  rw [act_zero,value_eq hw.tail,den_real hw,den_real hw.tail,(prepend c w).2]
  push_cast
  field_simp
  ring

theorem word_sum (hN : 0 < N) (hs : 1 < s) (hw : Good w)
    (h : Frame N g (denom w) (numer w) a b) :
    cost (observable s) w ((a:ℝ)/b) 0 = cutoff N g s b - cutoff N g s N := by
  induction w generalizing a b with
  | nil =>
    have hd := h.det
    simp [denom,numer] at hd
    simp [cost,hd]
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    have hc' : 1 ≤ c.toNat := by omega
    have hb : 0 < (b:ℝ) := by exact_mod_cast h.pos
    have ht := hw.tail
    rw [num_cons] at h
    have hn := step h hc' (num_le ht) (den_cons hw)
    have h1 := block_sum h hN (den_pos ht) hc'
      (by rw [den_cons hw]; exact Nat.le_add_left _ _) hs
    have h2 := ih ht hn
    have hD : 1 / ((c:ℝ) + (a:ℝ)/b) = (b:ℝ) / (↑(a+c.toNat*b:ℕ):ℝ) := by
      have he : (c.toNat:ℝ) = c := by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      have hc0 : 0 < (c:ℝ) := by exact_mod_cast (by omega : 0 < c)
      rw [Nat.cast_add,Nat.cast_mul,he]
      field_simp
      ring
    have h3 : observable s c ((a:ℝ)/b) (act w 0) =
        cutoff N g s b - cutoff N g s (a+c.toNat*b) := by
      rw [observable,quotient hw]
      rw [← Int.cast_natCast (R:=ℝ) c.toNat, Int.toNat_of_nonneg (by omega : 0 ≤ c)] at h1
      exact h1
    rw [cost,h3,hD,h2]
    ring

def scaled (s : ℝ) (w : List ℤ) :=
  (denom w:ℝ)^s * errorSq (denom w) (numer w) s

theorem word_bound (hs : 1 < s) (hw : Good w) :
    |scaled s w - cost (observable s) w 0 0| ≤ budget s := by
  have h := word_sum (den_pos hw) hs hw (init (num_le hw))
  simp only [Nat.cast_zero,zero_div] at h
  rw [h]
  exact remainder (den_pos hw) (num_den_coprime hw) hs

def growth (c : ℤ) (_ T : ℝ) := Real.log ((c:ℝ)+T)

theorem growth_continuous (c : ℤ) (hc : 1 ≤ c) :
    ContinuousOn (fun z : ℝ × ℝ => growth c z.1 z.2)
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  apply ContinuousOn.log (f:=fun z : ℝ × ℝ => (c:ℝ)+z.2) (by fun_prop)
  intro z hz
  linarith [show 0 ≤ z.2 from hz.2.1]

theorem growth_sum (hw : Good w) (D : ℝ) :
    cost growth w D 0 = Real.log (denom w) := by
  induction w generalizing D with
  | nil => simp [cost,denom]
  | cons c w ih =>
    have h1 := den_pos hw
    have h2 := den_pos hw.tail
    rw [cost,ih hw.tail,growth,quotient hw,Real.log_div (by positivity) (by positivity)]
    ring


theorem log_length (hw : Good w) :
    (w.length:ℝ) * Real.log (3/2) ≤ Real.log ((2*(denom w:ℝ) + numer w)/2) := by
  induction w with
  | nil => norm_num [denom,numer]
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    have hd : 1 ≤ c.toNat := by omega
    have hq := den_pos hw.tail
    have hstep : denom w + numer w ≤ denom (c::w) := by
      rw [den_cons hw]
      have := Nat.mul_le_mul_right (denom w) hd
      omega
    have hr : (denom w:ℝ)+numer w ≤ denom (c::w) := by exact_mod_cast hstep
    have hle : 3/2*((2*(denom w:ℝ)+numer w)/2) ≤
        (2*(denom (c::w):ℝ) + numer (c::w))/2 := by
      rw [num_cons]
      linarith [Nat.cast_nonneg (α:=ℝ) (numer w)]
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih hw.tail]

theorem growth_lower (hw : Good w) (hl : 2 ≤ w.length) :
    Real.log (3/2)/2 ≤ Real.log (denom w) / w.length := by
  have hd := den_pos hw
  have hl' : (2:ℝ) ≤ w.length := by exact_mod_cast hl
  have hn : (numer w:ℝ) ≤ denom w := by exact_mod_cast num_le hw
  have hle : (2*(denom w:ℝ)+numer w)/2 ≤ 3/2*(denom w:ℝ) := by linarith
  have ht := (log_length hw).trans (Real.log_le_log (by positivity) hle)
  rw [Real.log_mul (by norm_num) (by positivity)] at ht
  rw [le_div_iff₀ (by linarith : 0 < (w.length:ℝ))]
  nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 3/2)]

end QMC.Window
