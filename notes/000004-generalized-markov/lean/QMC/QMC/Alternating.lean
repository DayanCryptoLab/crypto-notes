module

public import QMC.Tree

@[expose] public section

/-! # Alternating sums, using the sign convention starting with a minus -/
namespace QMC.Markov
open Finset QMC.Periodic QMC.Star
noncomputable section

def alt : List ℕ → ℤ
  | [] => 0
  | c :: cs => - (c:ℤ) - alt cs

def A (N g : ℕ) : ℝ := (alt (digits N g) : ℝ)

variable {n g k x y z t : ℕ} {U W C : ℤ}

theorem two_term (hg : 0 < g) (hn : 0 < n) (hc : n.Coprime g) :
    12 * (s g n + s (n%g) g) =
    ((n:ℝ)^2+(g:ℝ)^2+1)/(n*g) - 3 := by
  have h := reciprocity hn hg (by decide : 0<1) hc (Nat.coprime_one_right n)
    (Nat.coprime_one_right g)
  have h₁ : dedekind 1 n g = 0 := by simp [dedekind]
  have h₂ : dedekind g 1 n = s (n%g) g :=
    dedekind_eq_s hg (Nat.coprime_one_right g) (by rw [one_mul]; exact Nat.mod_mod ..)
  rw [dedekind_swap n, h₁,h₂,add_zero,Nat.cast_one,one_pow,mul_one] at h
  exact h

def centered (n g : ℕ) := 12*s g n - (g:ℝ)/n + A n g + 3/2

theorem centered_step (hg : 0 < g) (hn : 0 < n) (hc : n.Coprime g) :
    centered n g = 1/((n:ℝ)*g) - centered g (n%g) := by
  have h := two_term hg hn hc
  have hd : (↑(n%g) : ℝ) + (g:ℝ) * ↑(n/g) = n := by exact_mod_cast Nat.mod_add_div n g
  have ha : A n g = -(↑(n/g) : ℝ) - A g (n%g) := by
    unfold A
    rw [digits, dite_eq_right hg.ne',alt,Int.cast_sub,Int.cast_neg,Int.cast_natCast]
  unfold centered
  rw [ha]
  have h1 : 12 * (s g n + s (n%g) g) = (n:ℝ)/g + (g:ℝ)/n + 1/(n*g) - 3 := by
    rw [h]; field_simp
  have h2 : (↑(n%g) : ℝ) / g + ↑(n/g) = (n:ℝ)/g := by
    field_simp; linarith
  linarith

theorem centered_bound (hgn : g < n) (hc : n.Coprime g) :
    |centered n g| ≤ 5/2 - 1/(n:ℝ) := by
  induction g using Nat.strong_induction_on generalizing n with
  | ind g ih =>
    by_cases hg : g = 0
    · subst g
      rw [(Nat.coprime_zero_right _).mp hc]
      norm_num [centered,A,digits,alt,s,dedekind]
    have hg' := Nat.pos_of_ne_zero hg
    have hn := hg'.trans hgn
    have h0 := ih (n%g) (Nat.mod_lt _ hg') (Nat.mod_lt _ hg') (coprime_step hc)
    have h1 : (g:ℝ)+1 ≤ n := by exact_mod_cast hgn
    have h2 : 1/((n:ℝ)*g) ≤ 1/(g:ℝ) - 1/(n:ℝ) := by
      field_simp; linarith
    rw [centered_step hg' hn hc]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity : (0:ℝ)<1/((n:ℝ)*g))]
    linarith

theorem alternating_bound (hgn : g < n) (hc : n.Coprime g) :
    |12 * s g n + A n g| ≤ 4 := by
  have h := centered_bound hgn hc
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hb : (g:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hgn.le)
  unfold centered at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [show 0 ≤ (g:ℝ)/n by positivity, show 0 < 1/(n:ℝ) by positivity]

theorem Path.alternating (p : Path k t x y z U W C) (hk : 3≤k)
    (hgz : g<z) (h : y*g ≡ x [MOD z]) :
    |A z g + 2*((k:ℝ)-3)*C| ≤ 4 + budget k z := by
  have ha := alternating_bound hgz (p.generator_coprime h).symm
  have hd := p.drift_budget hk h
  rw [abs_le] at ha hd ⊢
  constructor <;> linarith

end
end QMC.Markov
