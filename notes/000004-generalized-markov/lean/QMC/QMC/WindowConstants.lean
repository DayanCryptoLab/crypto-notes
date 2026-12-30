module

public import QMC.WindowComparison

@[expose] public section

/-! Exact axis sums and the numerical form of the uniform comparison bound. -/
noncomputable section

namespace QMC.Window
open QMC.Periodic

variable {s : ℝ} {N g M : ℕ} {w : List ℤ}

private theorem even_sum {f : ℤ → ℝ} (hs : Summable f) (he : ∀ j, f (-j) = f j) :
    ∑' k : ℤ, f k = f 0 + 2 * ∑' n : ℕ, f ↑(n+1) := by
  have h := tsum_nat_add_neg hs
  rw [hs.nat_add_neg.tsum_eq_zero_add] at h
  simp only [he, Nat.cast_zero] at h
  simp_rw [← two_mul] at h
  rw [tsum_mul_left] at h
  linarith

theorem weight_total (hs : 1 < s) :
    ∑' k : ℤ, weight s k = 1+2*Z s := by
  have he : ∀ j, weight s (-j) = weight s j := by intro j; simp [weight]
  rw [even_sum (QMC.Quadrature.weight_summable hs) he, Z,
    (pterm_summable hs).tsum_eq_zero_add]
  have h0 : pterm s 0 = 0 := by simp [pterm,Real.zero_rpow (by linarith : s ≠ 0)]
  have h1 : weight s 0 = 1 := by simp [weight]
  rw [h0,h1,zero_add]
  congr 2

def onAxis (f : Point → ℝ) (z : Point) :=
  if z.1 = 0 ∨ z.2 = 0 then f z else 0

private def line (N : ℕ) (v : Bool) (j : ℤ) : Point :=
  if v then (0,N*j) else (N*j,0)

private theorem line_inj (hn : 0 < N) (v : Bool) : Function.Injective (line N v) := by
  intro i j h
  have hN : N ≠ 0 := by omega
  cases v <;> simp [line,hN] at h <;> exact h

private def part (f : Point → ℝ) (v : Bool) (z : Point) :=
  if (if v then z.1 = 0 else z.2 = 0) then f z else 0

private theorem line_sum (hn : 0 < N) (hg : N.Coprime g)
    {f : Point → ℝ} (hf : ∀ z, f z ≠ 0 → dual N g z)
    (v : Bool) :
    ∑' z, part f v z = ∑' j : ℤ, f (line N v j) := by
  have hr : Function.support (part f v) ⊆ Set.range (line N v) := by
    intro z hz
    have hd := hf z (by intro h; exact hz (by simp [part,h]))
    cases v
    · have hy : z.2 = 0 := by by_contra h; exact hz (by simp [part,h])
      have hx : (N:ℤ) ∣ z.1 := by simpa [dual,hy] using hd
      obtain ⟨j,hj⟩ := hx
      exact ⟨j,Prod.ext hj.symm hy.symm⟩
    · have hx : z.1 = 0 := by by_contra h; exact hz (by simp [part,h])
      have hy : (N:ℤ) ∣ z.2 :=
        hg.isCoprime.dvd_of_dvd_mul_left (by simpa [dual,hx] using hd)
      obtain ⟨j,hj⟩ := hy
      exact ⟨j,Prod.ext hx.symm hj.symm⟩
  rw [← (line_inj hn v).tsum_eq hr]
  exact tsum_congr fun j => by cases v <;> simp [part,line]

private theorem axes (hn : 0 < N) (hg : N.Coprime g)
    {f : Point → ℝ} (hf : ∀ z, f z ≠ 0 → dual N g z)
    (h0 : f 0 = 0) (hs : Summable f)
    (hneg : ∀ v j, f (line N v (-j)) = f (line N v j))
    {a : ℕ → ℝ} (ha : ∀ v (n : ℕ), f (line N v ↑(n+1)) = a n) :
    ∑' z, onAxis f z = 4 * ∑' n, a n := by
  have hp (v : Bool) : Summable (part f v) := by
    refine hs.norm.of_norm_bounded ?_
    intro z
    unfold part
    split_ifs <;> simp
  have he : onAxis f = part f false + part f true := by
    ext z
    by_cases hx : z.1 = 0
    · by_cases hy : z.2 = 0
      · rw [show z = 0 from Prod.ext hx hy]; simp [onAxis,part,h0]
      · simp [onAxis,part,hx,hy]
    · simp [onAxis,part,hx]
  have hl (v : Bool) : ∑' j : ℤ, f (line N v j) = 2 * ∑' n : ℕ, a n := by
    rw [even_sum (f:=fun j => f (line N v j)) (hs.comp_injective (line_inj hn v)) (hneg v)]
    rw [show line N v 0 = 0 by cases v <;> simp [line],h0,zero_add]
    exact congrArg (fun x : ℝ => 2*x) (tsum_congr (ha v))
  simp only [he,Pi.add_apply]
  rw [(hp false).tsum_add (hp true),line_sum hn hg hf,line_sum hn hg hf,hl,hl]
  ring


private theorem line_fact (hn : 0 < N) (v : Bool) (n : ℕ) :
    dual N g (line N v ↑(n+1)) ∧ line N v ↑(n+1) ≠ 0 := by
  have hp : (N:ℤ) * ↑(n+1:ℕ) ≠ 0 := by positivity
  constructor
  · cases v
    · exact dvd_add (dvd_mul_right _ _) (by simp [line])
    · exact dvd_add (by simp [line]) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  · cases v <;> intro h
    · exact hp (congrArg Prod.fst h)
    · exact hp (congrArg Prod.snd h)

theorem axes_weight (hn : 0 < N) (hg : N.Coprime g) (hs : 1 < s) :
    ∑' z, onAxis (mass N g s) z = 4*Z s / (N:ℝ)^s := by
  have ht : 4*Z s / (N:ℝ)^s =
      4 * ∑' n : ℕ, (1/(N:ℝ)^s) * pterm s (n+1) := by
    rw [tsum_mul_left,Z,(pterm_summable hs).tsum_eq_zero_add,
      show pterm s 0 = 0 by simp [pterm,Real.zero_rpow (by linarith : s ≠ 0)]]
    ring
  rw [ht]
  apply axes hn hg _ (by simp [mass]) (mass_sum N g hs)
  · intro v j
    have he : line N v (-j) = -line N v j := by cases v <;> simp [line]
    have hd : dual N g (-(line N v j)) ↔ dual N g (line N v j) :=
      ⟨fun h => by simpa using dual_neg h, dual_neg⟩
    simp [he,mass,hd,weight]
  · intro v n
    rw [mass,ite_eq_left (line_fact hn v n)]
    have he : weight s ((N:ℤ)*↑(n+1:ℕ)) = 1/(N:ℝ)^s * pterm s (n+1) := by
      rw [weight,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
        max_eq_right (by exact Nat.mul_pos hn (Nat.succ_pos n)),Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity),pterm,one_div_mul_one_div]
    have h0 : weight s 0 = 1 := by simp [weight]
    cases v <;> simp only [line, Bool.false_eq_true, ite_false,ite_true,h0,mul_one,one_mul,he]
  · intro z hz
    by_contra h
    exact hz (by simp [mass,h])

theorem axes_alt (hn : 0 < N) (hg : N.Coprime g) (hs : 1 < s) :
    ∑' z, onAxis (altMass N g s) z =
      4 * ∑' n : ℕ, 1 / (1 + ((N:ℝ)*↑(n+1:ℕ))^s) := by
  have hsum := Summable.of_nonneg_of_le
    (fun z => (compare_mass (N:=N) (g:=g) hs z).1)
    (fun z => (compare_mass hs z).2.1) (mass_sum N g hs)
  apply axes hn hg _ (by simp [altMass]) hsum
  · intro v j
    have he : line N v (-j) = -line N v j := by cases v <;> simp [line]
    have hd : dual N g (-(line N v j)) ↔ dual N g (line N v j) :=
      ⟨fun h => by simpa using dual_neg h, dual_neg⟩
    simp [he,altMass,hd,altWeight]
  · intro v n
    rw [altMass,ite_eq_left (line_fact hn v n)]
    have he : altWeight s ((N:ℤ)*↑(n+1:ℕ)) = 1 / (1 + ((N:ℝ)*↑(n+1:ℕ))^s) := by
      rw [altWeight,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.cast_mul]
    have h0 : altWeight s 0 = 1 := by
      simp [altWeight,Real.zero_rpow (by linarith : s ≠ 0)]
    cases v <;> simp only [line, Bool.false_eq_true, ite_false,ite_true,h0,mul_one,one_mul,he]
  · intro z hz
    by_contra h
    exact hz (by simp [altMass,h])

theorem explicit_comparison (hs : 1 < s) (hw : CF.Good w) (hm : bounded w M) :
    0 ≤ scaled s w - scaledAlt s w ∧
    scaled s w - scaledAlt s w ≤
      2 * (2*((M:ℝ)+2)^s*(1+2*Z s) + 2*Z s + 4*(Z s)^2) := by
  have hsum := mass_sum (denom w) (numer w) hs
  have h := Summable.of_nonneg_of_le
    (fun z => (compare_mass (N:=denom w) (g:=numer w) hs z).1)
    (fun z => (compare_mass hs z).2.1) hsum
  have hn := h.tsum_le_tsum (fun z => (compare_mass hs z).2.1) hsum
  refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left hn (by positivity)),?_⟩
  have hu := alt_difference hs hw hm
  rw [abs_sub_comm,corrBudget,localBudget,weight_total hs] at hu
  exact (le_abs_self _).trans (hu.trans_eq (by ring))

/-- Absolute convergence holds for the full two-index series, including
all limiting tail pairs. -/
theorem observable_absolute (hs : 1 < s) (c : ℤ) (hc : 1 ≤ c)
    {D T : ℝ} (hd : D ∈ Set.Icc (0:ℝ) 1) (ht : T ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun z : Point => |tile s c (c+T) D z.1 z.2|) := by
  let F := fun z : Point => tile s c (c+T) D z.1 z.2
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hd' := hd.1
  have ht' := ht.1
  have h1 : 1 ≤ (c:ℝ)+D := by linarith
  have h2 : 0 < (c:ℝ)+D := by linarith
  have hr (y : ℝ) : ramp (y/(c+D)) ≤ ramp y := by
    have hy : |y/(c+D)| ≤ |y| := by
      rw [abs_div,abs_of_pos h2,div_le_iff₀ h2]
      exact le_mul_of_one_le_right (abs_nonneg _) h1
    exact min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have hp : 0 ≤ F := by
    intro z
    simp only [Pi.zero_apply, F, tile]
    exact mul_nonneg (sub_nonneg.mpr (hr _)) (by positivity)
  have hsum : Summable F := by
    rw [summable_prod_of_nonneg hp]
    constructor
    · intro r
      apply summable_of_ne_finset_zero (s:=Finset.Icc (-(c+1+|r|)) (c+1+|r|))
      intro t h
      by_contra h0
      exact h (broad_support hc hd h0)
    · exact ((QMC.Quadrature.weight_summable hs).mul_left _).of_norm_bounded
        (fun r => row_bound hs hc hd ht r)
  exact hsum.congr (fun z => (abs_of_nonneg (hp z)).symm)

end QMC.Window
