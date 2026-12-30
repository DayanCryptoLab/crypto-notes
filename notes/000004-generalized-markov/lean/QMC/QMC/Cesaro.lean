module

public import QMC.CesaroTail

@[expose] public section

/-! A finite word cut from a periodic expansion has mean cost tending to
the cycle average with infinite left and right tails. -/
namespace QMC.CF
noncomputable section
open Filter Topology Finset

variable {f : ℤ → ℝ → ℝ → ℝ} {w : List ℤ} {D E : ℝ}

/-- Costs of complete periods, with the tails seen by each block. -/
theorem cost_copies (f : ℤ → ℝ → ℝ → ℝ) (w : List ℤ) (D E : ℝ) (n : ℕ) :
    cost f (copies w n) D E =
      ∑ i ∈ range n, cost f w (act (copies w.reverse i) D) (act (copies w (n-1-i)) E) := by
  induction n generalizing E with
  | zero => simp [copies,cost]
  | succ n ih =>
    rw [copies_succ,cost_append,copies_reverse,ih,sum_range_succ]
    congr 1
    · refine sum_congr rfl ?_
      intro i hi
      have h := mem_range.mp hi
      rw [show n+1-1-i = n-1-i+1 by omega,copies_succ w (n-1-i), act_append]
    · rw [show n+1-1-n = 0 by omega]; rfl

private abbrev unit := Set.Icc (0:ℝ) 1
private abbrev square := unit ×ˢ unit
private theorem zero_in : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩

theorem cost_continuous (hw : Good w)
    (hf : ∀ c : ℤ, 1 ≤ c → ContinuousOn (fun z : ℝ × ℝ => f c z.1 z.2)
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)) :
    ContinuousOn (fun z : ℝ × ℝ => cost f w z.1 z.2)
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  induction w with
  | nil => exact continuousOn_const
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    have hgc : Good [c] := (show Good [] by simp [Good]).cons hc
    have h₁ : ContinuousOn (fun z : ℝ × ℝ => (z.1,act w z.2)) square :=
      continuousOn_fst.prodMk ((act_continuous hw.tail).comp continuousOn_snd Set.mapsTo_snd_prod)
    have h₂ : ContinuousOn (fun z : ℝ × ℝ => (act [c] z.1,z.2)) square :=
      ((act_continuous hgc).comp continuousOn_fst Set.mapsTo_fst_prod).prodMk continuousOn_snd
    exact ((hf c hc).comp h₁ (fun _ hx => ⟨hx.1,act_mem hw.tail hx.2⟩)).add
      ((ih hw.tail).comp h₂ (fun _ hx => ⟨act_mem hgc hx.1,hx.2⟩))

private theorem cost_bound (hw : Good w)
    (hf : ∀ c : ℤ, 1 ≤ c → ContinuousOn (fun z : ℝ × ℝ => f c z.1 z.2) square) (a : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ D ∈ unit, ∀ E ∈ unit, |cost f w D E - a| ≤ B := by
  have hK : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hK.bddAbove_image (((cost_continuous hw hf).sub
    (continuousOn_const (c:=a))).abs)
  have h : ∀ D ∈ unit, ∀ E ∈ unit, |cost f w D E - a| ≤ B := by
    intro D hD E hE
    exact hB (Set.mem_image_of_mem _ (show (D,E) ∈ square from ⟨hD,hE⟩))
  exact ⟨B,(abs_nonneg _).trans (h 0 zero_in 0 zero_in),h⟩

private theorem prefix_bound (hw : Good w) (hl : 0 < w.length)
    (hf : ∀ c : ℤ, 1 ≤ c → ContinuousOn (fun z : ℝ × ℝ => f c z.1 z.2) square) :
    ∃ B : ℝ, ∀ j : ℕ, j < w.length → ∀ D ∈ unit,
      |cost f (w.take j) D 0 - j * mean f w| ≤ B := by
  have h : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ D ∈ unit, ∀ E ∈ unit,
      |cost f (w.take j) D E - j * mean f w| ≤ B :=
    fun _ => cost_bound (fun _ ha => hw _ (List.mem_of_mem_take ha)) hf _
  choose B hB using h
  obtain ⟨j,_,hj⟩ := (range w.length).exists_max_image B ⟨0,mem_range.mpr hl⟩
  exact ⟨B j, fun i hi D hD => (hB i).2 D hD 0 zero_in |>.trans (hj i (mem_range.mpr hi))⟩

private theorem sum_edge (k J : ℕ) (B : ℝ) (hb : 0 ≤ B) :
    (∑ i ∈ range k, if i < J then B else 0) ≤ (J:ℝ)*B := by
  have h : (range k).filter (· < J) ⊆ range J := fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  exact_mod_cast (card_le_card h).trans_eq (card_range _)

private theorem sum_interior {k J : ℕ} {B ε L : ℝ} {F : ℕ → ℝ}
    (hb : 0 ≤ B) (he : 0 < ε)
    (hi : ∀ i, |F i - L| ≤ B)
    (hj : ∀ i, J ≤ i → J ≤ k-1-i → |F i - L| ≤ ε) :
    |(∑ i ∈ range k, F i) - k*L| ≤ k*ε + 2*J*B := by
  let b (i : ℕ) := if i < J then B else 0
  have h : ∀ i, |F i - L| ≤ ε + b i + b (k-1-i) := by
    intro i
    unfold b
    split_ifs <;> first | linarith [hi i] | linarith [hj i (by omega) (by omega)]
  have hL : (k:ℝ)*L = ∑ _ ∈ range k, L := by simp
  rw [hL,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,sum_range_reflect b]
  have hb' : (∑ i ∈ range k, b i) ≤ (J:ℝ)*B := sum_edge k J B hb
  linarith

private theorem period_error (hw : Good w) (hl : 0 < w.length)
    (hf : ∀ c : ℤ, 1 ≤ c → ContinuousOn (fun z : ℝ × ℝ => f c z.1 z.2) square)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ E ∈ unit, |cost f (copies w k) 0 E -
      k*cost f w (alpha w.reverse) (alpha w)| ≤ k*ε + C := by
  let L := cost f w (alpha w.reverse) (alpha w)
  obtain ⟨B,hb,hB⟩ := cost_bound hw hf L
  have hK : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (cost_continuous hw hf)) ε he
  obtain ⟨J,hJ⟩ := exists_nat_one_div_lt hd
  have h' : ∀ i : ℕ, J ≤ i → 1/((i:ℝ)+1) < δ := fun i h =>
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast
      (show J+1 ≤ i+1 by omega))) hJ
  refine ⟨2*J*B, ?_⟩
  intro k E hE
  rw [cost_copies]
  apply sum_interior hb he
  · exact fun i => hB _ (act_mem (hw.reverse.copies_good i) zero_in)
      _ (act_mem (hw.copies_good _) hE)
  intro i hi hj
  have h₁ := act_converges hw.reverse (by simpa) zero_in i
  have h₂ := act_converges hw hl hE (k-1-i)
  have h := hδ (_,_) ⟨act_mem (hw.reverse.copies_good i) zero_in,
    act_mem (hw.copies_good (k-1-i)) hE⟩ (_,_) ⟨alpha_mem hw.reverse,alpha_mem hw⟩
    (by rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
        exact ⟨h₁.trans_lt (h' _ hi),h₂.trans_lt (h' _ hj)⟩)
  rw [Real.dist_eq] at h
  exact h.le

/-- Boundary errors are negligible in the mean, including incomplete last periods. -/
theorem cost_error (hw : Good w) (hl : 0 < w.length)
    (hf : ∀ c : ℤ, 1 ≤ c → ContinuousOn (fun z : ℝ × ℝ => f c z.1 z.2)
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1))
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, |cost f (periodic w n) 0 0 - n*mean f w| ≤ n*ε + C := by
  obtain ⟨C,hC⟩ := period_error hw hl hf he
  obtain ⟨B,hB⟩ := prefix_bound hw hl hf
  refine ⟨C+B,?_⟩
  intro n
  let k := n / w.length
  let j := n % w.length
  have hq : (j:ℝ)+(k:ℝ)*w.length = n := by exact_mod_cast Nat.mod_add_div' n w.length
  have hl' : 0 < (w.length:ℝ) := by exact_mod_cast hl
  have hL : (n:ℝ)*mean f w = k * cost f w (alpha w.reverse) (alpha w) + j*mean f w := by
    rw [← hq,mean]
    field_simp
    ring
  have hv : Good (w.take j) := fun _ ha => hw _ (List.mem_of_mem_take ha)
  have h₁ := hC k _ (act_mem hv zero_in)
  have h₂ := hB j (Nat.mod_lt n hl) _ (act_mem (hw.copies_good k).reverse zero_in)
  have h₃ := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by
    exact_mod_cast Nat.div_le_self n w.length) he.le
  rw [periodic_split _ _ hl,cost_append,hL,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  exact (add_le_add h₁ h₂).trans (by linarith only [h₃])

/-- The limit is along all lengths, not only multiples of the period. -/
theorem cost_limit (hw : Good w) (hl : 0 < w.length)
    (hf : ∀ c : ℤ, 1 ≤ c → ContinuousOn (fun z : ℝ × ℝ => f c z.1 z.2)
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)) :
    Tendsto (fun n : ℕ => cost f (periodic w n) 0 0 / (n:ℝ)) atTop (𝓝 (mean f w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hC⟩ := cost_error hw hl hf (half_pos he)
  have ht : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop C
  filter_upwards [ht.eventually_lt_const (half_pos he),eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  rw [div_lt_iff₀ hp] at hn
  linarith only [hn,hC n]

end
end QMC.CF
