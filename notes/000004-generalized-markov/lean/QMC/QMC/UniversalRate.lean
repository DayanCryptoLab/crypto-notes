module

public import QMC.ReducedBasis

@[expose] public section

/-! # Liminf and limsup of the normalized exponent for any sequence of grids

Reduction supplies a uniform bound on M₁/√N, so both limits are
finite real numbers. No digit or coprimality assumption is necessary.
-/

noncomputable section
namespace QMC.Analytic
open QMC.Geometry QMC.Covering Real Filter Topology

def normalized (N g : ℕ) := (M1 N g:ℝ) / √(N:ℝ)

theorem normalized_bound {N : ℕ} (hn : 0 < N) (g : ℕ) :
    0 ≤ normalized N g ∧ normalized N g ≤ 2 := by
  obtain ⟨u,v,hb,hr⟩ := exists_reduced (by exact_mod_cast hn : (0:ℤ)<N) g
  have hmin : (R2 N g:ℝ) = (dot u u:ℝ) := by exact_mod_cast hb.minimum hn hr
  have hg := hb.area_real
  rw [Int.cast_natCast] at hg
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨hA,hB,hAB,hAC⟩ := hr
  have hR : (R2 N g:ℝ) ≤ 2 * N := by
    rw [hmin]
    have h1 := mul_le_mul_of_nonneg_left hAC hA.le
    have h2 := pow_le_pow_left₀ (by positivity) hAB 2
    nlinarith
  have hM : (M1 N g:ℝ)^2 ≤ 2 * R2 N g := by exact_mod_cast (squared_band N g).2
  unfold normalized
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hM' := Nat.cast_nonneg (α := ℝ) (M1 N g)
  have hs := Real.sqrt_nonneg (N:ℝ)
  nlinarith [Real.sq_sqrt hN.le]

private theorem transfer {x y d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, (0 ≤ x k ∧ x k ≤ 2) ∧ x k / 2 - d k ≤ y k ∧ y k ≤ x k / 2) :
    liminf y atTop = liminf x atTop / 2 ∧ limsup y atTop = limsup x atTop / 2 := by
  have hx : IsBoundedUnder (· ≥ ·) atTop x :=
    ⟨0,eventually_map.mpr (hb.mono fun _ hk => hk.1.1)⟩
  have hx' : IsBoundedUnder (· ≤ ·) atTop x :=
    ⟨2,eventually_map.mpr (hb.mono fun _ hk => hk.1.2)⟩
  have hy : IsBoundedUnder (· ≥ ·) atTop y := by
    refine ⟨-1,eventually_map.mpr ?_⟩
    filter_upwards [hb,(tendsto_order.mp hd).2 1 (by norm_num)] with k hk hk'
    linarith [hk.1.1,hk.2.1]
  have hy' : IsBoundedUnder (· ≤ ·) atTop y := by
    refine ⟨1,eventually_map.mpr ?_⟩
    filter_upwards [hb] with k hk
    linarith [hk.1.2,hk.2.2]
  constructor
  · refine le_antisymm (liminf_le_of_le hy fun c hc => ?_) ?_
    · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      exact le_liminf_of_le hx'.isCoboundedUnder_ge
        ((hb.and hc).mono fun k hk => by linarith [hk.1.2.2,hk.2])
    · refine le_of_forall_lt_imp_le_of_dense fun c hc =>
        le_liminf_of_le hy'.isCoboundedUnder_ge ?_
      obtain ⟨v,hv,hv'⟩ := exists_between hc
      have h := eventually_lt_of_lt_liminf ((lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hv') hx
      filter_upwards [hb,h,(tendsto_order.mp hd).2 (v-c) (sub_pos.mpr hv)] with k hk h1 h2
      linarith [hk.2.1]
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc =>
        limsup_le_of_le hy.isCoboundedUnder_le ?_
      have h := eventually_lt_of_limsup_lt ((div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mp hc) hx'
      filter_upwards [hb,h] with k hk h1
      linarith [hk.2.2]
    · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      refine le_of_forall_gt_imp_ge_of_dense fun c hc =>
        limsup_le_of_le hx.isCoboundedUnder_le ?_
      obtain ⟨v,hv,hv'⟩ := exists_between ((lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr hc)
      have h := eventually_lt_of_limsup_lt hv hy'
      filter_upwards [hb,h,(tendsto_order.mp hd).2 (c/2-v) (sub_pos.mpr hv')] with k hk h1 h2
      linarith [hk.2.1]

theorem universal_rate {D : ℕ → ℕ} (G : ℕ → ℕ)
    (hD : Tendsto D atTop atTop) {ω : ℝ} (hω : 0 < ω) (hω' : ω < 1) :
    liminf (fun k => rate (D k) (G k) ω) atTop =
      liminf (fun k => normalized (D k) (G k)) atTop / 2 ∧
    limsup (fun k => rate (D k) (G k) ω) atTop =
      limsup (fun k => normalized (D k) (G k)) atTop / 2 := by
  have hd : Tendsto (fun k => (D k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD
  have hlog : Tendsto (fun k => log (D k) / √(D k : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp hd
  have hc := (Real.tendsto_sqrt_atTop.comp hd).const_div_atTop (log (factor ω))
  have h0 := (hc.add hlog).div_const (-log ω)
  simp only [Function.comp_def,zero_add,zero_div] at h0
  apply transfer h0
  filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
  refine ⟨normalized_bound hk (G k),?_⟩
  have h := rate_bound (by exact_mod_cast hk : (0:ℤ)<D k) hω hω' (shortest_M1 (D k) (G k))
  simpa only [normalized, Int.cast_natCast] using h

end QMC.Analytic
