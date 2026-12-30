module

public import QMC.PeriodicLimit
public import QMC.WindowComparison

@[expose] public section

/-! The normalized errors converge to the same positive value for both
one-dimensional conventions. -/

noncomputable section

namespace QMC.Window
open QMC.Periodic QMC.CF QMC.Quadrature Filter Topology

variable {s : ℝ} {w : List ℤ}

theorem scaled_alt_limit (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n : ℕ => scaledAlt s (periodic w n) / n)
      atTop (𝓝 (mean (observable s) w)) := by
  obtain ⟨M,hM⟩ := periodic_bounded w
  exact average_transfer (u:=fun n => scaled s (periodic w n))
    (scaled_limit hs hw hl) (fun n => alt_difference hs (hw.periodic_good n) (hM n))

theorem periodic_alt_limit (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n : ℕ =>
      scaledAlt s (periodic w n) / Real.log (denom (periodic w n)))
       atTop (𝓝 (limitSq s w)) :=
  normalize (u:=scaledAlt s) hw hl (scaled_alt_limit hs hw hl)

theorem periodic_alt_error_limit (hs : 1 < s) (hw : Good w) (hl : 0 < w.length) :
    Tendsto (fun n => normalized (mixedAlt s) s (periodic w n))
      atTop (𝓝 (limitError s w)) := by
  apply (periodic_alt_limit hs hw hl).sqrt.congr
  intro n
  have hv := hw.periodic_good n
  exact sqrt_normalized hv (fun z => by unfold mixedAlt altWeight; positivity)
    (mixedAlt_summable hs) (mixedAlt_worst (den_pos hv) _ hs)

end QMC.Window
