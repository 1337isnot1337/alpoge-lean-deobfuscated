/- Reading edition
Deduces measurability of depth as a function of the level from its antitonicity when the
scale is positive.
-/

module
public import P.ZeroEstimates.E.EnvelopeSuperlevelDepth

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open MeasureTheory Set
open scoped ENNReal

theorem measurable_depth_level {m : ℝ} (hm : 0 < m) (μ : ℝ) : Measurable fun c : ℝ => depth m c μ :=
  (depth_antitone_level hm μ).measurable

end ZeroEstimates.RectangleRepresentation
