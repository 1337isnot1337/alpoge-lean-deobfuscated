import RationalAbc.LocalEstimate.ShiftCost
import Integration.LocalEstimateInputs

/-!
# Gaussian inputs to the original local estimate

Use the original measure, sets and hypotheses on the assembly side.
For a box record, passing its seven fields in order preserves the strip
and its truncation by definition.
-/

namespace RationalAbcReading.Original

open w439130.w873140
open w357961.w560388.w779380 (w478944 v080436)

-- Project 11 · P.M13835 · lines 72–100 · adapted
theorem slabMeasureBound : SlabBound :=
  LocalEstimate.slab_measure_bound

-- Project 11 · P.M38660 · lines 228–240 · adapted
-- Check the product formula on an arbitrary original box, before
-- specializing its fields to the parameters in the local estimate.
theorem truncatedStripProduct (P : w478944) {B : Type} (Q : B → ℝ → Prop) :
    P.w682062 ∩ {ω : v080436 B | ∀ β, Q β (P.y ω β)} =
      Set.univ.pi fun β => {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧
        q.2 < P.R ∧ Q β (P.A + P.Δ - q.1)} :=
  LocalEstimate.truncated_strip_eq_pi ⟨P.A, P.N, P.Δ, P.R, P.ε, P.r, P.s⟩ Q

-- Project 11 · P.M38660 · lines 242–362 · adapted
-- Apply the original scale premise to its prescribed box and carry the
-- result to the standalone proof. Substitution makes the conclusions agree.
theorem boxMeasureBounds : BoxReduction := by
  intro scale ι _ _ dep n a e σ P hd hs hP
  have hscale : LocalEstimate.ScaleInequalities := by
    intro b n a e σ P h hP
    subst P
    obtain ⟨hb, hn, he, ha, hσ⟩ := h
    exact scale b n a e σ _ ⟨hb, hn, he, ha, hσ⟩ rfl
  subst P
  obtain ⟨hb, hn, he, ha, hσ⟩ := hs
  exact LocalEstimate.box_bounds_of_scale hscale ι dep n a e σ _ hd ⟨hb, hn, he, ha, hσ⟩ rfl

end RationalAbcReading.Original
