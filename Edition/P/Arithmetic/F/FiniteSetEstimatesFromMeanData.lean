/- Reading edition
Extracts mean data from a field presentation and uses it to establish the required
estimates for finite subsets of the presented field.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas
import P.Arithmetic.F.FiniteSetHeightSubadditivity

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem finite_set_estimates_of_mean : HeightAdditivityStep := by
  rintro ad F M _ _ _ _ ⟨L, Ω, _, _, _, t, i, hb, hi, rfl⟩
  have hM := ad.mean L Ω t hb
  have hs := fun A : Finset M => (IsometryClass.HeightSubadditivity.log_size_has_finite_degree_steps_and_le_sum hM i A).1
  refine ⟨fun A B S h => ?_, fun A B ⟨f, hfMem, hf⟩ => ?_⟩
  · refine Eq.trans (congrArg mean2 (funext fun b => ?_)) (hM.linear2.add _ _ (hs A) (hs B))
    exact congrFun h (b.1.comap i)
  · have h0 := (map_ne_zero i).2 hfMem
    obtain ⟨h1, h2⟩ := hM.product _ h0
    refine (hM.linear2.mono hM.both (hs A) (hM.map₂ (· + ·) _ _ (by simp) (hs B) h1) fun b => ?_).trans
      ((hM.linear2.add _ _ (hs B) h1).trans (by rw [h2, add_zero, ht])).le
    have h3 := hf (b.1.comap i) fun c hc => by
      obtain ⟨l, hl⟩ := hi c
      rw [Valuation.comap_apply, hl]
      exact b.2.1 l fun e => hc (by simpa [e] using hl)
    have h4 : Real.log (b.1 (i f)) ≤ logSize id B (b.1.comap i) - logSize id A (b.1.comap i) :=
      (Real.log_le_iff_le_exp (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h0)))).2 h3
    change logSize id A (b.1.comap i) ≤ logSize id B (b.1.comap i) + -Real.log (b.1 (i f))
    linarith

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
