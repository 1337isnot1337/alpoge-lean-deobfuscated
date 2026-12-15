/- Reading edition
Derives existence of valuations and frames, obtains a formula for sums of orders over
model points, and verifies compatibility of constant unit generators.
-/

import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.F.FiniteSumAndChartLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem GaloisBasis.hMoment3 (k : GaloisBasis) (h : FunctionFieldBase L t) : MeanValueAxioms L t := k.degreeSub.mean L Ω t h

theorem GaloisBasis.valuation_property_of_scaled_point (k : GaloisBasis) (h : FunctionFieldBase L t) (b : NormalizedPlace L t) : IsResidueSetting L b.1 := k.treeData L Ω t h b

theorem GaloisBasis.scaledPoint_property (k : GaloisBasis) (h : FunctionFieldBase L t) (b : NormalizedPlace L t) : GaussNormAxioms L b.1 := k.reduction12 L Ω b.1 (k.valuation_property_of_scaled_point h b)

theorem GaloisBasis.nonempty_scaled_point (k : GaloisBasis) (h : FunctionFieldBase L t) : Nonempty (NormalizedPlace L t) := by
  obtain ⟨hc, π, hπ, -⟩ := (k.hMoment3 h).slot_optional_label_card_le ⟨⊥, inferInstance⟩
  obtain ⟨P⟩ := (@k.saturated_of_lift_base.liftExt L _ _ _ _ hc).nonempty
  exact ⟨(hπ P).choose⟩

theorem GaloisBasis.nonempty_frame3 (k : GaloisBasis) [h : IsCurveFunctionField Ω F] : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx, -⟩ := h.exists_transcendental5
  obtain ⟨D, hD⟩ := k.saturated_of_lift_base.valMul2 Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem GaloisBasis.underlying_model_of_model (k : GaloisBasis) [IsCurveFunctionField Ω F] (h : FunctionFieldBase L t) {b : NormalizedPlace L t} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}
    (hM : IsPreModel b.1 M) : M.toReductionData5.GaloisBasis b.1 :=
  k.nodalAux L Ω F b.1 S M.toReductionData5 (k.valuation_property_of_scaled_point h b) hM.toIsReductionModel

theorem GaloisBasis.frame_property_of_model (k : GaloisBasis) [IsCurveFunctionField Ω F] (h : FunctionFieldBase L t) (X : Frame Ω F) {b : NormalizedPlace L t} {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) : IsAdaptedModel X b.1 M :=
  k.loc.fill L Ω F t h X b S M hM

theorem GaloisBasis.finsum_over_eq_certificateBoxes (k : GaloisBasis) [IsCurveFunctionField Ω F] (h : FunctionFieldBase L t) {b : NormalizedPlace L t} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}
    (hM : IsPreModel b.1 M) (β : S.ComponentPlace) {a : F} (ha : a ≠ 0) : ∑ᶠ (x) (_ : M.Over x β), x.order3 a =
      M.normalizedReductionOrder Ω β a + if β ∈ S.nodeSupport2 then M.normalizedReductionOrder Ω (S.other4 β) a else 0 := by
  obtain ⟨c, hc⟩ := (k.underlying_model_of_model h hM).scale β.1 a ha
  obtain ⟨c', hc'⟩ := (k.underlying_model_of_model h hM).scale (S.other4 β).1 a ha
  rw [hM.slope β a c c' hc hc', (k.underlying_model_of_model h hM).reduceUnit β a c hc, (k.underlying_model_of_model h hM).reduceUnit _ a c' hc']

theorem compatible_top (b : Valuation Ω ℝ≥0) : IsUnitBounded b (⊤ : ValuationSubring F) := fun _ _ => trivial

theorem ValuationCoordinateIntegral.mono {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {Φ Φ' : Finset F} (h : ValuationCoordinateIntegral M Φ') (hΦ : Φ ⊆ Φ') : ValuationCoordinateIntegral M Φ :=
  fun u hu => h u (hΦ hu)

theorem compatible_local_generators_one (k : GaloisBasis) [IsCurveFunctionField Ω F] {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) : CompatibleLocalGenerators M fun _ => 1 := by
  have h : ∀ x : Place5 Ω F, x.order3 (1 : F) = 0 := fun x => by simpa using k.saturated_of_lift_base.valZero Ω F x 1 one_ne_zero
  refine ⟨fun _ => one_ne_zero, fun β => ⟨fun x _ => Or.inr ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩ <;> simp [h]

end ArithmeticCore.BogomolovMiyaokaYauTheory
