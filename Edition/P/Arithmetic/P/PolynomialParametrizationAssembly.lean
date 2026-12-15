/- Reading edition
Combines polynomial degree bounds, denominator cancellation, stage evaluations and
coordinate quotient estimates to establish the parametrization principle.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

theorem assemble_polynomial_parametrization (hcard : SectionInputCardBound) (hfb : ComplementaryPowerProductBound)
    (hUpperBound7 : StageFactorPolynomialBound) (hdb : ClearedNumeratorBound) (hln : ShapeMonomialBound)
    (hComparison5 : ShapeCoordinateNumeratorBound) (hgn : StageCoordinateProductBound) (hFinalBound11 : UnivariateRelationBound) (hEntryAux : ClearedStageNumeratorBounds)
    (hfe : ComplementaryPowerCancellation) (hfr : StageFactorEvaluation) (hJacobianSpec : DependentJacobianSpecialization) (hChartEval : DifferenceChartEquationEvaluation)
    (hul : StageRescalingIdentities) (huf : ShapeDenominatorClearing) (hDenomCancel : StageDenominatorCancellation)
    (hFactorTransfer : StageFactorBoundsTransfer) (hEntryBounds : StageEntryPolynomialRepresentation) (hReconstruct : StageInputReconstruction) (hfp : SectionInputsOfAllEntries)
    (hfd : StageDenominatorNonvanishing) (hfl : ClearedEvaluationBound) (hfc : CoordinateQuotientBound) : ParametrizationFromPolynomialBounds := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have hData : StageParameterHypotheses D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, hBound⟩ := hdb hL hfb hUpperBound7 s r D W T θ e t g φ P 𝓛 hData
  obtain ⟨-, -, hu, hv, hTriangle, hMemRadical, hloc, hinv, productConfig⟩ := hln hL s r D W T θ e t g φ P 𝓛 hData
  obtain ⟨hLower, hUpper⟩ := hEntryAux s r D W T θ e t g φ P 𝓛 hBound hu hv hTriangle hMemRadical hloc hinv productConfig
    (hComparison5 hL s r D W T θ e t g φ P 𝓛 hData) (hgn hL s r D W T θ e t g φ P 𝓛 hData)
  refine ⟨SectionInputIndex s r φ, inferInstance, basis2 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => hLower _ _ _, fun j f => hUpper _ _, hFinalBound11 hL s r D W T θ e t g φ P 𝓛 hData⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 hData R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 hData R c x E hE
    have hEst := hDenomCancel hfe s r D W T θ e t g φ P 𝓛 hData R c x E hE
    have hu' := hFactorTransfer hfe hfr hJacobianSpec s r D W T θ e t g φ P 𝓛 hData hBound R c x E hE
    refine ⟨clearedRepresentatives P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        hEst f j⟩⟩⟩, hu'.1, hu'.2,
      hEntryBounds hfe s r D W T θ e t g φ P 𝓛 hData hBound hLower R c x E hE,
      hReconstruct hfe s r D W T θ e t g φ P 𝓛 hData R c x E hE,
      hChartEval s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU hzMem hE
    have hδ := hfd hfr hJacobianSpec s r D W T θ e t g φ P 𝓛 hData F c z hU hzMem
    have hResult := hfl hfe hfr hJacobianSpec hfd s r D W T θ e t g φ P 𝓛 hData F c z hF hU hzMem
    have hcol := hfc hfe hfr hJacobianSpec hfd s r D W T θ e t g φ P 𝓛 hData F c z hF hU hzMem
    refine ⟨tailCoords z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(hResult (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (hChartEval s r φ F 𝓛 c (tailCoords z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (hResult (j.getD 0) f).1 o
      · exact (hResult (j.getD 0) f).2.1 l
      · exact (hResult (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (hResult (j.getD 0) f).2.2.2.1 o
    · simp [coord2, tailCoords, evaluationHom2]
    · simp [tangentVariable, tailCoords, evaluationHom2]

end ArithmeticCore.FixedDegree2
