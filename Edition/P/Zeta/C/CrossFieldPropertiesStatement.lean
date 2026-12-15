/- Reading edition
States that under the approximant hypothesis, for large enough parameters, nondegenerate
inputs in the refined setup satisfy a quantitative bound defined by a local constant,
whose precise form is elided.
-/

module

public import P.Zeta.S.SeedOutputRationalApproximation
public import P.Zeta.A.AsymptoticScaleParameterBundle
public import P.Zeta.B.BlockOutputRationalApproximation
public import P.Zeta.L.LogExpBoundsAndRationalApproximation
public import P.Zeta.R.RationalApproxOfPolarSum
public import P.Zeta.P.ProjectedShiftSplitDecomposition
public import P.Zeta.N.NondegenerateOutputSplitProperty
public import P.Zeta.N.NormalizedModelIdentities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.cmFieldPropertiesProof (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
    let δ : ℝ := (Support2.x * (1 + doubleLowerThreshold R.chain2 R.supp))⁻¹
    ∃ yp hChainAux y2 : Support2.w.W.M.F,
      (Support2.w.IsRat yp (R.Z ^ 20) (Support2.D + Support2.I * Support2.h) ∧ norm2 (fixedProj yp) ≤ δ ∧
        dist yp (R.gatheredBoxSum X) ≤ Support2.x ^ (-11 : ℝ) * Real.sqrt (Support2.x * Support2.I) * Real.log Support2.x) ∧
      (Support2.w.IsRat hChainAux (R.Z ^ 20) (Support2.h / Support2.x) ∧ norm2 (fixedProj hChainAux) ≤ δ ∧ dist hChainAux (R.coordinatePartition X blockPoints) ≤ (R.sc'.T)⁻¹) ∧
      (Support2.w.IsRat y2 (R.Z ^ 20) (Support2.h / Support2.x) ∧ norm2 (fixedProj y2) ≤ δ ∧
        dist y2 ((Support2.x ^ 10).toNNReal • R.jointCoordinatePartition X blockPoints) ≤ (R.sc'.T)⁻¹) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := OutputSplit.exists_rat_near_seedOutput hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := OutputSplit.exists_rat_near_blockOutput hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := OutputSplit.eventually_scale_param_bounds (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := OutputSplit.exists_rational_small_proj_near_partition (L := L) β₀ A a K₀ Q cH
  obtain ⟨cFive, h₅⟩ := OutputSplit.output_property_of_nondegenerate (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ (max c₂ (max c₃ (max c₄ cFive)))) c₆, ?_⟩
  intro bound5 hc₀ windowProfileFamily2 upperExponent c B
  have hc := le_trans (le_max_left _ _) hc₀
  have hCSixLeBound : c₆ ≤ bound5 := le_trans (le_max_right _ _) hc₀
  have hc₁ : c₁ ≤ bound5 := le_trans (le_max_left _ _) hc
  have hc₂ : c₂ ≤ bound5 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ bound5 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc₄ : c₄ ≤ bound5 := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  have hCFiveLeBound : cFive ≤ bound5 := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  obtain ⟨x₁, k₁⟩ := h₁ bound5 hc₁ windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, k₂⟩ := h₂ bound5 hc₂ windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, k₃⟩ := h₃ bound5 hc₃ windowProfileFamily2 upperExponent c B
  obtain ⟨x₄, k₄⟩ := h₄ bound5 hc₄ windowProfileFamily2 upperExponent c B
  obtain ⟨x₅, hXFive⟩ := h₅ bound5 hCFiveLeBound windowProfileFamily2 upperExponent c B
  obtain ⟨x₆, hXSix⟩ := h₆ bound5 hCSixLeBound windowProfileFamily2 upperExponent c B
  refine ⟨max (max 1 (max x₁ (max x₂ (max x₃ (max x₄ x₅))))) x₆, ?_⟩
  intro Support2 R hx₀ X blockPoints hJAux δ
  have hx := le_trans (le_max_left _ _) hx₀
  have hXSixLeX : x₆ ≤ Support2.x := le_trans (le_max_right _ _) hx₀
  have hxs : max x₁ (max x₂ (max x₃ (max x₄ x₅))) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hx₁ : x₁ ≤ Support2.x := le_trans (le_max_left _ _) hxs
  have hx₂ : x₂ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxs
  have hx₃ : x₃ ≤ Support2.x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxs
  have hXFourLeX : x₄ ≤ Support2.x := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  have hXFiveLeX : x₅ ≤ Support2.x := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  haveI := Support2.qNeZero
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.hQPrime.ne_zero⟩
  obtain ⟨hDeltaPos, hYPos3, hYLe, hZPos4, hDensLe, hOneLeZ, hZLe, hrange, hHeightBound, hdist, hRhoIneq, hRhoAux⟩ := k₃ Support2 R hx₃
  obtain ⟨hStepLe, hSecondStepLe, hc1, hCBound⟩ := hXFive Support2 R hXFiveLeX X blockPoints hJAux
  obtain ⟨-, -, -, hT, hA, -⟩ := hXSix Support2 R hXSixLeX
  obtain ⟨hsplit, hN, -⟩ := OutputSplit.projectedShift_eq_split_and_polar R X blockPoints hJAux hT hA
  obtain ⟨y, hyR, hYStep⟩ := k₁ Support2 R hx₁ X blockPoints hJAux
  obtain ⟨z, hZStep, hZAux⟩ := k₂ Support2 R hx₂ X blockPoints hJAux
  obtain ⟨u, hUFirst, hUSecond, hud⟩ := OutputSplit.exists_rat_approx_of_polar_sum Support2.w hyR hZStep hOneLeZ hZLe (hsplit ▸ hN) hYStep hZAux hDeltaPos hYPos3
  obtain ⟨hChainAux, hAFirst, hAn, hAAux⟩ := k₄ Support2 R hXFourLeX (OutputSplit.LevelState R X blockPoints) hStepLe hc1 1 le_rfl hOneLeZ (OutputSplit.inverseSupportScale R)
    hZPos4 hDensLe
  obtain ⟨y2, hYTwoFirst, h2n, hYTwoAux⟩ := k₄ Support2 R hXFourLeX (OutputSplit.pairedResidueFamily R X blockPoints) hSecondStepLe hCBound ((Support2.x ^ 10).toNNReal) hRhoIneq hRhoAux
    (OutputSplit.inverseSupportScale R) hZPos4 hDensLe
  refine ⟨u, hChainAux, y2, ⟨?_, ?_, ?_⟩, ⟨?_, hAn, ?_⟩, ⟨?_, h2n, hYTwoAux⟩⟩
  · refine ZeroEstimates.Field.Ext.IsRat.mono hUFirst hrange ?_
    linarith
  · exact le_trans hUSecond hYLe
  · rw [hsplit]; exact le_trans hud hdist
  · exact hAFirst
  · rw [one_smul] at hAAux; exact hAAux
  · exact hYTwoFirst

end ZetaTheory
