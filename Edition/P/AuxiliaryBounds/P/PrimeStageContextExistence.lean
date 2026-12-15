/- Reading edition
Assuming band approximants exist, produces a threshold above any given constant such that
for all larger constants, sphere cap input data guarantee a nonempty prime stage context.
-/

module
public import P.AuxiliaryBounds.P.PrimeStageContextStructure
public import P.AuxiliaryBounds.C.CompatibleRescalingExistence
public import P.AuxiliaryBounds.S.SphereCapExtensionExistence
public import P.AuxiliaryBounds.C.CutoffCertificateConstants
public import P.AuxiliaryBounds.F.FieldApproximationBoundTransport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_component_data_of_band (hH : BandApproximantExists L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ cFThreshold : ℕ, c₂ ≤ cFThreshold ∧ ∀ cF : ℕ, cFThreshold ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    Nonempty (PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps) := by
  obtain ⟨lowerThreshold, hCLarge, hL⟩ := sphere_cap_extension_exists hH c₂ hc₂
  obtain ⟨auxiliaryOffset, hConstBound, hC⟩ := exists_cutoff_certificates hH c₂ hc₂
  refine ⟨max lowerThreshold auxiliaryOffset, le_trans hCLarge (le_max_left _ _), ?_⟩
  intro cF hcF
  obtain ⟨cS, hS⟩ := exists_compatible_rescaling (L := L) c₂ cF (by omega)
  obtain ⟨c₁, hL'⟩ := hL cF (le_trans (le_max_left _ _) hcF)
  obtain ⟨c₃, hC'⟩ := hC cF (le_trans (le_max_right _ _) hcF)
  refine ⟨max cS (max c₁ c₃), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp
  have hCSLeC : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨sc₂, hI⟩ := hS w sc g (Setup2.HasBalancedWitness.mono w hCSLeC hyp.hGood14) hyp.eta
  obtain ⟨lv⟩ := hL' c hc₁ w sc g σ κ iA tA S q J Θ X V Ps s hyp sc₂ hI
  have hK := hC' c hc₃ w sc g σ κ iA tA S q J Θ X V Ps s hyp sc₂ hI
  choose K hK using hK
  exact ⟨⟨sc₂, hI, lv, K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩

end ZeroEstimates.Field.Quantitative2.LowerBound
