/- Reading edition
Defines the action of a renaming group element on local point data through stage factors,
and shows pairings, adjusted distances and support weights are invariant under this
action.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

def actOnPointData (ν : h.LocalPointData) (t : Place2 L → h.W.M.F) (γ : RenamingGroup) : h.LocalPointData where
  supp := ν.supp
  n p := (h.stageFactor p).nu2 (γ • t p)
  volume3 p := ((h.stageFactor p).center_properties (γ • t p) (γ • t p)).2.1

theorem action_compatibility2 (p : Place2 L) (γ : RenamingGroup) (u t : h.W.M.F) :
    (h.stageFactor p).b (γ • u) ((h.stageFactor p).nu2 (γ • t)) = (h.stageFactor p).b u ((h.stageFactor p).nu2 t) := by
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, h.nu_action p γ t, h.pairing_action_invariant p γ u]

theorem adjustedD_act_eq (ν : h.LocalPointData) (t : Place2 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.stageFactor p).nu2 (t p))
    (γ : RenamingGroup) {y : h.W.M.F} (hy : h.isFiniteBasic y) : h.adjustedD (actOnPointData h ν t γ) (γ • y) = h.adjustedD ν y := by
  have hH : h.negativeDegreeIntegral (γ • y) = h.negativeDegreeIntegral y := by
    rw [EquivariantModel.smul_eq_actOn]
    exact h.height_modularAction γ hy
  have hs : ∑ p ∈ (actOnPointData h ν t γ).supp, h.logPrimeWeight p * (h.stageFactor p).b (γ • y) ((actOnPointData h ν t γ).n p) =
      ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [show (actOnPointData h ν t γ).n p = (h.stageFactor p).nu2 (γ • t p) from rfl, ht p hp, action_compatibility2 h p γ y (t p)]
  rw [LocalExpansionData.adjustedD, LocalExpansionData.adjustedD, hH, hs]

theorem supportWeight_act_eq (ν : h.LocalPointData) (t : Place2 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.stageFactor p).nu2 (t p))
    (γ : RenamingGroup) : h.supportWeight (actOnPointData h ν t γ) = h.supportWeight ν := by
  rw [LocalExpansionData.supportWeight, LocalExpansionData.supportWeight]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : dist ((h.localAction p).actOnChains γ ((h.stageFactor p).nu2 (t p))) ImportedChain.o = dist ((h.stageFactor p).nu2 (t p)) ImportedChain.o := by
    conv_lhs => rw [← (h.localAction p).actOnChains_origin γ]
    exact ((h.localAction p).isometry_actOnChains γ).dist_eq _ _
  rw [show (actOnPointData h ν t γ).n p = (h.stageFactor p).nu2 (γ • t p) from rfl, ht p hp, EquivariantModel.smul_eq_actOn,
    h.nu_action p γ (t p)]
  exact congrArg (fun r => h.logPrimeWeight p * r) e

end ZeroEstimates.Field.Quantitative2.admissibleDefect
