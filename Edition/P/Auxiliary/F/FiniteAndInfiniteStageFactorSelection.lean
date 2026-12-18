/- Reading edition
Chooses coneAtPlace for each finite or infinite place. Proves ConeAxioms for
admissible places and defines the pairing for the distinguished infinite place.
-/

module

public import P.Auxiliary.F.FinitePlaceUltralimitModel
public import P.Auxiliary.I.InfiniteDepthConeExistence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace AdmissibleModelData
variable {R : GrowthScale} (S : AdmissibleModelData R)
def coneAtPlace : Place2 → S.CATZeroModel
  | .fin u => (S.exists_finite_place_model u).choose
  | .inf u => (S.exists_inf_coneData u).choose
def point2 (u : ℕ → ℕ) : S.LocalSequence → (S.coneAtPlace (.fin u)).B := (S.exists_finite_place_model u).choose_spec.choose
theorem finite_stage_factor_spec {u} (h : (Place2.fin u).IsAdmissiblePlace R) : PrimeWeightedRealization u
    (S.coneAtPlace (.fin u)) (S.point2 u) :=
  ((S.exists_finite_place_model u).choose_spec.choose_spec h).2
theorem infinite_stage_factor_spec {u} (h : (Place2.inf u).IsAdmissiblePlace R) : LaurentAndBoxEstimates u
    (S.coneAtPlace (.inf u)) := ((S.exists_inf_coneData u).choose_spec h).2
theorem coneAxioms_of_isAdmissiblePlace : ∀ {𝔭 : Place2}, 𝔭.IsAdmissiblePlace R → (S.coneAtPlace 𝔭).ConeAxioms
  | .fin u, h => ((S.exists_finite_place_model u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.exists_inf_coneData u).choose_spec h).1
def u₀ (R : GrowthScale) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def logRatioPairing (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.coneAtPlace (.inf (u₀ R))).busemannSlope y
  ((S.coneAtPlace (.inf (u₀ R))).ν ((R.budget fun i => Real.log (c i / a i)).toNNReal • z))
end AdmissibleModelData

end AuxiliaryTheory.GrowthScaleModels
