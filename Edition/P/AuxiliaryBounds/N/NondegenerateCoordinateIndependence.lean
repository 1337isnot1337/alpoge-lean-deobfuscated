/- Reading edition
Shows that each coordinate of a nondegenerate family is nondegenerate and independent of
the remaining coordinates paired with an independent variable.
-/

module
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZeroEstimates.Field.Quantitative2.CoordinateIndependence
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

theorem nondegenerate_eval {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    {V : ∀ α, SampleDomain → Θ α} (hV : Uniform2 fun o α => V α o) (a : κ) : Uniform2 (V a) :=
  (nondegenerate_family_iff.mp hV).1 a

theorem indep_component_pair_complement {Γ₁ : Type} {W₁ : SampleDomain → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, SampleDomain → Θ α} (hV : Uniform2 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (pair2 W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : Uniform2 (pair2 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    Locality.nondegenerate_comp_equiv hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (nondegenerate_pair_iff.mp hsplit).2.2
  have h : Indep W₁ (pair2 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (Locality.factors_through_self W₁)).symm
  exact (h.box_assoc2 h').2

end ZeroEstimates.Field.Quantitative2.CoordinateIndependence
