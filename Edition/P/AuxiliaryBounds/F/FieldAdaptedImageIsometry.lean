/- Reading edition
Defines when a field element is the image of an adapted point and the property that stage
factors preserve distances between centered images of adapted points, then shows every
local expansion datum satisfies it.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def InAdaptedPathRange (h : LocalExpansionData L) (u : h.W.M.F) : Prop := ∃ x : PartitionPath CoordSlot, x.IsFinitelyAdapted ∧ h.W.F x = u

def AdaptedPathDistanceIdentity (h : LocalExpansionData L) : Prop :=
  ∀ (p : Place2 L) (x x' : PartitionPath CoordSlot), x.IsFinitelyAdapted → x'.IsFinitelyAdapted →
    dist ((h.stageFactor p).nu2 (h.W.F x)) ((h.stageFactor p).nu2 (h.W.F x')) = dist (h.W.F x).center2 (h.W.F x').center2

theorem adapted_path_distance_identity (h : LocalExpansionData L) : AdaptedPathDistanceIdentity h := fun p _ _ hx hx' =>
  h.dist_nu_eq_dist_centered p hx hx'

end ZeroEstimates.Field.Quantitative2
