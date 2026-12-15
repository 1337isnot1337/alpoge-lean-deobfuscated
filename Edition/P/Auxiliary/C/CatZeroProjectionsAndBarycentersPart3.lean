/- Reading edition
Defines nearest-point projection onto closed convex sets and weighted barycenters in
complete CAT(0) spaces via existence of points satisfying the corresponding quadratic
comparison inequalities, and introduces compatible projection systems.
-/

module

public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2
import P.Auxiliary.U.UniformlyConvexMinimization

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem exists_projection (K : Set X) (x : X) : ∃ p : X, ClosedConvexSet K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  WeightedAverage.exists_projection K x
def proj (K : Set X) (x : X) : X := (exists_projection K x).choose
theorem exists_weighted_barycenter {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  WeightedAverage.exists_weighted_barycenter s w x
def weightedBarycenter {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (exists_weighted_barycenter s w x).choose
structure ProjectionCompatibleFamily {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, ClosedConvexSet (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  proj_mem : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end CompleteCATZeroSpace

end AuxiliaryTheory
