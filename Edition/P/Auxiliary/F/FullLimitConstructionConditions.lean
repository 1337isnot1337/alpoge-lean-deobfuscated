/- Reading edition
Defines agreement between disjoint-copy powers and list sums for adapted paths and
matrices with standard basis columns. Adds this law for J and prime Δ ℓ and Gaussian
quadrant sizes for step intersections. Defines ultrafilter convergence on weighted copies.
-/

module

public import P.Auxiliary.A.AdaptedModelLimitConstruction
public import P.Auxiliary.W.WeightedPlanarCentralLimitTheorem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

def RespectsPathPowers (f : Functional CoordSlot) : Prop :=
  ∀ {m : ℕ} (c : DisjointCopySystem m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → PartitionPath CoordSlot) (β : κ → ℝ), HasStandardBasisColumns v → (∀ i j, (x i j).AdaptedTo (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => PartitionPath.listSum2 (List.ofFn (x i)), β⟩

structure Full2 extends LimitConstruction where
  normal : ∀ x x' : PartitionPath CoordSlot, x.IsFinitelyAdapted → x'.IsFinitelyAdapted → ∃ p q r, ∀ a b,
    FiniteRankModel.relativeDimension (M := M) ((F x).step a ⊓ (F x').step b) = gaussianQuadrant p q r a b
  hJRespectsPowers : RespectsPathPowers J
  hPrimeDelta : ∀ ℓ, ℓ.Prime → RespectsPathPowers (Δ ℓ)

namespace LimitConstruction
variable (P : LimitConstruction) (W : ℕ → SystemTransform) (𝒰 : Ultrafilter ℕ)
def SchemeValuesConverge (J : Functional CoordSlot) (Δ : ℕ → Functional CoordSlot) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme CoordSlot ρ κ), s.IsStandard PartitionPath.IsFinitelyAdapted →
    Tendsto (fun i => P.J (s.mapPaths (W i).weightedCopies)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.mapPaths (W i).weightedCopies)) 𝒰 (𝓝 (Δ ℓ s))
end LimitConstruction

end AuxiliaryTheory
