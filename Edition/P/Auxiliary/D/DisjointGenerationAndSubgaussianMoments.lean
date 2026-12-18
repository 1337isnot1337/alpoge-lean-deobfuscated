/- Reading edition
Defines density and generation of filtrations by partitions.
HasGaussianEvenMomentBounds requires each even moment of the marginal to exist
and be at most (2k−1)!! times the norm raised to 2k.
-/

module

public import P.PrimeCoordinates.F.FixedConeProjectionsAndRenamingAverages

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

class EquivariantModel.IsDense {K : Type} [Field K] (W : EquivariantModel K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.approxClosure W.basicSubs ι = Set.univ
  exists_ne_zero_ne_one : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace PrimeCoordinates
variable {K : Type} [Field K] (W : EquivariantModel K) {Γ Δ : Type}

theorem smul_nnreal_comm : ∀ (g : RenamingGroup) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y := W.actOn_smul
instance : SMulCommClass RenamingGroup ℝ≥0 W.M.F := ⟨smul_nnreal_comm W⟩

def partitionValue (Z : SampleDomain → Γ) : W.M.F := W.F (PartitionPath.F (Setoid.ker Z))
def indexElement (I : Finset CoordSlot) : W.M.F := W.F (PartitionPath.negStep ⊤ I)
def CoordBlock.top (B : CoordBlock) : W.M.F := W.F (PartitionPath.F B.agreeOnRel)
def CoordBlock.neg2 (B : CoordBlock) : W.M.F := B.g • indexElement W B.I
def IsGenerated (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.approxClosure W.basicSubs Unit
def disjointGenerators (I : Finset CoordSlot) : Set (W.M.Sub Unit) := {U | ∃ I', Disjoint I I' ∧
    U ∈ supportedSteps PartitionPath.IsFinitelyAdapted W.F I'}
def IsDisjointGenerated (I : Finset CoordSlot) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop :=
    S ∈ W.M.approxClosure (disjointGenerators W I) ι
def StepsDisjointGenerated (I : Finset CoordSlot) (y : W.M.F) : Prop := ∀ t, IsDisjointGenerated W I (y.step t)
def CoordBlock.IsAdapted (B : CoordBlock) (y : W.M.F) : Prop := StepsDisjointGenerated W B.I (B.g⁻¹ • y)
def HasGaussianEvenMomentBounds {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) : Prop := ∀ k : ℕ,
    Integrable (fun t : ℝ => t ^ (2 * k)) x.marginalMeasure ∧
  ∫ t, t ^ (2 * k) ∂x.marginalMeasure ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm2 x ^ (2 * k)

end PrimeCoordinates
end AuxiliaryTheory
