/- Reading edition
Shows that after joining with the partition of an independent variable, the cone of a
nondegenerate family is unchanged when each coordinate is scaled by a unit and shifted by
a function of that variable.
-/

module
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}

theorem cone_affine_twist_add_partition_eq {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsDecreasingProfile n (a α)) (h1 : ∀ α, ∀ μ ∈ admissibleInterval p, a α 0 μ ≤ 1) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : SampleDomain → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E)
    (hi : Indep E Z) :
    Cone.coneSum2 S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ partitionValue W Z =
      Cone.coneSum2 S n a E ⊞₂ partitionValue W Z := by
  classical
  obtain ⟨hEquivCondition, hi'⟩ := hi.shearMatrix hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := shift_eq_of_le_partition (Cone.cone_sum_equivariant_polar S ha).eqv (Cone.cone_sum_le_scaled_partition S ha h1) hEquivCondition hi' fun d α => κ α d
  have hCoordNondegenerate : ∀ α, Uniform2 fun ω => E ω α := fun α =>
    hE.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have hUnitActionEq : Cone.coneSum2 S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.coneSum2 S n a E :=
    finsetBoxSum_congr fun α _ => Cone.layered_digit_sum_mul_unit S (ha α) (u α) (hCoordNondegenerate α)
  rw [hUnitActionEq, one_smul] at key
  exact key

end ZeroEstimates.Field
