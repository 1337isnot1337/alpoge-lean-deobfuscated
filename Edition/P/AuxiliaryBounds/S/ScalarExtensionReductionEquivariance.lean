/- Reading edition
Shows that reducing submodules of an equivariant scalar extension modulo a prime commutes
with the action of the finite renaming group on both models.
-/

module
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.ZeroEstimates.R.RegularRepresentationAlgebra

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace ScalarExtensionData2
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P)

theorem reduceSub_act (g : finiteRenamingGroup CoordSlot) (S : DimensionMeasure.W.M.Sub κ) :
    DimensionMeasure.reduceSub2 ω ι ((DimensionMeasure.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (DimensionMeasure.reduceSub2 ω ι S) := by
  simp only [ScalarExtensionData2.reduceSub2]
  rw [DimensionMeasure.naturality2, A.map_renaming_eq_action, ((A.res P).act.hom g).mapComm]

end ScalarExtensionData2

end ZeroEstimates.Field
