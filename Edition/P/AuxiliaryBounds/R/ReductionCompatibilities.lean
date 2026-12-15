/- Reading edition
Shows that reducing submodule systems modulo a prime through a ring map commutes with the
renaming group action and block sums, is monotone under matrix maps, and matches extension
of scalars.
-/

module
public import P.AuxiliaryBounds.S.ScalarExtensionReductionEquivariance
public import P.AuxiliaryBounds.S.ScalarExtensionReductionOnUnit
public import P.AuxiliaryBounds.I.IntegralMatrixReductionCompatibility
public import P.AuxiliaryBounds.B.BlockSumSelectionMatrices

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

theorem reduceSub_compatibilities (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* algClosureZMod P) :
    (∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ] [DecidableEq κ] (S : DimensionMeasure.W.M.Sub κ),
      DimensionMeasure.reduceSub2 ω ι ((DimensionMeasure.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (DimensionMeasure.reduceSub2 ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : DimensionMeasure.W.M.Sub κ)
      (S' : DimensionMeasure.W.M.Sub κ'), DimensionMeasure.reduceSub2 ω ι (S.blockSum S') = (DimensionMeasure.reduceSub2 ω ι S).blockSum (DimensionMeasure.reduceSub2 ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : DimensionMeasure.W.M.Sub κ), (DimensionMeasure.reduceSub2 ω ι S).map (t.map ι) ≤ DimensionMeasure.reduceSub2 ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, DimensionMeasure.reduceSub2 ω ι (DimensionMeasure.ext Unit U) = A.red P U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    exact DimensionMeasure.reduceSub_act ω ι g S
  · intro κ κ' _ _ _ _ S S'
    exact DimensionMeasure.reduceSub_blockSum ω ι hb S S'
  · intro κ κ' _ _ _ _ t S
    exact DimensionMeasure.map_reduce_sub_le_reduce_sub_map ω ι hb t S
  · intro U
    exact DimensionMeasure.reduceSub_ext_eq_red ω ι U

end ScalarExtensionData2

end ZeroEstimates.Field
