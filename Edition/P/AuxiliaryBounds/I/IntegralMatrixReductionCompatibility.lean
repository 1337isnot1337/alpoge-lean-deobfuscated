/- Reading edition
Proves a block matrix identity for reducing integral matrix actions and derives
containment of the mapped reduced subspace in the reduction of its image.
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


namespace SubmoduleMap

theorem blockDiagonal_mul_reg_cast {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    blockDiagonalMatrix ω ι κ' * intMatrixCast (algClosureZMod P) (reg2 ω t) = t.map ι * blockDiagonalMatrix ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : algClosureZMod P) = ι x := by
    intro x
    conv_rhs => rw [← ω.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, blockDiagonalMatrix, intMatrixCast, Matrix.map_apply, reg2, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k']
  · simp only [if_true, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, map_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

end SubmoduleMap

namespace ScalarExtensionData2
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P)

theorem map_reduce_sub_le_reduce_sub_map (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : DimensionMeasure.W.M.Sub κ) :
    (DimensionMeasure.reduceSub2 ω ι S).map (t.map ι) ≤ DimensionMeasure.reduceSub2 ω ι (S.map (toF t)) := by
  have hFirstCondition := (A.red_shift_bounds P (reg2 ω t) (DimensionMeasure.e κ S)).1
  have hF : reg2 b (toF t) = intMatrixCast ℚ (reg2 ω t) := reg_toF_eq_map_intCast ω b hb t
  unfold ScalarExtensionData2.reduceSub2
  rw [DimensionMeasure.e_map, hF, SubmoduleModel.Sub.map_map2, ← SubmoduleMap.blockDiagonal_mul_reg_cast, ← SubmoduleModel.Sub.map_map2]
  exact SubmoduleModel.Sub.map_mono2 _ hFirstCondition

end ScalarExtensionData2

end ZeroEstimates.Field
