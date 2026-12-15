/- Reading edition
Establishes basic coordinate, modular reduction, and supremum-norm bounds for the integer
lift of a residue tuple with respect to an integral basis.
-/

module

public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds.CarryArith
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem repr_integer_lift_apply5 (b : Module.Basis D ℤ O) {n : ℕ} (x : ResidueVector D n) (j : D) :
    b.repr (ZeroEstimates.Field.lift2 b x) j = ((x j).val : ℤ) := by
  unfold ZeroEstimates.Field.lift2
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem coordReduce_integerLift (b : Module.Basis D ℤ O) {n : ℕ} (a : ℕ) (x : ResidueVector D n) :
    coordReduce b a (ZeroEstimates.Field.lift2 b x) = fun k => (((x k).val : ℕ) : ZMod a) := by
  funext k
  simp only [coordReduce, repr_integer_lift_apply5]
  push_cast
  rfl

theorem max_coord_abs_integer_lift_le3 (b : Module.Basis D ℤ O) {s : ℕ} [NeZero s] (x : ResidueVector D s) : maxCoordAbs b (ZeroEstimates.Field.lift2 b x) ≤ s := by
  unfold maxCoordAbs
  refine Finset.sup_le fun k _ => ?_
  rw [repr_integer_lift_apply5, Int.natAbs_natCast]
  exact (ZMod.val_lt (x k)).le

end ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds.CarryArith

end
