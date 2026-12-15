/- Reading edition
Shows integer matrix casts commute with stacked identity blocks, and that lift
intersections match reduction dimensions, which yields the centered-reduction place bound.
-/

module

public import P.ZeroEstimates.F.FrobeniusLiftGrowthUnderIntegerMaps
public import P.AuxiliaryBounds.C.ClosedSaturationLengthBounds
public import P.Auxiliary.L.LatticeGrowthRateViaShifts
public import P.Auxiliary.R.RelativeRankModularIdentity
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

theorem int_matrix_cast_from_cols_one (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    intMatrixCast K (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols (1 : Matrix ι ι K) (1 : Matrix ι ι K) := by
  ext i j
  rcases j with j | j <;> simp [intMatrixCast, Matrix.one_apply] <;> split_ifs <;> simp

theorem dim_lift_sub_le (A : ArithmeticModel) (P : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (S S' : A.M.Sub ι) :
    FiniteRankModel.size2 (M := (A.res P).M) (A.red P S ⊔ A.red P S') = (A.pl P).T.growthRate (A.placeImage P S ⊔ A.placeImage P S') := by
  have h := dim_growth_frobenius_map_comparison P (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (S.blockSum S')
  rw [A.red_add, A.blockSum3, int_matrix_cast_from_cols_one, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_blockSum_fromCols,
    SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2] at h
  exact h

theorem lift_intersection_matches_reduction_dim (A : ArithmeticModel) : LiftIntersectionMatchesReductionDim A := by
  classical
  intro P ι _ S S'
  have hX := A.pure2 P S
  have hY := A.pure2 P S'
  have hFrobSLePow : A.placeImage P S ≤ (A.pl P).T.o.pow ι := hX.1.2.1
  have hFrobSPrimeLePow : A.placeImage P S' ≤ (A.pl P).T.o.pow ι := hY.1.2.1
  have hRelSNeTop := RelShift.rel_tensor_pow_ne_top hFrobSLePow zero_le_one
  have hRelSPrimeNeTop := RelShift.rel_tensor_pow_ne_top hFrobSPrimeLePow zero_le_one
  have hRelSupNeTop := RelShift.rel_tensor_pow_ne_top (sup_le hFrobSLePow hFrobSPrimeLePow) zero_le_one
  have hm := (A.pl P).T.rel_add_rel_eq_rel_sup_add_rel_inf (A := (A.pl P).T.joinShiftedUnit 1 (A.placeImage P S))
    (a := (A.pl P).T.scale2 1 ((A.pl P).T.o.pow ι)) (B := (A.pl P).T.joinShiftedUnit 1 (A.placeImage P S'))
    (b := (A.pl P).T.scale2 1 ((A.pl P).T.o.pow ι)) le_sup_right le_sup_right
  have hj : (A.pl P).T.joinShiftedUnit 1 (A.placeImage P S) ⊔ (A.pl P).T.joinShiftedUnit 1 (A.placeImage P S') =
      (A.placeImage P S ⊔ A.placeImage P S') ⊔ (A.pl P).T.scale2 1 ((A.pl P).T.o.pow ι) := by
    simp only [Closed2.joinShiftedUnit]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [Closed2.joinShiftedUnit, MeasuredSystem.rel_sup_left] at hm
  have hRelInf : (A.pl P).T.rel ((A.pl P).T.joinShiftedUnit 1 (A.placeImage P S) ⊓ (A.pl P).T.joinShiftedUnit 1 (A.placeImage P S'))
      ((A.pl P).T.scale2 1 ((A.pl P).T.o.pow ι)) ≠ ⊤ := by
    intro htop
    simp only [Closed2.joinShiftedUnit] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨hRelSNeTop, hRelSPrimeNeTop⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add hRelSNeTop hRelSPrimeNeTop, ENNReal.toReal_add hRelSupNeTop (by simpa only [Closed2.joinShiftedUnit] using hRelInf)] at hr
  have hl := FiniteRankModel.dim_sup_add_dim_inf (M := (A.res P).M) (A.red P S) (A.red P S')
  rw [dim_lift_sub_le A P S S', A.dim_red, A.dim_red] at hl
  simp only [Closed2.growthRate, Closed2.joinShiftedUnit] at hX hY hl ⊢
  linarith [hX.2, hY.2]

theorem place_bound_by_centered_reduction (A : ArithmeticModel) : PlaceBoundByCenteredReduction A :=
  pairing_bound_of_dimension_identity (lift_intersection_matches_reduction_dim A)

end ZeroEstimates
