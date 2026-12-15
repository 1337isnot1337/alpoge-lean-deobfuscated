/- Reading edition
Verifies ring-homomorphism compatibility of the block matrix of two identities and relates
the growth rate of an intersection of shifted Frobenius lifts to a module dimension.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.ZeroEstimates.C.ConstraintOperatorMapAndAdjunction
public import P.Auxiliary.L.LatticeGrowthRateViaShifts
public import P.Auxiliary.R.RelativeRankModularIdentity
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}

theorem map_fromCols_one_one2 {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) (κ : Type) [DecidableEq κ] :
    (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) : Matrix κ (κ ⊕ κ) O).map f =
      Matrix.fromCols (1 : Matrix κ κ K) (1 : Matrix κ κ K) := by
  ext i j
  rcases j with j | j <;> simp [Matrix.one_apply]

theorem dim_reduction_inf (Z : ReductionData6 B ι R) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : M.Sub κ) :
    FiniteRankModel.size2 (M := R) (Z.red S ⊔ Z.red S') = B.T.growthRate (B.placeImage S ⊔ B.placeImage S') := by
  have h := Z.mapPreimage (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ))) (S.blockSum S')
  rw [Z.red_add, B.blockSum3, B.constraintOp_intCast_eq_map, map_fromCols_one_one2, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_blockSum_fromCols,
    SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2] at h
  exact h

theorem growth_rate_inf_frobenius_lifts_eq_dim (Z : ReductionData6 B ι R) {κ : Type} [Fintype κ] (S S' : M.Sub κ) :
    B.T.growthRate (B.T.joinShiftedUnit 1 (B.placeImage S) ⊓ B.T.joinShiftedUnit 1 (B.placeImage S')) = FiniteRankModel.size2 (M := R) (Z.red S ⊓ Z.red S') := by
  classical
  have hX := B.pure2 S
  have hY := B.pure2 S'
  have hFrobLeS : B.placeImage S ≤ B.T.o.pow κ := hX.1.2.1
  have hFrobLeSPrime : B.placeImage S' ≤ B.T.o.pow κ := hY.1.2.1
  have hRelSNeTop := RelShift.rel_tensor_pow_ne_top hFrobLeS zero_le_one
  have hRelSPrimeNeTop := RelShift.rel_tensor_pow_ne_top hFrobLeSPrime zero_le_one
  have hRelSupNeTop := RelShift.rel_tensor_pow_ne_top (sup_le hFrobLeS hFrobLeSPrime) zero_le_one
  have hm := B.T.rel_add_rel_eq_rel_sup_add_rel_inf (A := B.T.joinShiftedUnit 1 (B.placeImage S)) (a := B.T.scale2 1 (B.T.o.pow κ))
    (B := B.T.joinShiftedUnit 1 (B.placeImage S')) (b := B.T.scale2 1 (B.T.o.pow κ)) le_sup_right le_sup_right
  have hj : B.T.joinShiftedUnit 1 (B.placeImage S) ⊔ B.T.joinShiftedUnit 1 (B.placeImage S') =
      (B.placeImage S ⊔ B.placeImage S') ⊔ B.T.scale2 1 (B.T.o.pow κ) := by
    simp only [Closed2.joinShiftedUnit]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [Closed2.joinShiftedUnit, MeasuredSystem.rel_sup_left] at hm
  have hRelNeTop : B.T.rel (B.T.joinShiftedUnit 1 (B.placeImage S) ⊓ B.T.joinShiftedUnit 1 (B.placeImage S')) (B.T.scale2 1 (B.T.o.pow κ)) ≠ ⊤ := by
    intro htop
    simp only [Closed2.joinShiftedUnit] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨hRelSNeTop, hRelSPrimeNeTop⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add hRelSNeTop hRelSPrimeNeTop, ENNReal.toReal_add hRelSupNeTop (by simpa only [Closed2.joinShiftedUnit] using hRelNeTop)] at hr
  have hl := FiniteRankModel.dim_sup_add_dim_inf (M := R) (Z.red S) (Z.red S')
  rw [dim_reduction_inf Z S S', Z.dim_red, Z.dim_red] at hl
  simp only [Closed2.growthRate, Closed2.joinShiftedUnit] at hX hY hl ⊢
  linarith [hX.2, hY.2]

end ZeroEstimates.Field.IntegralModelData
