/- Reading edition
Bounds the radical of a nonzero polynomial discriminant by its reduced discriminant size
and uses growth iteration to transfer estimates to monic polynomials.
-/

import P.GeometricBounds.R.RadicalSizeMahlerEstimates
import P.GeometricBounds.B.BinaryFormRootDistanceProduct
import P.GeometricBounds.B.BinaryFormShiftNormalization
import P.GeometricBounds.G.GaloisDifferenceHeightBound
import P.GeometricBounds.I.IntegerPointEstimateReduction
import P.GeometricBounds.C.ComplexRootDistanceBound
import P.GeometricBounds.R.RootSeparationViaNonarchPlaces
import P.GeometricBounds.M.MonicSeparationReduction
import P.GeometricBounds.R.RationalApproximationLowerBound
import P.GeometricBounds.B.BinaryFormRadicalReduction
import P.GeometricBounds.U.UniformAbcToThueBound
import P.GeometricBounds.H.HomogenizedRootTransform
import P.GeometricBounds.N.NonarchimedeanRootBounds
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.D.DifferentIdealDiscriminantBound
import P.GeometricBounds.G.GoodReductionFromMonicIntegrality
import P.GeometricBounds.U.UnramifiedFromSeparatedIntegralRoots
import P.GeometricBounds.R.RootHeightBoundFromValuations
import P.GeometricBounds.T.ThueToSuperellipticHeightBound
import P.AbelianHeights.R.RootDiscriminantBoundAssembly
import P.GeometricBounds.U.UniformArithmeticBoundReductions

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module Polynomial ArithmeticCore.V.Vojta
open ArithmeticModel

namespace monic_bound_transfer

theorem growth_le_iterate_ninety_nine {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : G b ≤ G^[99] b := by
  have auxiliaryBlockCompatibility : id ≤ G := fun x => by
    have h1 : x ≤ (x + 2) ^ (x + 2) :=
      le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by omega) _)
    exact le_trans h1 (hG.2 x)
  rw [Function.iterate_succ_apply']
  exact hG.1 (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 b)

theorem radical_discr_le_reduced_size (f : ℤ[X]) (hdisc : f.discr ≠ 0) : radical3 f.discr ≤ reducedDiscriminantSize f := by
  have hOneLeRad : 1 ≤ radical3 f.discr := ArithmeticModel.one_le_radical f.discr
  have hRadiusBound9 : radical3 f.discr ≤ |(f.discr : ℝ)| := ArithmeticModel.radical_le_abs f.discr hdisc
  have hNatAbsLe : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have hExp : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  unfold reducedDiscriminantSize
  apply le_min hRadiusBound9
  have := Real.one_le_rpow hNatAbsLe hExp
  nlinarith

end monic_bound_transfer

theorem monic_bound_transfer : RootSeparationToMonicSeparation := by
  intro G G' hL hD g d third_joint_of_generation_and_bounds f hm hdeg hdisc α hα β hβ
  have h1 := (hD g d third_joint_of_generation_and_bounds f hdeg hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  set ε : ℝ := 1 / ((g : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have computable_bound_principle := monic_bound_transfer.radical_discr_le_reduced_size f hdisc
  have hOneLeRad : 1 ≤ radical3 f.discr := ArithmeticModel.one_le_radical f.discr
  have hdb : 0 < reducedDiscriminantSize f := lt_of_lt_of_le (by linarith) computable_bound_principle
  have hGLePow : ((G g : ℕ) : ℝ) ≤ ((G' g : ℕ) : ℝ) := by
    exact_mod_cast le_trans (monic_bound_transfer.growth_le_iterate_ninety_nine hL.1 g) (hL.2 g)
  calc ‖α - β‖ ≤ (G g : ℝ) * reducedDiscriminantSize f * radical3 f.discr ^ ε := h1
    _ ≤ (G' g : ℝ) * reducedDiscriminantSize f * radical3 f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGLePow hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ (G' g : ℝ) * reducedDiscriminantSize f * reducedDiscriminantSize f ^ ε := by
        gcongr
    _ = (G' g : ℝ) * reducedDiscriminantSize f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
