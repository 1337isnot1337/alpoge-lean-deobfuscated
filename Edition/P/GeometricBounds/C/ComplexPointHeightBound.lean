/- Reading edition
Derives a height bound for complex points using lift inequalities 3^G(g+1) ≤ G′ g, exp n ≤
3ⁿ, and that the prime factor product of an integer is at least 1.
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

namespace derive_complex_point_bound

lemma three_pow_growth_succ_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 3 ^ G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hLinearGrowth⟩, CanMatch⟩ := hL
  have hGrowthLe3 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) (b + 2)) (hLinearGrowth b)
  have auxiliaryBlockCompatibility : id ≤ G := fun b => le_trans (by simp) (hGrowthLe3 b)
  have h3 : ∀ b, 3 ^ b ≤ G b := by
    intro b
    refine le_trans ?_ (hLinearGrowth b)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · norm_num
    · exact le_trans (Nat.pow_le_pow_left (by omega) b)
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hA : G (g + 1) ≤ G (G g) := hmono (by have := hGrowthLe3 g; omega)
  have hB : G (G (G g)) ≤ G^[99] g := by
    have := Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (show 3 ≤ 99 by norm_num) g
    simpa [Function.iterate_succ_apply'] using this
  calc 3 ^ G (g + 1) ≤ 3 ^ G (G g) := Nat.pow_le_pow_right (by norm_num) hA
    _ ≤ G (G (G g)) := h3 _
    _ ≤ G^[99] g := hB
    _ ≤ G' g := CanMatch g

lemma exp_nat_le_three_pow2 (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  have h := Real.exp_one_lt_d9
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) n

lemma one_le_prime_factor_prod (m : ℤ) : 1 ≤ radical3 m :=
  Finset.one_le_prod₀ fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

end derive_complex_point_bound

theorem derive_complex_point_bound : RootsHeightToScaledRootDifference := by
  intro G G' hL hP g d third_joint_of_generation_and_bounds f N q hd hD hN hq hw hOneLeZ2 hLt topGram hz2
  have hDivEq2 := hP (g + 1) d (by omega)
  set ε' : ℝ := 1 / (((g + 1 : ℕ) : ℝ) + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have hUpperBound12 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from
        RingHom.ext_int _ _, ← Polynomial.map_map]
    exact SplittingField.splits _
  have hb := ArithmeticModel.complex_bound_reduction.bound discr_root_formula finite_place_facts ε'
    (G (g + 1) : ℝ) hε0 f N q (fun hFixedSmul α => hDivEq2 ℚ E (by simp) hFixedSmul α) hD hN hq (hw E) hs
    hOneLeZ2 topGram hLt hz2
  refine hb.trans ?_
  have hMemRadical := derive_complex_point_bound.one_le_prime_factor_prod (f.leadingCoeff * f.discr)
  have hExp : Real.exp (G (g + 1) : ℝ) ≤ (G' g : ℝ) := by
    refine (derive_complex_point_bound.exp_nat_le_three_pow2 _).trans ?_
    exact_mod_cast derive_complex_point_bound.three_pow_growth_succ_le_lift hL g
  have hPowBound8 : radical3 (f.leadingCoeff * f.discr) ^ (1 + ε') ≤
      radical3 (f.leadingCoeff * f.discr) ^ (1 + 1 / ((g : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hMemRadical (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  exact mul_le_mul hExp hPowBound8 (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
