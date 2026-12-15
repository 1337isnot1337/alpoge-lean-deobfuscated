/- Reading edition
Proves explicit size bounds for integer polynomials, bounding discriminant, roots, and
homogenized values by the size constant 2^((d+2)³) times powers of coefficient size.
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

namespace polynomial_size_bounds

theorem succ_le_size_const (d : ℕ) : (d : ℝ) + 1 ≤ ResidueVector d := by
  unfold ResidueVector
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ d ≤ 2 ^ (d + 2) ^ 3 := Nat.pow_le_pow_right (by norm_num)
    ((Nat.le_add_right d 2).trans (Nat.le_self_pow (by norm_num) _))
  exact_mod_cast h1.trans h2

theorem pair_factor_le_two_pow_twice_sq (d : ℕ) : discrBoundConst d ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
  unfold discrBoundConst
  have h : ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) ≤ ∏ _i : Fin d, (2 : ℝ) ^ d := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simp only [Fin.card_Ioi]; omega)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  calc (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (d * d)) ^ 2 := by
        gcongr
    _ = (2 : ℝ) ^ (2 * d ^ 2) := by rw [← pow_mul]; congr 1; ring

theorem discr_const_mul_pow_le (d : ℕ) :
    discrBoundConst d * ((d : ℝ) + 1) ^ (2 * d - 2) ≤ ResidueVector d := by
  have hK := pair_factor_le_two_pow_twice_sq d
  have h1 : (d : ℝ) + 1 ≤ 2 ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    exact_mod_cast this
  have hle : d * (2 * d - 2) ≤ 2 * d ^ 2 :=
    (Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans (le_of_eq (by ring))
  have h2 : ((d : ℝ) + 1) ^ (2 * d - 2) ≤ (2 : ℝ) ^ (2 * d ^ 2) := by
    calc ((d : ℝ) + 1) ^ (2 * d - 2) ≤ ((2 : ℝ) ^ d) ^ (2 * d - 2) := by gcongr
      _ = (2 : ℝ) ^ (d * (2 * d - 2)) := by rw [pow_mul]
      _ ≤ (2 : ℝ) ^ (2 * d ^ 2) := pow_le_pow_right₀ (by norm_num) hle
  have h4 : 4 * d ^ 2 ≤ (d + 2) ^ 3 := by nlinarith [Nat.zero_le d, Nat.zero_le (d * d * d)]
  unfold ResidueVector
  calc discrBoundConst d * ((d : ℝ) + 1) ^ (2 * d - 2)
      ≤ (2 : ℝ) ^ (2 * d ^ 2) * (2 : ℝ) ^ (2 * d ^ 2) :=
        mul_le_mul hK h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (4 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (d + 2) ^ 3 := pow_le_pow_right₀ (by norm_num) h4

end polynomial_size_bounds

theorem polynomial_size_bounds : IntegerPolynomialSizeBounds2 := by
  intro d f hf hd
  have hs1 := one_le_size2 f hf
  have hs0 : 0 ≤ size f := by linarith
  have hmm := mahlerMeasure_le_size f d hd
  have aut_preserves_and_inverse : (f.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ ResidueVector d * size f :=
    hmm.trans (mul_le_mul_of_nonneg_right (polynomial_size_bounds.succ_le_size_const d) hs0)
  refine ⟨?_, fun z hz => (norm_root_le_mahlerMeasure f hf z hz).trans aut_preserves_and_inverse,
    fun α hα => ?_, fun x y => ?_⟩
  · obtain ⟨α, hα⟩ := exists_complex_root_factorization f
    have key := abs_discr_le_mahler_bound discr_root_formula f hf α hα
    rw [← mahlerMeasure_eq_of_roots f α hα, hd] at key
    have hm0 : 0 ≤ (f.map (algebraMap ℤ ℂ)).mahlerMeasure := mahlerMeasure_nonneg _
    have hK : 0 ≤ discrBoundConst d := by unfold discrBoundConst; positivity
    have hp : (0 : ℝ) ≤ size f ^ (2 * d - 2) := by positivity
    calc |(f.discr : ℝ)| ≤ discrBoundConst d *
          (f.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * d - 2) := key
      _ ≤ discrBoundConst d * (((d : ℝ) + 1) * size f) ^ (2 * d - 2) := by gcongr
      _ = discrBoundConst d * ((d : ℝ) + 1) ^ (2 * d - 2) * size f ^ (2 * d - 2) := by
          rw [mul_pow]; ring
      _ ≤ ResidueVector d * size f ^ (2 * d - 2) :=
          mul_le_mul_of_nonneg_right (polynomial_size_bounds.discr_const_mul_pow_le d) hp
  · rw [← mahlerMeasure_eq_of_roots f α hα]
    exact aut_preserves_and_inverse
  · refine (abs_eval_homogenize_le f d x y).trans ?_
    have hm : 0 ≤ max |(x : ℝ)| |(y : ℝ)| ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (polynomial_size_bounds.succ_le_size_const d) hs0) hm

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
