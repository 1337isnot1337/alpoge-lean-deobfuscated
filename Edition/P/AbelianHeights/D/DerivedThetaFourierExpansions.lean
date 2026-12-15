/- Reading edition
Constructs admissible Fourier expansions for derived theta functions at positive level and
extends them to the generated algebra by induction.
-/

module
public import P.AbelianHeights.F.FourierExpansionProductClosure
public import P.AbelianHeights.T.ThetaDerivativeGeneratedSubalgebra

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem twist_root_mem_coefficient_field (M : ℕ) : thetaRootOfUnity M ∈ discriminantTwistField M :=
  (IntermediateField.mem_toSubfield _ _).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private def scaledShiftedCoordinate2 (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def derivedThetaFrequency (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (p : SymmetricIndex g) : ℤ :=
  scaledShiftedCoordinate2 M c n p.1.1 * scaledShiftedCoordinate2 M c n p.1.2

private def derivedThetaFourierCoeff (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  multisetMonomial s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    thetaRootOfUnity M ^ (8 * ∑ j, scaledShiftedCoordinate2 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem scaled_shifted_coordinate_cast {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    (scaledShiftedCoordinate2 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [scaledShiftedCoordinate2]
  push_cast
  field_simp

private theorem derived_theta_coeff_mem_field {M : ℕ} (s : Multiset (Fin g)) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    derivedThetaFourierCoeff s M c n ∈ discriminantTwistField M := by
  refine mul_mem ?_ (zpow_mem (twist_root_mem_coefficient_field M) _)
  induction s using Multiset.induction_on with
  | empty =>
    simp only [multisetMonomial, Multiset.map_zero, Multiset.prod_zero]
    exact one_mem _
  | cons j s ih =>
    rw [tupleWeight_cons]
    refine mul_mem ?_ ih
    have h : (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) = (((n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M : ℚ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact SubfieldClass.ratCast_mem _ _

private theorem derived_theta_frequency_admissible (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    isAdmissibleFrequency (derivedThetaFrequency M c n) := by
  intro p
  simp only [derivedThetaFrequency, diagonalSymmetricIndex, abs_mul]
  have h := two_mul_le_add_sq |scaledShiftedCoordinate2 M c n p.1.1| |scaledShiftedCoordinate2 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem finite_derived_theta_trace_sublevel {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M) (B : ℕ) :
    {n : Fin g → ℤ | frequencyTrace (derivedThetaFrequency M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : frequencyTrace (derivedThetaFrequency M c n) ≤ B := hn
  simp only [frequencyTrace, derivedThetaFrequency, diagonalSymmetricIndex] at hn
  have hj : ∀ j, scaledShiftedCoordinate2 M c n j * scaledShiftedCoordinate2 M c n j ≤ B := fun j =>
    (Finset.single_le_sum (f := fun i => scaledShiftedCoordinate2 M c n i * scaledShiftedCoordinate2 M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (scaledShiftedCoordinate2 M c n j)
    have h2 := Int.le_self_sq (-scaledShiftedCoordinate2 M c n j)
    simp only [scaledShiftedCoordinate2] at h h1 h2
    rcases le_or_gt 0 (n j) with hSign7 | hSign7
    · nlinarith [mul_le_mul_of_nonneg_right hM1 hSign7]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 hSign7.le]

private theorem derived_theta_fourier_term_eq {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) (x : ExtendedSymmetricIndex g → ℂ) :
    derivedThetaFourierCoeff s M c n * homogeneousFourierTerm M 0 (derivedThetaFrequency M c n) x =
      multisetMonomial s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        thetaExpTerm (symmetricMatrixOfCoordinates x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := scaled_shifted_coordinate_cast hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (derivedThetaFrequency M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [derivedThetaFrequency, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, scaledShiftedCoordinate2 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [derivedThetaFourierCoeff, homogeneousFourierTerm, thetaExpTerm, symmetricMatrixOfCoordinates, quadForm_symmetricMatrixOfCoords, pow_zero, one_mul,
    Complex.exp_add, thetaRootOfUnity, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

theorem derived_theta_has_fourier_expansion {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M) :
    hasAdmissibleFourierExpansion (discriminantTwistField M) M (derivedThetaFunction s M c) := by
  refine ⟨Fin g → ℤ, fun _ => 0, derivedThetaFrequency M c, derivedThetaFourierCoeff s M c, derived_theta_coeff_mem_field s c,
    derived_theta_frequency_admissible M c, fun D B => ?_, fun x => ?_⟩
  · simp only [zero_le, true_and]
    exact finite_derived_theta_trace_sublevel hM c B
  · have hs := summable_norm_weighted_term s (τ := symmetricMatrixOfCoordinates x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
    simp only [derived_theta_fourier_term_eq hM]
    exact ⟨hs.of_norm.hasSum, hs⟩

theorem adjoin_has_fourier_expansion {M : ℕ} (hM : 0 < M) {F : SiegelChartAlgebra g} (hF : F ∈ thetaGeneratedSubalgebra g M) :
    hasAdmissibleFourierExpansion (discriminantTwistField M) M F := by
  unfold thetaGeneratedSubalgebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · exact constant_has_fourier_expansion M (twist_root_mem_coefficient_field M)
    · exact scale_coordinate_has_expansion _ M
    · exact derived_theta_has_fourier_expansion hM p.1 p.2
  | algebraMap r =>
    have h : algebraMap ℚ (SiegelChartAlgebra g) r = algebraMap ℂ (SiegelChartAlgebra g) (r : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) r, ← RingHom.comp_apply,
        RingHom.ext_rat (algebraMap ℚ (SiegelChartAlgebra g)) ((algebraMap ℂ (SiegelChartAlgebra g)).comp (algebraMap ℚ ℂ))]
    rw [h]
    exact constant_has_fourier_expansion M (SubfieldClass.ratCast_mem _ r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

end ArithmeticCore.AbelianHeights2
