/- Reading edition
Shows homogeneity descends along injective maps and reduction commutes with mapping, then
combines an arithmetic estimate to bound degrees of common divisors of resultants by an
explicit (a+N+2)²⁴ constant.
-/

import P.NumberFields.E.ExplicitPolynomialBoundParameters
import P.NumberFields.B.BoundedRankPreservationCertificate
import P.NumberFields.R.ResultantCoefficientHouseBounds
import P.Arithmetic.V.VectorFieldDerivativeHeights
import P.Arithmetic.B.BivariateAdjoinRootNormBaseChange

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem isHomogeneous_of_map_injective {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem reduce_eq_map_comp2 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduceForm σ G = G.map (MvPolynomial.map (wittConstCoeff.comp σ)) := by
  rw [reduceForm, Polynomial.map_map]
  congr 1
  ext <;> simp

private theorem total_degree_derivative_coeff_le2 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : HomogeneousMonicForm a N G) (i : ℕ) : ((derivative G).coeff i).totalDegree ≤ a * N := by
  rw [Polynomial.coeff_derivative]
  have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
  rw [hc]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact hG.coeff_total_degree_le (i + 1)

private theorem combined_log_bound_le_summand {a N e D : ℕ} (he : N * (a * N - 1) = e) (hD : N * (a * (N - 1)) = D) {Λ Q L l x₁ x₂ : ℝ}
    (hΛ : 0 ≤ Λ) (hQ : Q = (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ))
    (hL : L = 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)) (hl : l = N * (N + 2) * (Q + L))
    (hFirstSize : x₁ ≤ (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) * (l + Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1)))
    (hSecondSize : x₂ ≤ (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (l + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1))) :
    x₁ + x₂ ≤ (equalDegreeTwentyFourSummand a N : ℝ) * (1 + Λ) := by
  have hLPos3 : 0 ≤ L := by rw [hL]; positivity
  have hPos19 : 0 ≤ l := by rw [hl, hQ]; positivity
  set X : ℕ := a + N + 2 with hX
  set Y : ℝ := (X : ℝ) with hY
  set W : ℝ := 1 + Λ with hW
  have hAux6 : 1 ≤ W := by linarith
  have hYAux : (2 : ℝ) ≤ Y := by rw [hY]; exact_mod_cast (show 2 ≤ X by omega)
  have hYBound : (1 : ℝ) ≤ Y := by linarith
  have hN1 : N + 1 ≤ X := by omega
  have hN2 : N + 2 ≤ X := by omega
  have haN : a * N + 1 ≤ X ^ 2 := by nlinarith
  have hQLe6 : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X ^ 6 := by
    calc (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X * X * (X ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
      _ = X ^ 6 := by ring
  have hNX : N * (N + 2) ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hN2
  have hConstLe : a * N + N + a + 4 ≤ X ^ 2 := by nlinarith
  have hELeD : e + D ≤ 2 * X ^ 3 := by
    rw [← he, ← hD]
    calc N * (a * N - 1) + N * (a * (N - 1)) ≤ X * (X * X) + X * (X * X) :=
          add_le_add (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))))
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = 2 * X ^ 3 := by ring
  have hQLe4 : Q ≤ Y ^ 6 := by rw [hQ, hY]; exact_mod_cast hQLe6
  have hNY : (N : ℝ) * (N + 2) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hNX
  have hConstMulLe : ((a * N + N + a + 4 : ℕ) : ℝ) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hConstLe
  have hsY : ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) ≤ 4 * Y ^ 3 := by
    have : ((e + D : ℕ) : ℝ) ≤ 2 * Y ^ 3 := by rw [hY]; exact_mod_cast hELeD
    linarith
  have hYPowBound : 1 ≤ Y ^ 3 := one_le_pow₀ hYBound
  have hYSix : 1 ≤ Y ^ 6 := one_le_pow₀ hYBound
  have hYSqLe : Y ^ 2 ≤ Y ^ 6 := pow_le_pow_right₀ hYBound (by norm_num)
  have hYFiveLower : (4 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hYAux 5)
  have hRatioNe : 4 * Y ^ 3 ≤ Y ^ 8 := by
    calc 4 * Y ^ 3 ≤ Y ^ 5 * Y ^ 3 := mul_le_mul_of_nonneg_right hYFiveLower (by positivity)
      _ = Y ^ 8 := by ring
  set u : ℝ := Y ^ 8 * W with hu
  have hu0 : 0 ≤ u := by positivity
  have hYEightLe : Y ^ 8 ≤ u := le_mul_of_one_le_right (by positivity) hAux6
  have hQNonneg : 0 ≤ Q := by rw [hQ]; positivity
  have hlu : l ≤ 3 * u := by
    have hMulBound26 := mul_le_mul_of_nonneg_right hYSix hΛ
    have hQEq : Q + L ≤ 3 * Y ^ 6 * W := by rw [hL, hW]; nlinarith
    calc l = N * (N + 2) * (Q + L) := hl
      _ ≤ Y ^ 2 * (3 * Y ^ 6 * W) := mul_le_mul hNY hQEq (add_nonneg hQNonneg hLPos3) (by positivity)
      _ = 3 * u := by rw [hu]; ring
  have hs0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLogBound2 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ u :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hLogNonneg46 : 0 ≤ Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLogTwo : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    push_cast at h ⊢
    linarith
  have hLogTwoLt : 0 ≤ Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
  have h1 : x₁ ≤ 4 * Y ^ 3 * (4 * u) :=
    hFirstSize.trans (mul_le_mul hsY (by linarith) (add_nonneg hPos19 hLogNonneg46) (by positivity))
  have h2 : x₂ ≤ 2 * (4 * u) :=
    hSecondSize.trans (mul_le_mul (by norm_num) (by linarith) (add_nonneg hPos19 hLogTwoLt) (by norm_num))
  have hYThirteen : (24 : ℝ) ≤ Y ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hYAux 13)
  have hSixteenBound : 16 * Y ^ 3 + 8 ≤ Y ^ 16 := by
    calc 16 * Y ^ 3 + 8 ≤ 24 * Y ^ 3 := by linarith
      _ ≤ Y ^ 13 * Y ^ 3 := mul_le_mul_of_nonneg_right hYThirteen (by positivity)
      _ = Y ^ 16 := by ring
  have hc : (equalDegreeTwentyFourSummand a N : ℝ) = Y ^ 24 := by
    rw [hY, hX]
    unfold equalDegreeTwentyFourSummand
    exact Nat.cast_pow _ _
  calc x₁ + x₂ ≤ 4 * Y ^ 3 * (4 * u) + 2 * (4 * u) := add_le_add h1 h2
    _ = (16 * Y ^ 3 + 8) * u := by ring
    _ ≤ Y ^ 16 * u := mul_le_mul_of_nonneg_right hSixteenBound hu0
    _ = (equalDegreeTwentyFourSummand a N : ℝ) * W := by
      rw [hc, hu]
      ring

theorem common_divisor_degree_bound : commonDivisorReductionBound equalDegreeTwentyFourSummand := by
  intro a N F _ _ ParameterInputIndex α₁ β₁ lamInt Λ hI
  classical
  have hΛ : 0 ≤ Λ := hI.nonneg
  have hFBound : HomogeneousMonicForm a N ParameterInputIndex := hI.form
  have hMonoEq : ∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hI.size
  have hPair2 := hI.lead
  have hData5 := hI.data
  have hAlphaAux2 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ := hI.small.1
  have hBetaStep2 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ := hI.small.2.1
  have hClosed4 : ∀ m, Real.log (max 1 (house ((lamInt.coeff m : 𝓞 F) : F))) ≤ Λ := hI.small.2.2
  have hIntAlgMapInj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hMapDerivResultant : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)) =
      normInAdjoinRoot (ParameterInputIndex.map (MvPolynomial.map f)) (derivative (ParameterInputIndex.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [map_bivariate_adjoin_root_norm (𝓞 F) K f ParameterInputIndex (derivative ParameterInputIndex) hFBound.monic, Polynomial.derivative_map]
    rfl
  have hMapVectorResultant : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)) =
      normInAdjoinRoot (ParameterInputIndex.map (MvPolynomial.map f)) (weightedDirectionalDerivative (ParameterInputIndex.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f lamInt)) := by
    intro K _ f
    rw [map_bivariate_adjoin_root_norm (𝓞 F) K f ParameterInputIndex _ hFBound.monic, map_vector_field_deriv]
    rfl
  have hMapDeltaF := hMapDerivResultant F (algebraMap (𝓞 F) F)
  have hDerivResultantMap := hMapVectorResultant F (algebraMap (𝓞 F) F)
  have hDerivResultantHom := resultant_isHomogeneous hData5.form
  have hVectorResultantHom := dehomogenize_form hData5.form hData5.a1 hData5.lambdaHomogeneous (α₁ : F) (β₁ : F)
  rw [hD] at hDerivResultantHom
  rw [he] at hVectorResultantHom
  have hHomog9 : (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)).IsHomogeneous D :=
    isHomogeneous_of_map_injective hIntAlgMapInj (by rw [hMapDeltaF]; exact hDerivResultantHom)
  have hVectorResultantHom2 : (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)).IsHomogeneous e :=
    isHomogeneous_of_map_injective hIntAlgMapInj (by rw [hDerivResultantMap]; exact hVectorResultantHom)
  have hLamHomog : lamInt.IsHomogeneous (a - 1) := isHomogeneous_of_map_injective hIntAlgMapInj hData5.lambdaHomogeneous
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have hLPos3 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have hCoeffLogHouseLe : ∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := hMonoEq i m
    linarith
  have hDerivativeWitness := log_house_resultantNorm_coeff_le (H := derivative ParameterInputIndex) hLPos3 hFBound
    ((Polynomial.natDegree_derivative_le ParameterInputIndex).trans (by rw [hFBound.deg]; omega))
    (total_degree_derivative_coeff_le2 hFBound) hCoeffLogHouseLe
    (fun i m => by have := derivative_coeff_log_house_le hFBound hΛ hMonoEq i m; linarith)
  have hMatrixAux2 := log_house_resultantNorm_coeff_le (H := vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt) hLPos3 hFBound
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => vector_field_deriv_coeff_eq_zero_of_ge hFBound hi.le)
    (fun i => (vector_field_deriv_coeff_homogeneous hFBound hData5.a1 hLamHomog α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    hCoeffLogHouseLe (fun i m => by have := log_house_vector_field_coeff_le hFBound hData5.a1 hLamHomog hΛ hMonoEq hAlphaAux2 hBetaStep2 hClosed4 i m; linarith)
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  set l : ℝ := N * (N + 2) * (Q + L) with hl
  have hPos19 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((dehomogenize P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := exists_coeff_dehomogenize hP k
    rw [hm]
    exact hb m
  set A := sylvesterMatrix e D (dehomogenize (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))) (dehomogenize (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)))
    with hA
  have hAStep : ∀ i j, logHouse (A i j) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hHomog9 hDerivativeWitness _
      · exact (logHouse_zero2 (F := F)).trans_le hPos19
    | right j =>
      simp only [hA, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hVectorResultantHom2 hMatrixAux2 _
      · exact (logHouse_zero2 (F := F)).trans_le hPos19
  obtain ⟨E₁, hWithin, hFirstSize, hRankReduction⟩ := exists_rank_preservation_certificate F (e + D) (e + D) A l hPos19 hAStep
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (dehomogenize (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))).coeff D
    with hA₀
  obtain ⟨E₂, hESecond, hSecondSize, hReduction4⟩ := exists_rank_preservation_certificate F 1 1 A₀ l hPos19 (fun _ _ => hentry _ _ hHomog9 hDerivativeWitness D)
  refine ⟨E₁ * E₂, mul_ne_zero hWithin hESecond, ?_, ?_⟩
  · exact (log_house_integral_mul_le E₁ E₂).trans (combined_log_bound_le_summand he hD hΛ rfl rfl rfl hFirstSize hSecondSize)
  ·
    intro p _ σ hEAuxBound _ h hLower hHAux
    set φp : 𝓞 F →+* PrimeFieldClosure p := wittConstCoeff.comp σ with hEvalMap6
    have hu : IsUnit (φp (E₁ * E₂)) := hEAuxBound.map wittConstCoeff
    rw [map_mul, IsUnit.mul_iff] at hu
    have hE1Ne : φp E₁ ≠ 0 := hu.1.ne_zero
    have hE2Ne : φp E₂ ≠ 0 := hu.2.ne_zero
    have hReductionBound := reduce_eq_map_comp2 σ ParameterInputIndex
    have hMapResultant : MvPolynomial.map φp (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)) =
        normInAdjoinRoot (reduceForm σ ParameterInputIndex) (derivative (reduceForm σ ParameterInputIndex)) := by
      rw [hReductionBound]
      exact hMapDerivResultant (PrimeFieldClosure p) φp
    have hMapCompanion : MvPolynomial.map φp (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)) = normInAdjoinRoot (reduceForm σ ParameterInputIndex)
        (weightedDirectionalDerivative (reduceForm σ ParameterInputIndex) (wittConstCoeff (σ α₁)) (wittConstCoeff (σ β₁)) (lamInt.map (wittConstCoeff.comp σ))) := by
      rw [hReductionBound]
      exact hMapVectorResultant (PrimeFieldClosure p) φp
    rw [← hMapResultant] at hLower
    rw [← hMapCompanion] at hHAux
    have hMapped := hHomog9.map φp
    have hHomogeneousMap := hVectorResultantHom2.map φp
    have hLeadCoeffNe : algebraMap (𝓞 F) F ((dehomogenize (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, map_dehomogenize, hMapDeltaF, ← eval_zero_one_eq_dehom_coeff hDerivResultantHom]
      exact hPair2
    have hEvalNe : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))) ≠ 0 := by
      rw [eval_zero_one_eq_dehom_coeff hMapped, ← map_dehomogenize, Polynomial.coeff_map]
      intro h0
      have hr := hReduction4 (PrimeFieldClosure p) φp hE2Ne
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using hLeadCoeffNe)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hAux := dehomogenize_degree_of_dvd hMapped hEvalNe hLower
    have hDehomNe2 : dehomogenize (MvPolynomial.map φp (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))) ≠ 0 := by
      intro h0
      apply hEvalNe
      rw [eval_zero_one_eq_dehom_coeff hMapped, h0, Polynomial.coeff_zero]
    have hD1 := resultant_degree_bound (e := e) ((natDegree_dehomogenize_le _).trans hMapped.totalDegree_le) hDehomNe2
      ((natDegree_dehomogenize_le _).trans hHomogeneousMap.totalDegree_le) (map_dvd dehomogenize hLower) (map_dvd dehomogenize hHAux)
    have hAMap : A.map φp = sylvesterMatrix e D (dehomogenize (MvPolynomial.map φp (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))))
        (dehomogenize (MvPolynomial.map φp (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)))) := by
      rw [hA, map_sylvester_matrix, map_dehomogenize, map_dehomogenize]
    have hAF : A.map (algebraMap (𝓞 F) F) = sylvesterMatrix e D
        (dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))))
        (dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (weightedDirectionalDerivative (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (lamInt.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, map_sylvester_matrix, map_dehomogenize, map_dehomogenize, hMapDeltaF, hDerivResultantMap]
    have hcF : (dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex)))).coeff D ≠ 0 := by
      rw [← eval_zero_one_eq_dehom_coeff hDerivResultantHom]
      exact hPair2
    have hNatDegreeEq : (dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_dehomogenize_le _).trans hDerivResultantHom.totalDegree_le) hcF
    have hDehomNe : dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have hDegBound := natDegree_resultant_le (e := e) hNatDegreeEq hDehomNe ((natDegree_dehomogenize_le _).trans hVectorResultantHom.totalDegree_le)
    have hC := homogeneous_rank_bound hDerivResultantHom hVectorResultantHom hData5.R hDehomNe
    have hrank := hRankReduction (PrimeFieldClosure p) φp hE1Ne
    rw [hAMap, hAF] at hrank
    omega

end ArithmeticCore.NumberFields
