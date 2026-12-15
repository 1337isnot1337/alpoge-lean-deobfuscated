/- Reading edition
Provides rational denominator clearing and basis scaling lemmas, then combines the
stabilizer, bracket and automorphism step propositions to assemble analytic uniformization
and the full package of uniformization steps.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

open scoped MatrixGroups

noncomputable section

namespace UniformizationAssembly

theorem exists_int_eq_mul_of_den_dvd3 (x : ℚ) (t : ℕ) (h : x.den ∣ t) : ∃ m : ℤ, (m : ℚ) = (t : ℚ) * x := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨x.num * s, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

theorem exists_int_matrix_scaling (q : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (D : ℚ) (g : Matrix (Fin 2) (Fin 2) ℤ), 0 < D ∧ ∀ r s, (g r s : ℚ) = D * q r s := by
  have ht : 0 < ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den :=
    Finset.prod_pos fun p _ => (q p.1 p.2).den_pos
  have hd : ∀ r s, (q r s).den ∣ ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den := fun r s =>
    Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 => (q p.1 p.2).den) (Finset.mem_univ (r, s))
  choose m hm using fun r s => exists_int_eq_mul_of_den_dvd3 (q r s) _ (hd r s)
  exact ⟨_, m, by exact_mod_cast ht, hm⟩

theorem adjusted_degree_eq_zero_of_constrained_zero (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) (h : constrainedValue θ z w = 0) :
    exponentialTransportMatrix θ z w = 0 := by
  unfold constrainedValue at h
  have hz : discriminantFn z ≠ 0 := ModularForm.discriminant_ne_zero _
  have hw : discriminantFn w ≠ 0 := ModularForm.discriminant_ne_zero _
  exact (pow_eq_zero_iff (n := 6) (by norm_num)).1
    ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hw)).resolve_right hz)

theorem theta_basis_scaling (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (b s : Fin 3 → ℚ) (hb : b ≠ 0) (e : ℚ)
    (he : 0 < e) (t : ℕ) (h : (t : ℚ) • s = θ (e • b)) :
    0 < (t : ℚ) / e ∧ θ b = ((t : ℚ) / e) • s := by
  have h2 : θ b = ((t : ℚ) / e) • s := by
    rw [map_smul] at h
    have : θ b = e⁻¹ • (e • θ b) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    rw [this, ← h, smul_smul, div_eq_inv_mul]
  refine ⟨lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) he.le) (fun h0 => hb ?_), h2⟩
  rw [← h0, zero_smul] at h2
  exact θ.injective (h2.trans θ.map_zero.symm)

theorem main_of_finiteness_inputs (hInput27 : AutomorphismMiddleBasis) (hTransfer44 : AutomorphismQuadraticFormula) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (lam mu a c a' c' : ℚ) (hMul15 : ∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) (hl : 0 < lam)
    (hm : 0 < mu) (h1 : θ ![1, 0, 0] = lam • exists_lattice_matrix_factorization a c) (h2 : θ ![0, 0, 1] = mu • exists_lattice_matrix_factorization a' c') :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ z w : ℂ, constrainedValue θ z w = 0 → IsPosDetMobiusImage g w z := by
  have hParameterEstimate := (hInput27 θ lam mu a c a' c' hMul15 hl hm h1 h2).1
  have hCrossDiffNeZero : c * a' - a * c' ≠ 0 := by
    intro h0
    rw [h0] at hParameterEstimate
    norm_num at hParameterEstimate
  have hL : lam * (c * a' - a * c') ≠ 0 := mul_ne_zero hl.ne' hCrossDiffNeZero
  obtain ⟨D, g, hD, hg⟩ := exists_int_matrix_scaling !![-c', a'; -(lam * (c * a' - a * c')) * c,
    (lam * (c * a' - a * c')) * a]
  refine ⟨g, fun z w hz => ?_⟩
  have hThetaEq := adjusted_degree_eq_zero_of_constrained_zero θ z w hz
  rw [hTransfer44 θ lam mu a c a' c' hMul15 hl hm h1 h2 z w] at hThetaEq
  have hLamCastNeZero : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hBaseEqZero := (pow_eq_zero_iff (n := 2) (by norm_num)).1 ((mul_eq_zero.1 hThetaEq).resolve_left hLamCastNeZero)
  have hScaledCrossCastNeZero : (((lam * (c * a' - a * c') : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast hL
  have key := (div_eq_iff hScaledCrossCastNeZero).1 (sub_eq_zero.1 hBaseEqZero)
  have hEntryCastEq : ∀ r s, ((g r s : ℤ) : ℂ) = ((D * (!![-c', a'; -(lam * (c * a' - a * c')) * c,
      (lam * (c * a' - a * c')) * a] : Matrix (Fin 2) (Fin 2) ℚ) r s : ℚ) : ℂ) := fun r s => by
    rw [← hg r s, Rat.cast_intCast]
  refine ⟨?_, ?_⟩
  · have hDetCastEq : ((g.det : ℤ) : ℚ) = D ^ 2 * (lam * (c * a' - a * c') ^ 2) := by
      rw [Matrix.det_fin_two]
      push_cast
      rw [hg, hg, hg, hg]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    have hpos : (0 : ℚ) < D ^ 2 * (lam * (c * a' - a * c') ^ 2) :=
      mul_pos (pow_pos hD 2)
        (mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hCrossDiffNeZero))))
    rw [← hDetCastEq] at hpos
    exact_mod_cast hpos
  · rw [hEntryCastEq, hEntryCastEq, hEntryCastEq, hEntryCastEq]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast at key ⊢
    linear_combination (D : ℂ) * key

theorem e0_scaled_eq_smul (e : ℚ) : (![e, 0, 0] : Fin 3 → ℚ) = e • ![1, 0, 0] := by
  ext j; fin_cases j <;> simp

theorem e2_scaled_eq_smul (e : ℚ) : (![0, 0, e] : Fin 3 → ℚ) = e • ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

end UniformizationAssembly

open UniformizationAssembly

theorem stabilizer_surjective_of_steps (hBase43 : StabilizerIsLieSubalgebra) (hStep51 : TranslationFieldStabilizes) (hSplit18 : ExtremeFieldsExist) {n : ℕ} (X : MarkedCurveParametrization n) : StabilizerSurjectiveAt X := by
  intro i hi p
  obtain ⟨⟨mat3, hMulBound6, hIrred13, hg1, e1, he1, hx1⟩, ⟨matRight, BinaryPolynomial2, hDet15, hg2, e2, hPos38, hx2⟩⟩ := hSplit18 n X i hi
  have m1 := hStep51 n X mat3 hMulBound6 hIrred13 hg1
  have hEstimateForX := hStep51 n X matRight BinaryPolynomial2 hDet15 hg2
  obtain ⟨-, hAlphaEstimate, hSetEstimate, hMul15⟩ := hBase43 n X.α0 X.S0
  refine ⟨(p 0 / e1) • translationField mat3 hMulBound6 X.S0 + ((p 1 / (2 * e1 * e2)) •
      bracketField (translationField mat3 hMulBound6 X.S0) (translationField matRight BinaryPolynomial2 X.S0) + (p 2 / e2) • translationField matRight BinaryPolynomial2 X.S0),
    hAlphaEstimate _ (hSetEstimate _ _ m1) _ (hAlphaEstimate _ (hSetEstimate _ _ (hMul15 _ m1 _ hEstimateForX)) _ (hSetEstimate _ _ hEstimateForX)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, bracketField, hx1, hx2]
  have h1 := he1.ne'
  have h2 := hPos38.ne'
  ext j; fin_cases j <;> simp [monoElt] <;> field_simp

theorem stabilizer_surjective_all_of_steps (hBase43 : StabilizerIsLieSubalgebra) (hStep51 : TranslationFieldStabilizes) (hSplit18 : ExtremeFieldsExist) : StabilizerSurjectiveAll :=
  fun _ X => stabilizer_surjective_of_steps hBase43 hStep51 hSplit18 X

theorem uniformization_of_steps (hBase43 : StabilizerIsLieSubalgebra) (hStep51 : TranslationFieldStabilizes) (hSplit18 : ExtremeFieldsExist) (hCore11 : IndependenceOfSeparatingFields) (hExt5 : CoupledCoordinatesIsomorphism) (hInput27 : AutomorphismMiddleBasis)
    (hTransfer44 : AutomorphismQuadraticFormula) (h6 : LinearDependence) : AnalyticUniformization := by
  intro n C α0 S0 hAlphaSpec hSetSpec hsub
  let X : MarkedCurveParametrization n := ⟨C, α0, S0, hAlphaSpec, hSetSpec, hsub⟩
  have hXSpec : StabilizerSurjectiveAt X := stabilizer_surjective_of_steps hBase43 hStep51 hSplit18 X
  by_cases hEvalZero34 : ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0
  · exact Or.inl (hCore11 n X hXSpec hEvalZero34)
  right
  push Not at hEvalZero34
  obtain ⟨i, hi, k, hk, hik, hz⟩ := hEvalZero34
  obtain ⟨θ, hThetaSpec6, hθ⟩ := hExt5 n X hXSpec i hi k hk hik hz
  refine ⟨i, hi, k, hk, hik, ?_⟩
  obtain ⟨⟨mat3, hMulBound6, hIrred13, hg1, e1, he1, hx1⟩, ⟨matRight, BinaryPolynomial2, hDet15, hg2, e2, hPos38, hx2⟩⟩ := hSplit18 n X i hi
  have t1 : ((hMulBound6.e k : ℕ) : ℚ) • exists_lattice_matrix_factorization (mat3 k 0 0 : ℚ) (mat3 k 1 0 : ℚ) = θ (e1 • ![1, 0, 0]) := by
    have := hθ _ (hStep51 n X mat3 hMulBound6 hIrred13 hg1)
    rw [hx1, e0_scaled_eq_smul] at this
    exact this
  have t2 : ((BinaryPolynomial2.e k : ℕ) : ℚ) • exists_lattice_matrix_factorization (matRight k 0 0 : ℚ) (matRight k 1 0 : ℚ) = θ (e2 • ![0, 0, 1]) := by
    have := hθ _ (hStep51 n X matRight BinaryPolynomial2 hDet15 hg2)
    rw [hx2, e2_scaled_eq_smul] at this
    exact this
  obtain ⟨hl, h1⟩ := theta_basis_scaling θ ![1, 0, 0] _ (by
    intro h; have := congrFun h 0; simp at this) e1 he1 _ t1
  obtain ⟨hm, h2⟩ := theta_basis_scaling θ ![0, 0, 1] _ (by
    intro h; have := congrFun h 2; simp at this) e2 hPos38 _ t2
  obtain ⟨g, hg⟩ := main_of_finiteness_inputs hInput27 hTransfer44 θ _ _ _ _ _ _ hThetaSpec6 hl hm h1 h2
  exact ⟨g, fun u hu => hg _ _ (h6 n X i hi k hk hik θ hThetaSpec6 hθ u hu)⟩

theorem uniformization_alias_of_steps (hBase43 : StabilizerIsLieSubalgebra) (hStep51 : TranslationFieldStabilizes) (hSplit18 : ExtremeFieldsExist) (hCore11 : IndependenceOfSeparatingFields) (hExt5 : CoupledCoordinatesIsomorphism) (hInput27 : AutomorphismMiddleBasis)
    (hTransfer44 : AutomorphismQuadraticFormula) (h6 : LinearDependence) : UniformizationStatement :=
  uniformization_of_steps hBase43 hStep51 hSplit18 hCore11 hExt5 hInput27 hTransfer44 h6

theorem all_steps_of_components (hBasic4 : OverlapDeterminesClass) (h1b : FibresCountable) (hIdeal9 : CountableExceptionalSet) (hLink : SingleTranslateInvariance) (hPart5 : ShiftByTPreservesClass) (h2 : GrowthCoordinateDensity)
    (h3a : DerivationBracketHom) (hBase43 : StabilizerIsLieSubalgebra) (hStep51 : TranslationFieldStabilizes) (hSplit18 : ExtremeFieldsExist) (hThird10 : SlTwoIsSimple) (hCore11 : IndependenceOfSeparatingFields) (hExt5 : CoupledCoordinatesIsomorphism)
    (hInput27 : AutomorphismMiddleBasis) (hTransfer44 : AutomorphismQuadraticFormula) (hSub12 : PushIsLieAction) (hAux39 : AutomorphismIntertwinesPush) (hTransfer14 : ConstrainedValueInvariant) (h6 : LinearDependence) : AllUniformizationSteps :=
  ⟨⟨hBasic4, h1b, hIdeal9, hLink, hPart5⟩, h2, ⟨h3a, hBase43, hStep51, hSplit18, stabilizer_surjective_all_of_steps hBase43 hStep51 hSplit18⟩, ⟨hThird10, hCore11, hExt5⟩,
    ⟨hInput27, hTransfer44, hSub12, hAux39, hTransfer14⟩, h6, uniformization_alias_of_steps hBase43 hStep51 hSplit18 hCore11 hExt5 hInput27 hTransfer44 h6⟩

end

end ModularUnlikelyIntersections.I
