/- Reading edition
Shows that for symplectic matrices congruent to the identity mod 2 the squared theta
multiplier equals a fixed constant times the determinant of the automorphy factor, via
half characteristic transformation laws and continuity on the convex Siegel space.
-/

module
public import P.AbelianHeights.T.ThetaMultiplierSquareStatements
public import P.AbelianHeights.T.ThetaLevelTwoTransformation
public import P.AbelianHeights.T.ThetaAnalysisAndWeightedRelations
public import P.AbelianHeights.T.ThetaConstantNonvanishingByDuplication

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma theta_char_transform_of_multiplier {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (s : ℂ)
    (hs : ∀ w, thetaWithComplexCharacteristic τ' 0 0 (P *ᵥ w) * exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) =
      s * thetaWithComplexCharacteristic τ 0 0 w)
    (m₁ m₂ x y : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    thetaWithComplexCharacteristic τ' x y 0 =
      exp (Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂)) * s * thetaWithComplexCharacteristic τ m₁ m₂ 0 := by
  set w := τ *ᵥ m₁ + m₂ with hw
  have hTauPrimeEq := theta_eq_exp_mul_zero_characteristic hτ' x y 0
  have hTauEq := theta_eq_exp_mul_zero_characteristic hτ m₁ m₂ 0
  simp only [zero_add] at hTauPrimeEq hTauEq
  rw [hx] at hTauPrimeEq
  rw [← hw] at hTauEq
  have hThetaTransform : thetaWithComplexCharacteristic τ' 0 0 (P *ᵥ w) =
      s * thetaWithComplexCharacteristic τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
    rw [← hs w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hTauPrimeEq, hTauEq, hThetaTransform]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ w - x ⬝ᵥ y := by
    rw [show τ' *ᵥ x = P *ᵥ w - y by rw [← hx]; abel, dotProduct_sub]
  have hDotEq : x ⬝ᵥ P *ᵥ w = m₁ ⬝ᵥ w - w ⬝ᵥ N *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ w) w]
  have hM1DotEq : m₁ ⬝ᵥ w = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by
    rw [hw, dotProduct_add]
  have E : Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
      Real.pi * I * (w ⬝ᵥ N *ᵥ w) = Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂) +
        (Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ m₂)) := by
    rw [S1, hDotEq, hM1DotEq]; ring
  calc exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y)) *
        (s * thetaWithComplexCharacteristic τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)))
      = exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
          Real.pi * I * (w ⬝ᵥ N *ᵥ w)) * s * thetaWithComplexCharacteristic τ 0 0 w := by
        simp only [Complex.exp_add]; ring
    _ = _ := by rw [E, Complex.exp_add]; ring

private abbrev halfIntegerVector (u : Fin g → ℤ) : Fin g → ℂ := fun j => ((u j : ℤ) : ℂ) / 2

private lemma intVecToComplex_half {w : Fin g → ℤ} (hw : ∀ i, 2 ∣ w i) :
    intVecToComplex2 (fun i => w i / 2) = fun i => ((w i : ℤ) : ℂ) / 2 := by
  ext i
  obtain ⟨k, hk⟩ := hw i
  simp only [intVecToComplex2, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma halfChar_theta_transform_level_two {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : IsCongruentToIdentity 2 γ) (u v : Fin g → ℤ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ s : ℂ,
      isThetaMultiplier γ τ s →
        thetaWithComplexCharacteristic (siegelAction γ τ) (halfIntegerVector u) (halfIntegerVector v) 0 =
          ε * s * thetaWithComplexCharacteristic τ (halfIntegerVector u) (halfIntegerVector v) 0 := by
  set blockA := intMatrixToComplex γ.toBlocks₁₁ with hCeilBound3
  set blockB := intMatrixToComplex γ.toBlocks₁₂ with hBc
  set blockC := intMatrixToComplex γ.toBlocks₂₁ with hMapEq48
  set Dc := intMatrixToComplex γ.toBlocks₂₂ with hCoeffZero25
  have hm : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      intMatrixToComplex (X - 1) = intMatrixToComplex X - 1 := fun X => by
    ext a b
    by_cases h : a = b <;> simp [intMatrixToComplex, h]
  have homogeneousEvaluation : ∀ (X : Matrix (Fin g) (Fin g) ℤ), (∀ i j, 2 ∣ X i j) → ∀ (p : Fin g → ℤ) i,
      2 ∣ (X *ᵥ p) i := fun X hX p i => by
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (hX i j).mul_right _
  have hD : ∀ i j, 2 ∣ (γ.toBlocks₂₂ - 1) i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inr j)
    simpa [toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply] using this
  have hA : ∀ i j, 2 ∣ (γ.toBlocks₁₁ - 1) i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inl j)
    simpa [toBlocks₁₁, Matrix.one_apply, Matrix.sub_apply] using this
  have hC : ∀ i j, 2 ∣ γ.toBlocks₂₁ i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inl j)
    simpa [toBlocks₂₁] using this
  have hB : ∀ i j, 2 ∣ γ.toBlocks₁₂ i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inr j)
    simpa [toBlocks₁₂] using this
  set kVec : Fin g → ℤ := (γ.toBlocks₂₂ - 1) *ᵥ u - γ.toBlocks₂₁ *ᵥ v with hkv
  set lv : Fin g → ℤ := (γ.toBlocks₁₁ - 1) *ᵥ v - γ.toBlocks₁₂ *ᵥ u with hlv
  have hKvEven : ∀ i, 2 ∣ kVec i := fun i => by
    rw [hkv, Pi.sub_apply]; exact dvd_sub (homogeneousEvaluation _ hD u i) (homogeneousEvaluation _ hC v i)
  have hLvEven : ∀ i, 2 ∣ lv i := fun i => by
    rw [hlv, Pi.sub_apply]; exact dvd_sub (homogeneousEvaluation _ hA v i) (homogeneousEvaluation _ hB u i)
  set k : Fin g → ℤ := fun i => kVec i / 2
  set l : Fin g → ℤ := fun i => lv i / 2
  set x : Fin g → ℂ := halfIntegerVector u + intVecToComplex2 k with hxDef
  set y : Fin g → ℂ := halfIntegerVector v + intVecToComplex2 l with hyDef2
  have hcast : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (p : Fin g → ℤ),
      (fun i => (((X *ᵥ p) i : ℤ) : ℂ) / 2) = intMatrixToComplex X *ᵥ halfIntegerVector p := by
    intro X p; ext i
    simp only [mulVec, dotProduct, intMatrixToComplex, Matrix.map_apply, halfIntegerVector]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hxe : x = Dc *ᵥ halfIntegerVector u - blockC *ᵥ halfIntegerVector v := by
    rw [hxDef, intVecToComplex_half hKvEven]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₂₂ - 1) u) i
    have h2' := congrFun (hcast γ.toBlocks₂₁ v) i
    simp only [hkv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, hCoeffZero25, hMapEq48]
    simp only [Pi.sub_apply, halfIntegerVector]
    ring
  have hYEq : y = blockA *ᵥ halfIntegerVector v - blockB *ᵥ halfIntegerVector u := by
    rw [hyDef2, intVecToComplex_half hLvEven]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₁₁ - 1) v) i
    have h2' := congrFun (hcast γ.toBlocks₁₂ u) i
    simp only [hlv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, hCeilBound3, hBc]
    simp only [Pi.sub_apply, halfIntegerVector]
    ring
  refine ⟨exp (-(2 * Real.pi * I * (x ⬝ᵥ intVecToComplex2 l))) *
    exp (Real.pi * I * (x ⬝ᵥ y - halfIntegerVector u ⬝ᵥ halfIntegerVector v)), by
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun τ hτ s hs => ?_⟩
  obtain ⟨pMat, -, hP₁, hP₂, hQ, hN⟩ := symplectic_inv_transpose_identities symplectic_action_well_defined hγ hτ
  have hs' : ∀ w, thetaWithComplexCharacteristic (symplecticAction2 γ τ) 0 0 ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ w) *
      exp (-(Real.pi * I * (w ⬝ᵥ (blockCᵀ * (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ w))) =
        s * thetaWithComplexCharacteristic τ 0 0 w := fun w => hs w
  change thetaWithComplexCharacteristic (symplecticAction2 γ τ) (halfIntegerVector u) (halfIntegerVector v) 0 = _
  generalize (symplecticDenominator γ τ)⁻¹ᵀ = P at hs' hP₁ hP₂ hQ hN
  generalize symplecticAction2 γ τ = τ' at hs' hP₁ hP₂ pMat ⊢
  have hPTransposeSym : Pᵀ * blockC = blockCᵀ * P := by
    have := hN.eq
    rw [transpose_mul, transpose_transpose] at this
    exact this
  have hTransposeRel : Pᵀ * Dc + Pᵀ * blockC * τ = 1 := by
    have := congrArg transpose hQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq,
      Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have hPDEq : Pᵀ * Dc = 1 - blockCᵀ * P * τ := by
    rw [← hTransposeRel, ← hPTransposeSym]; abel
  have hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ halfIntegerVector u + halfIntegerVector v) := by
    rw [hxe, hYEq, mulVec_add, mulVec_mulVec, hP₂, hP₁]
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]
    abel
  have hy : Pᵀ *ᵥ x = halfIntegerVector u - (blockCᵀ * P) *ᵥ (τ *ᵥ halfIntegerVector u + halfIntegerVector v) := by
    rw [hxe, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hPDEq, hPTransposeSym]
    simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have key := theta_char_transform_of_multiplier hτ.1 pMat.1 s hs' _ _ x y hx hy
  have hshift : thetaWithComplexCharacteristic τ' x y 0 =
      exp (2 * Real.pi * I * (x ⬝ᵥ intVecToComplex2 l)) * thetaWithComplexCharacteristic τ' (halfIntegerVector u) (halfIntegerVector v) 0 := by
    rw [hyDef2, theta_add_int_beta, hxDef, theta_add_int_alpha]
  have hfin : thetaWithComplexCharacteristic τ' (halfIntegerVector u) (halfIntegerVector v) 0 =
      exp (-(2 * Real.pi * I * (x ⬝ᵥ intVecToComplex2 l))) * thetaWithComplexCharacteristic τ' x y 0 := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hfin, key]
  ring

private lemma thetaConstant_level_two_eq (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g 2) :
    thetaConstant 2 τ c = thetaWithComplexCharacteristic τ (halfIntegerVector fun j => ((c.1 j : ℕ) : ℤ))
      (halfIntegerVector fun j => ((c.2 j : ℕ) : ℤ)) 0 := by
  unfold thetaConstant
  rw [theta_series_eq_complex_characteristic]
  congr 1 <;> ext j <;> simp [characteristicFraction, halfIntegerVector]

private lemma siegel_mem_posImSymmPart {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    τ ∈ positiveImaginarySymmetricPart g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma convex_siegel : Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | sourceSiegel τ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add (hy.1.smul b), ?_⟩
  have hImLinear : (a • x + b • y).map Complex.im = a • x.map Complex.im + b • y.map Complex.im := by
    ext i j; simp
  rw [hImLinear]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2

private lemma continuousOn_siegelAction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (siegelAction γ) {τ : Matrix (Fin g) (Fin g) ℂ | sourceSiegel τ} := by
  intro τ hτ
  have hDetOne5 : IsUnit (siegelDenominator γ τ).det := (symplectic_action_well_defined g γ hγ τ hτ).1
  have hden : Continuous (siegelDenominator γ) := by
    unfold siegelDenominator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (siegelDenominator γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (siegelDenominator γ τ).det := by
      have := NormedRing.inverse_continuousAt hDetOne5.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have hnum : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ =>
      (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have : ContinuousAt (siegelAction γ) τ := by
    unfold siegelAction
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt

theorem theta_multiplier_sq_eq_const_det : thetaMultiplierSquareUpToConstant := by
  classical
  intro g γ hγ h2
  obtain ⟨σ, ζ, -, hZetaSpec⟩ :=
    theta_transform_of_symplectic_action symplectic_action_well_defined g 2 (dvd_refl 2) two_pos γ hγ
  choose ε hε0 hε using fun c : ThetaCharacteristic g 2 => halfChar_theta_transform_level_two hγ h2
    (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ))
  have hθ : ∀ τ, sourceSiegel τ → ∀ s, isThetaMultiplier γ τ s → ∀ c,
      thetaConstant 2 (siegelAction γ τ) c = ε c * s * thetaConstant 2 τ c := by
    intro τ hτ s hs c
    rw [thetaConstant_level_two_eq, thetaConstant_level_two_eq]
    exact hε c τ hτ s hs
  have hDetOne5 : ∀ τ, sourceSiegel τ → (siegelDenominator γ τ).det ≠ 0 := fun τ hτ =>
    (symplectic_action_well_defined g γ hγ τ hτ).1.ne_zero
  set T : Matrix (ThetaCharacteristic g 2) (ThetaCharacteristic g 2) ℂ :=
    fun c d => if d = σ c then ζ c / ε c else 0 with hT
  set S : Set ℂ := ((T.charpoly.roots.map fun r => r ^ 2).toFinset : Set ℂ) with hS
  have hSFinite : S.Finite := Finset.finite_toSet _
  have hEigenAll : ∀ τ, sourceSiegel τ → ∀ s, isThetaMultiplier γ τ s →
      s ^ 2 / (siegelDenominator γ τ).det ∈ S := by
    intro τ hτ s hs
    obtain ⟨h, hHSpec, hrel⟩ := hZetaSpec τ hτ
    have hd := hDetOne5 τ hτ
    have hSqEqDet : h ^ 2 = (siegelDenominator γ τ).det := hHSpec
    have hHNeZero : h ≠ 0 := by
      rintro rfl
      exact hd (by rw [← hSqEqDet]; ring)
    set V : ThetaCharacteristic g 2 → ℂ := fun c => thetaConstant 2 τ c with hV
    obtain ⟨c₀, hc₀⟩ := thetaConstant_nonvanishing g 2 (dvd_refl 2) two_pos τ hτ
    have hV0 : V ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
    have hTEigen : T *ᵥ V = (s / h) • V := by
      ext c
      have e1 := hθ τ hτ s hs c
      have e2 := hrel c
      have e : ε c * s * V c = h * ζ c * V (σ c) := by
        rw [hV]; rw [← e1]; exact e2
      simp only [mulVec, dotProduct, hT, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hε0 c) hHNeZero]
      linear_combination -e
    have hKerScalar : (Matrix.scalar _ (s / h) - T) *ᵥ V = 0 := by
      have hScalarMul : (Matrix.scalar (ThetaCharacteristic g 2) (s / h)) *ᵥ V = (s / h) • V := by
        ext c; simp [Matrix.scalar_apply, mulVec_diagonal]
      rw [sub_mulVec, hScalarMul, hTEigen, sub_self]
    have hDetZero : (Matrix.scalar _ (s / h) - T).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).1 ⟨V, hV0, hKerScalar⟩
    have hRootMem : s / h ∈ T.charpoly.roots := by
      rw [Polynomial.mem_roots (T.charpoly_monic.ne_zero), Polynomial.IsRoot, eval_charpoly]
      exact hDetZero
    have : s ^ 2 / (siegelDenominator γ τ).det = (s / h) ^ 2 := by
      rw [← hSqEqDet]; field_simp
    rw [this, hS]
    simp only [Finset.coe_sort_coe, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_coe]
    exact ⟨s / h, hRootMem, rfl⟩
  have huniq : ∀ τ, sourceSiegel τ → ∀ s s', isThetaMultiplier γ τ s → isThetaMultiplier γ τ s' →
      s = s' := by
    intro τ hτ s s' hs hs'
    obtain ⟨c₀, hc₀⟩ := thetaConstant_nonvanishing g 2 (dvd_refl 2) two_pos τ hτ
    have e := (hθ τ hτ s hs c₀).symm.trans (hθ τ hτ s' hs' c₀)
    exact mul_left_cancel₀ (hε0 c₀) (mul_right_cancel₀ hc₀ e)
  set F : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if hτ : sourceSiegel τ then
    (exists_nonzero_theta_scalar hγ h2 hτ).choose ^ 2 / (siegelDenominator γ τ).det else 0 with hFDef
  have hF : ∀ τ (hτ : sourceSiegel τ) s, isThetaMultiplier γ τ s →
      F τ = s ^ 2 / (siegelDenominator γ τ).det := by
    intro τ hτ s hs
    rw [hFDef]
    simp only [dif_pos hτ]
    rw [huniq τ hτ _ s (exists_nonzero_theta_scalar hγ h2 hτ).choose_spec.2 hs]
  have hdc : Continuous fun τ => (siegelDenominator γ τ).det := by
    unfold siegelDenominator
    exact ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  have hcont : ContinuousOn F {τ | sourceSiegel τ} := by
    intro τ₀ hTau0Siegel
    obtain ⟨c₀, hc₀⟩ := thetaConstant_nonvanishing g 2 (dvd_refl 2) two_pos τ₀ hTau0Siegel
    have hContOn : ContinuousOn (fun τ => thetaConstant 2 τ c₀) {τ | sourceSiegel τ} :=
      ((theta_and_frame_continuity g 2).1 c₀).2.mono fun τ hτ => siegel_mem_posImSymmPart hτ
    have hContOnChart : ContinuousOn (fun τ => thetaConstant 2 (siegelAction γ τ) c₀) {τ | sourceSiegel τ} :=
      ((theta_and_frame_continuity g 2).1 c₀).2.comp (continuousOn_siegelAction hγ)
        fun τ hτ => siegel_mem_posImSymmPart (symplectic_action_well_defined g γ hγ τ hτ).2.1
    set G : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ =>
      (thetaConstant 2 (siegelAction γ τ) c₀ / (ε c₀ * thetaConstant 2 τ c₀)) ^ 2 /
        (siegelDenominator γ τ).det with hGEq2
    have hG : ContinuousWithinAt G {τ | sourceSiegel τ} τ₀ :=
      (((hContOnChart τ₀ hTau0Siegel).div (continuousWithinAt_const.mul (hContOn τ₀ hTau0Siegel))
        (mul_ne_zero (hε0 c₀) hc₀)).pow 2).div hdc.continuousWithinAt (hDetOne5 τ₀ hTau0Siegel)
    have hFG : ∀ τ, sourceSiegel τ → thetaConstant 2 τ c₀ ≠ 0 → F τ = G τ := by
      intro τ hτ hNonzero
      obtain ⟨s, -, hs⟩ := exists_nonzero_theta_scalar hγ h2 hτ
      rw [hF τ hτ s hs, hGEq2]
      simp only
      rw [hθ τ hτ s hs c₀]
      have hq : ε c₀ * s * thetaConstant 2 τ c₀ / (ε c₀ * thetaConstant 2 τ c₀) = s := by
        rw [div_eq_iff (mul_ne_zero (hε0 c₀) hNonzero)]; ring
      rw [hq]
    have hNonzero : ∀ᶠ τ in nhdsWithin τ₀ {τ | sourceSiegel τ}, thetaConstant 2 τ c₀ ≠ 0 :=
      (hContOn τ₀ hTau0Siegel).eventually (isOpen_compl_singleton.mem_nhds hc₀)
    have homogeneousEvaluation : F =ᶠ[nhdsWithin τ₀ {τ | sourceSiegel τ}] G := by
      filter_upwards [self_mem_nhdsWithin, hNonzero] with τ hτ hTauNeZero2
      exact hFG τ hτ hTauNeZero2
    exact hG.congr_of_eventuallyEq homogeneousEvaluation (hFG τ₀ hTau0Siegel hc₀)
  have hISiegel : sourceSiegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine ⟨Matrix.isSymm_one.smul I, ?_⟩
    have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    exact Matrix.PosDef.one
  have hmaps : Set.MapsTo F {τ | sourceSiegel τ} S := fun τ hτ => by
    obtain ⟨s, -, hs⟩ := exists_nonzero_theta_scalar hγ h2 hτ
    rw [hF τ hτ s hs]
    exact hEigenAll τ hτ s hs
  refine ⟨F (I • 1), fun τ hτ s hs => ?_⟩
  have hc := convex_siegel.isPreconnected.constant_of_mapsTo hSFinite.isDiscrete hcont hmaps hτ hISiegel
  rw [← hc, hF τ hτ s hs, div_mul_cancel₀ _ (hDetOne5 τ hτ)]

end ArithmeticCore.AbelianHeights2
