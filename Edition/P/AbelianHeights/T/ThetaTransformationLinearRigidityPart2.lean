/- Reading edition
Uses projective injectivity and nonvanishing of even-level theta vectors to identify the
linear transformation in a congruence action with the inverse transpose of the Siegel
denominator.
-/

module
public import P.AbelianHeights.T.ThetaTransformationMultiplierStatementsPart2
import P.AbelianHeights.T.ThetaModulusRecoveryStatementsPart2
import P.AbelianHeights.T.ThetaTransformationHypotheses
import P.AbelianHeights.N.NonvanishingQuasiPeriodicIsExpQuadratic
import P.AbelianHeights.T.ThetaSeriesDifferentiabilityFromPosDef
import P.AbelianHeights.T.ThetaLatticeTranslation
import P.AbelianHeights.S.SiegelStabilizerFiniteOrder
import P.AbelianHeights.T.TorsionFreeCongruenceSubgroups
import P.AbelianHeights.S.SiegelSymplecticActionLaws
import P.AbelianHeights.S.SiegelIdentityActsTrivially
import P.AbelianHeights.S.SymplecticActionPreservesSiegel

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma matrix_ext_of_mulVec_single {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma int_matrix_cast_injective {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma map_int_cast_complex_mul2 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma map_int_cast_complex_sub (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma map_int_cast_complex_one : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma symplectic_of_lattice_relations (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (hRelEq4 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (hRTau : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = siegelAction (fromBlocks T (-Q) (-S) P) τ ∧
      Rᵀ * (P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ) = 1 := by
  set pComplex := P.map (Int.cast : ℤ → ℂ) with hPc
  set qComplex := Q.map (Int.cast : ℤ → ℂ) with hDenPos
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set tComplex := T.map (Int.cast : ℤ → ℂ) with hCountBound
  have hTransposeR : Rᵀ = Scᵀ * τ' + tComplexᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : tComplexᵀ * Sc = Scᵀ * tComplex := by
    rw [hTransposeR, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (pComplex - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at hRelEq4
    rw [mul_sub, ← Matrix.mul_assoc, hRelEq4, sub_sub_cancel]
  have h3 : τ' * (pComplex - Sc * τ) = tComplex * τ - qComplex := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq hRTau.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : tComplexᵀ * pComplex - Scᵀ * qComplex = 1 := by
    calc tComplexᵀ * pComplex - Scᵀ * qComplex = Scᵀ * (tComplex * τ - qComplex) + tComplexᵀ * (pComplex - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc tComplexᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (pComplex - Sc * τ) := by rw [← h3, hTransposeR, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have hPtTSubQtSEqOne : pComplexᵀ * tComplex - qComplexᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (pComplex - Sc * τ)ᵀ * (tComplex * τ - qComplex) = (tComplex * τ - qComplex)ᵀ * (pComplex - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have hSkewProductEq : (pComplex - Sc * τ)ᵀ * (tComplex * τ - qComplex) - (tComplex * τ - qComplex)ᵀ * (pComplex - Sc * τ) =
      (qComplexᵀ * pComplex - pComplexᵀ * qComplex) + (pComplexᵀ * tComplex - qComplexᵀ * Sc - 1) * τ - τ * (tComplexᵀ * pComplex - Scᵀ * qComplex - 1) -
        τ * (Scᵀ * tComplex - tComplexᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, hPtTSubQtSEqOne, h1] at hSkewProductEq
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at hSkewProductEq
  rw [eq_comm, sub_eq_zero] at hSkewProductEq
  have hTtSEqStT : Tᵀ * S = Sᵀ * T := int_matrix_cast_injective (by
    rw [map_int_cast_complex_mul2, map_int_cast_complex_mul2, transpose_map, transpose_map]; exact h1)
  have hTtPSubStQEqOne : Tᵀ * P - Sᵀ * Q = 1 := int_matrix_cast_injective (by
    rw [map_int_cast_complex_sub, map_int_cast_complex_mul2, map_int_cast_complex_mul2, transpose_map, transpose_map, map_int_cast_complex_one]; exact h4)
  have hQtPEqPtQ : Qᵀ * P = Pᵀ * Q := int_matrix_cast_injective (by
    rw [map_int_cast_complex_mul2, map_int_cast_complex_mul2, transpose_map, transpose_map]; exact hSkewProductEq)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_, h2⟩
  · simp [transpose_neg, hTtSEqStT]
  · simp [transpose_neg, hQtPEqPtQ]
  · simpa [transpose_neg] using hTtPSubStQEqOne
  · have hXR : (pComplex - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [siegelAction, siegelDenominator, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← hDenPos, ← hCountBound, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma int_vec_cast_add (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma int_vec_cast_smul (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma int_vec_cast_single (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma int_vec_cast_zero : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma weierstrass_point_add2 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    periodVector2 τ (p + r) (q + s) = periodVector2 τ p q + periodVector2 τ r s := by
  simp only [periodVector2, int_vec_cast_add, mulVec_add]
  abel

private lemma latticePoint_smul (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    periodVector2 τ (k • p) (k • q) = (k : ℂ) • periodVector2 τ p q := by
  simp only [periodVector2, int_vec_cast_smul, mulVec_smul, smul_add]

private def matrixOfColumns (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma matrixOfColumns_mulVec_single (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrixOfColumns v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrixOfColumns]

private lemma intCast_mulVec_single (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma theta_lattice_translation_scaled (hq : ThetaTranslationFormula) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : ThetaCharacteristic g N) :
    thetaSeries N τ (z + (N : ℂ) • periodVector2 τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * thetaSeries N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [latticePoint_smul, Int.cast_natCast, int_vec_cast_smul, int_vec_cast_smul, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have hScaledPDotShift : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hFractionDotScaledQ : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hScaledPDotShift, hFractionDotScaledQ, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma eq_zero_of_exp_affine_eq_one {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma quadratic_form_on_lattice_point (hq : ThetaTranslationFormula) (hnz : EvenLevelThetaNonvanishing) {N : ℕ}
    (hNPos : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : sourceSiegel τ) (hτ' : sourceSiegel τ')
    (hF : ∀ z, thetaVector N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • thetaVector N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ periodVector2 τ p q = periodVector2 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ periodVector2 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have hNormNe9 : N ≠ 0 := by omega
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hNormNe9
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set pPrimeComplex : Fin g → ℂ := fun j => (p' j : ℂ) with hPLeC1L
  set lam : Fin g → ℂ := (N : ℂ) • periodVector2 τ p q with hLamPos11
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pPrimeComplex ⬝ᵥ τ' *ᵥ pPrimeComplex))) - 2 * Real.pi * I * ((N : ℂ) * (pPrimeComplex ⬝ᵥ w))
  have hExpDifferenceEqOne : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hNPos hN2 hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have hShiftEq12 : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • periodVector2 τ' p' q' := by
      rw [mulVec_add, hLamPos11, mulVec_smul, hl]
      abel
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [hShiftEq12, theta_lattice_translation_scaled hq hNormNe9 τ' hτ'.1, e2, hLamPos11, theta_lattice_translation_scaled hq hNormNe9 τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', hLamPos11, hpc, hPLeC1L]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have hDifferenceAlongLine : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (pPrimeComplex ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ pPrimeComplex)) = 0 := by
    intro v
    have h := eq_zero_of_exp_affine_eq_one fun t => by rw [← hDifferenceAlongLine v t]; exact hExpDifferenceEqOne (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (pPrimeComplex ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have hLinearCoeffEq : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ pPrimeComplex) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [hLamPos11, mulVec_smul] at hLinearCoeffEq
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun hLinearCoeffEq j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ periodVector2 τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ pPrimeComplex) j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp

private lemma exp_sub_add_rearrange (U V W : ℂ) : exp (U - V + W) = exp U * exp (W - V) := by
  rw [← exp_add]
  ring_nf

private lemma lattice_image_congruent (hInj : thetaEvenLevelEquivTranslate) {M : ℕ} (hMPos10 : 0 < M)
    (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (hτ' : sourceSiegel τ')
    (hAllZ : ∀ z, ProjectivelyEqualThetaVectors M τ τ' z (R *ᵥ z)) (p q : Fin g → ℤ) :
    ∃ p'' q'' : Fin g → ℤ, R *ᵥ periodVector2 τ p q =
      periodVector2 τ' (p + (M : ℤ) • p'') (q + (M : ℤ) • q'') := by
  obtain ⟨κ, hκ, hKappaSpec⟩ := hAllZ (periodVector2 τ p q)
  obtain ⟨hPropLeft, hPropMid, hPropRight⟩ := hAllZ 0
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  have key : ProjectivelyEqualThetaVectors M τ' τ' (periodVector2 τ' p q) (R *ᵥ periodVector2 τ p q) := by
    refine ⟨κ * exp (-(Real.pi * I * (pc ⬝ᵥ τ *ᵥ pc))) /
      (hPropLeft * exp (-(Real.pi * I * (pc ⬝ᵥ τ' *ᵥ pc)))),
      div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (mul_ne_zero hPropMid (exp_ne_zero _)), ?_⟩
    funext c
    have e1 := congrFun hKappaSpec c
    have e0 := congrFun hPropRight c
    have hAtTau := theta_translation_formula g M τ 0 p q c hτ.1
    have hAtTauPrime := theta_translation_formula g M τ' 0 p q c hτ'.1
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul, mulVec_zero, zero_add]
      at e1 e0 hAtTau hAtTauPrime ⊢
    rw [exp_sub_add_rearrange] at hAtTau hAtTauPrime
    rw [e1, hAtTau, hAtTauPrime, e0, hpc]
    field_simp
  obtain ⟨p'', q'', he⟩ := hInj g M τ' _ _ hMPos10 hM2 hτ' key
  refine ⟨p'', q'', ?_⟩
  rw [he, weierstrass_point_add2, latticePoint_smul]
  push_cast
  rfl

private lemma exists_congruent_integer_blocks (hInj : thetaEvenLevelEquivTranslate) {M : ℕ}
    (hMPos10 : 0 < M) (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (hτ' : sourceSiegel τ')
    (hAllZ : ∀ z, ProjectivelyEqualThetaVectors M τ τ' z (R *ᵥ z)) :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, IsCongruentToIdentity M (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose hInput30 blockLeft hf using lattice_image_congruent hInj hMPos10 hM2 hτ hτ' hAllZ
  refine ⟨matrixOfColumns fun j => Pi.single j 1 + (M : ℤ) • hInput30 (Pi.single j 1) 0,
    matrixOfColumns fun j => 0 + (M : ℤ) • blockLeft (Pi.single j 1) 0,
    matrixOfColumns fun j => 0 + (M : ℤ) • hInput30 0 (Pi.single j 1),
    matrixOfColumns fun j => Pi.single j 1 + (M : ℤ) • blockLeft 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrixOfColumns, Pi.single_apply, one_apply, fromBlocks, Matrix.sub_apply]
  · refine matrix_ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, matrixOfColumns_mulVec_single,
      matrixOfColumns_mulVec_single]
    have := hf (Pi.single j 1) 0
    unfold periodVector2 at this
    rw [int_vec_cast_single, int_vec_cast_zero, add_zero] at this
    exact this
  · refine matrix_ext_of_mulVec_single fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, matrixOfColumns_mulVec_single, matrixOfColumns_mulVec_single]
    have := hf 0 (Pi.single j 1)
    unfold periodVector2 at this
    rw [int_vec_cast_single, int_vec_cast_zero, mulVec_zero, zero_add] at this
    exact this

private lemma eq_of_congruent_same_action {M : ℕ} (hM : 3 ≤ M)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hc : IsCongruentToIdentity M γ) (hc' : IsCongruentToIdentity M γ')
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (he : siegelAction γ' τ = siegelAction γ τ) :
    γ' = γ := by
  let G : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  set gInvMat : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) with hIntegrable
  have hGInvSymp : gInvMat ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hl : gInvMat * γ = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  have hr : γ * gInvMat = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  set δ := gInvMat * γ' with hδ
  have hDeltaSymp : δ ∈ symplecticGroup (Fin g) ℤ := Submonoid.mul_mem _ hGInvSymp hγ'
  have hfix : siegelAction δ τ = τ := by
    have hActedProp : sourceSiegel (siegelAction δ τ) := (symplectic_action_well_defined2 g δ τ hDeltaSymp hτ).2
    have h1 : siegelAction γ (siegelAction δ τ) = siegelAction γ τ := by
      rw [← (siegel_action_properties2 g γ δ τ hγ hDeltaSymp hτ).1, hδ, ← Matrix.mul_assoc, hr,
        Matrix.one_mul, he]
    have h2 := congrArg (siegelAction gInvMat) h1
    rw [← (siegel_action_properties2 g gInvMat γ _ hGInvSymp hγ hActedProp).1,
      ← (siegel_action_properties2 g gInvMat γ τ hGInvSymp hγ hτ).1, hl, identity_acts_trivially,
      identity_acts_trivially] at h2
    exact h2
  obtain ⟨k, hk, hFixK⟩ := stabilizer_finite_order g δ τ hDeltaSymp hτ hfix
  have hCongMDelta : IsCongruentToIdentity M δ := by
    intro i j
    have hsub : δ - 1 = gInvMat * ((γ' - 1) - (γ - 1)) := by
      rw [hδ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hl, Matrix.mul_one]
      abel
    rw [hsub, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (by
      rw [Matrix.sub_apply]; exact dvd_sub (hc' l j) (hc l j)) _
  have h1 := finite_order_congruence_trivial (Fin g ⊕ Fin g) δ M k hM hk hFixK hCongMDelta
  calc γ' = γ * δ := by rw [hδ, ← Matrix.mul_assoc, hr, Matrix.one_mul]
    _ = γ := by rw [h1, Matrix.mul_one]

private def scaledIntVec (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def translationExponent (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (scaledIntVec N p ⬝ᵥ τ *ᵥ scaledIntVec N p)) -
    2 * Real.pi * I * (scaledIntVec N p ⬝ᵥ z)

private lemma thetaVector_lattice_translation (hQ : ThetaTranslationFormula) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    thetaVector N τ (z + (N : ℂ) • periodVector2 τ p q) =
      exp (translationExponent N τ p z) • thetaVector N τ z := by
  funext c
  simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
  rw [theta_lattice_translation_scaled hQ hN τ hτ z p q c]
  have hScaledVec : scaledIntVec N p = (N : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp [scaledIntVec]
  simp only [translationExponent, hScaledVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring_nf

private lemma differentiable_affine_map (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma exists_quadratic_exp_factor (hV : EvenLevelThetaNonvanishing) (hI : thetaEvenLevelEquivTranslate)
    {N : ℕ} (hNPos : 0 < N) (hN2 : 2 ∣ N) {τ τ' R : Matrix (Fin g) (Fin g) ℂ} {b : Fin g → ℂ}
    (hτ : sourceSiegel τ) (hτ' : sourceSiegel τ') (hAllZ : ∀ z, ProjectivelyEqualThetaVectors N τ τ' z (R *ᵥ z + b)) :
    ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
      thetaVector N τ' (R *ᵥ z + b) = exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) •
        thetaVector N τ z := by
  have hD := theta_series_differentiable
  have hQ := theta_translation_formula
  have hE := nonvanishing_quasiperiodic_exp_quadratic
  have hNormNe9 : N ≠ 0 := by omega
  choose κ hQuad3 hκ using hAllZ
  have hθ : ∀ z, thetaVector N τ z ≠ 0 := fun z => hV g N τ z hNPos hN2 hτ
  have hcomp : ∀ z c, thetaSeries N τ z c ≠ 0 →
      κ z = thetaSeries N τ' (R *ᵥ z + b) c / thetaSeries N τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, thetaSeries N τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have hEventuallyNe : ∀ᶠ z in nhds z0, thetaSeries N τ z c ≠ 0 :=
      (hD g N τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => thetaSeries N τ' (R *ᵥ z + b) c) z0 :=
      ((hD g N τ' c hτ').comp (differentiable_affine_map R b)) z0
    have hden : DifferentiableAt ℂ (fun z => thetaSeries N τ z c) z0 := hD g N τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [hEventuallyNe] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (N : ℂ) • periodVector2 τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        thetaVector N τ' (R *ᵥ z + b + R *ᵥ ((N : ℂ) • periodVector2 τ p q)) =
        (κ (z + (N : ℂ) • periodVector2 τ p q) * exp (translationExponent N τ p z) / κ z) •
          thetaVector N τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ ((N : ℂ) • periodVector2 τ p q) =
          R *ᵥ (z + (N : ℂ) • periodVector2 τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, thetaVector_lattice_translation hQ hNormNe9 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [hQuad3 z]
    obtain ⟨p', q', hpq⟩ := hI g N τ' (R *ᵥ 0 + b)
      (R *ᵥ 0 + b + R *ᵥ ((N : ℂ) • periodVector2 τ p q)) hNPos hN2 hτ'
      ⟨_, div_ne_zero (mul_ne_zero (hQuad3 _) (exp_ne_zero _)) (hQuad3 0), hshift 0⟩
    have hShiftEq12 : R *ᵥ ((N : ℂ) • periodVector2 τ p q) = (N : ℂ) • periodVector2 τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (scaledIntVec N p' ᵥ* R) +
        (2 * Real.pi * I) • scaledIntVec N p,
      -(Real.pi * I * (scaledIntVec N p' ⬝ᵥ τ' *ᵥ scaledIntVec N p')) -
        2 * Real.pi * I * (scaledIntVec N p' ⬝ᵥ b) +
        Real.pi * I * (scaledIntVec N p ⬝ᵥ τ *ᵥ scaledIntVec N p), fun z => ?_⟩
    have hz := hshift z
    rw [hShiftEq12, thetaVector_lattice_translation hQ hNormNe9 hτ'.1] at hz
    have hSmulCancel := smul_left_injective ℂ (hV g N τ' (R *ᵥ z + b) hNPos hN2 hτ') hz
    have hQuasiPeriod : κ (z + (N : ℂ) • periodVector2 τ p q) =
        exp (translationExponent N τ' p' (R *ᵥ z + b) - translationExponent N τ p z) * κ z := by
      rw [exp_sub, hSmulCancel]
      field_simp [hQuad3 z, exp_ne_zero]
    rw [hQuasiPeriod]
    congr 2
    simp only [translationExponent, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, hFormEq⟩ := hE g N τ κ (by omega) hτ hdiff hQuad3 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, hFormEq z]⟩

private lemma linear_map_eq_inv_transpose_denominator (hInj : thetaEvenLevelEquivTranslate)
    (hnz : EvenLevelThetaNonvanishing) {M : ℕ} (hM : 3 ≤ M) (hM2 : 2 ∣ M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hcong : IsCongruentToIdentity M γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {A : Matrix (Fin g) (Fin g) ℂ} {h : (Fin g → ℂ) → ℂ}
    (hθ : ∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * thetaSeries M τ z c) :
    A = (siegelDenominator γ τ)⁻¹ᵀ := by
  have hMPos10 : 0 < M := by omega
  have hτ' : sourceSiegel (siegelAction γ τ) := (symplectic_action_well_defined2 g γ τ hγ hτ).2
  have hAllZ : ∀ z, ProjectivelyEqualThetaVectors M τ (siegelAction γ τ) z (A *ᵥ z) := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g M (siegelAction γ τ) (A *ᵥ z) hMPos10 hM2 hτ')
    have hz : h z ≠ 0 := by
      intro h0
      apply hc
      simp only [thetaVector, Pi.zero_apply]
      rw [hθ z c, h0, zero_mul]
    refine ⟨h z, hz, funext fun c => ?_⟩
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
    exact hθ z c
  obtain ⟨coeffMat, l, c0, hF⟩ := exists_quadratic_exp_factor hnz hInj hMPos10 hM2 (b := 0) hτ hτ'
    (by simpa only [add_zero] using hAllZ)
  obtain ⟨P, Q, S, T, hBlockRel, hRTau, hR⟩ := exists_congruent_integer_blocks hInj hMPos10 hM2 hτ hτ' hAllZ
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (coeffMat + coeffMatᵀ) with hBEq8
  have hBSymm : B.IsSymm := by
    rw [IsSymm, hBEq8, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hFormAt := quadratic_form_on_lattice_point theta_translation_formula hnz hMPos10 hM2 hτ hτ' hF
  have hBasisImageTau : ∀ j, periodVector2 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [periodVector2, int_vec_cast_single, int_vec_cast_zero, add_zero]
  have hBasisImageId : ∀ j, periodVector2 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [periodVector2, int_vec_cast_single, int_vec_cast_zero, mulVec_zero, zero_add]
  have hRelEq4 : B * τ = 1 - Aᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine matrix_ext_of_mulVec_single fun j => ?_
    have h := hFormAt (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [hBasisImageTau, mulVec_mulVec, hRTau, add_mulVec, ← mulVec_mulVec, intCast_mulVec_single,
        intCast_mulVec_single]
      rfl)
    rw [hBasisImageTau, mulVec_mulVec, int_vec_cast_single] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, intCast_mulVec_single]
  have hBS : B = -(Aᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine matrix_ext_of_mulVec_single fun j => ?_
    have h := hFormAt 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [hBasisImageId, hR, add_mulVec, ← mulVec_mulVec, intCast_mulVec_single, intCast_mulVec_single]
      rfl)
    rw [hBasisImageId, int_vec_cast_zero, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, intCast_mulVec_single]
  obtain ⟨symElem, hact, hinv⟩ :=
    symplectic_of_lattice_relations τ (siegelAction γ τ) A B P Q S T hτ.1 hτ'.1 hBSymm hBS hRelEq4 hRTau hR
  have heq := eq_of_congruent_same_action hM hγ symElem hcong hBlockRel hτ hact.symm
  have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
    intro X; ext; simp
  have hden : siegelDenominator (fromBlocks T (-Q) (-S) P) τ =
      P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ := by
    simp only [siegelDenominator, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [hn, neg_mul, neg_add_eq_sub]
  have hATransposeInv : Aᵀ = (siegelDenominator γ τ)⁻¹ := by
    rw [← heq, hden]
    exact (inv_eq_left_inv hinv).symm
  rw [← hATransposeInv, transpose_transpose]

theorem theta_linear_rigidity_of_injectivity : matrixUniquenessFromInputs := by
  intro hInj hnz g M hM hK γ hγ hcong τ hτ A h hθ
  refine ⟨?_, ?_⟩
  · exact isUnit_iff_ne_zero.2 (symplectic_action_well_defined2 g γ τ hγ hτ).1
  · have hSixLeM : 6 ≤ M := Nat.le_of_dvd hM hK
    exact linear_map_eq_inv_transpose_denominator hInj hnz (by omega)
      (dvd_trans (by norm_num : (2 : ℕ) ∣ 6) hK) hγ hcong hτ hθ

end ArithmeticCore.AbelianHeights2
