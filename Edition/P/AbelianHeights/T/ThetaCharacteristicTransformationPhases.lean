/- Reading edition
Extends a theta transformation identity to shifted characteristics, represents the
transformed fractions modulo integer vectors, and shows the resulting phase raised to 8M²
equals one.
-/

module
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements
public import P.AbelianHeights.S.SymplecticThetaScalarTransformation
public import P.AbelianHeights.S.SymplecticActionOnThetaCharacteristics

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g M : ℕ}

private lemma eq_exp_neg_mul_of_eq_exp_mul {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem theta_transform_shift_characteristic {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * thetaWithComplexCharacteristic τ' d₁ d₂ (P *ᵥ w) =
      s * thetaWithComplexCharacteristic τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    thetaWithComplexCharacteristic τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * thetaWithComplexCharacteristic τ m₁ m₂ z := by
  obtain ⟨v, hVEq⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← hVEq] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have hTranslateEq : z + τ *ᵥ m₁ + m₂ = z + v := by rw [hVEq]; abel
  have hShiftedThetaTransform := theta_eq_exp_mul_zero_characteristic hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have hThetaTransformAtSum := theta_eq_exp_mul_zero_characteristic hτ' d₁ d₂ (P *ᵥ (z + v))
  have hThetaTransformAtZ := theta_eq_exp_mul_zero_characteristic hτ m₁ m₂ z
  rw [hw] at hThetaTransformAtSum
  rw [hTranslateEq] at hThetaTransformAtZ
  have e2 := eq_exp_neg_mul_of_eq_exp_mul hThetaTransformAtSum
  have hThetaTransformAux := eq_exp_neg_mul_of_eq_exp_mul hThetaTransformAtZ
  have hThetaAtSumEq : thetaWithComplexCharacteristic τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * thetaWithComplexCharacteristic τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hShiftedThetaTransform, e2, hThetaAtSumEq, hThetaTransformAux]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have hDOneDotPv : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have hXDotPv : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have hXDotPz : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have hTauPrimeDotSymm : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := dot_product_mul_vec_comm_of_is_symm hτ' _ _
  have hNDotSymm : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := dot_product_mul_vec_comm_of_is_symm hN _ _
  have hMOneDotV : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [hVEq, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * hDOneDotPv + (Real.pi * I) * hTauPrimeDotSymm + (Real.pi * I) * S1 +
      (Real.pi * I) * hXDotPv + (2 * Real.pi * I) * hXDotPz + (Real.pi * I) * hNDotSymm + (Real.pi * I) * hMOneDotV
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        thetaWithComplexCharacteristic τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma mulVec_characteristicFraction (X : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ characteristicFraction M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, characteristicFraction, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem exists_characteristic_integer_shifts (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (h2 : 2 ∣ M) (c : ThetaCharacteristic g M) :
    ∃ k l : Fin g → ℤ,
      characteristicFraction M (actOnCharacteristic γ hM c).1 + intVecToComplex2 k =
          γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) *ᵥ characteristicFraction M c.1 -
            γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *ᵥ characteristicFraction M c.2 +
            (fun j => ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j : ℂ) / 2) ∧
      characteristicFraction M (actOnCharacteristic γ hM c).2 + intVecToComplex2 l =
          γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) *ᵥ characteristicFraction M c.2 -
            γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) *ᵥ characteristicFraction M c.1 +
            (fun j => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j : ℂ) / 2) := by
  obtain ⟨t, rfl⟩ := h2
  have ht : 2 * t / 2 = t := by omega
  set V := characteristicActionMatrix γ *ᵥ characteristicToIntVec c +
    ((2 * t / 2 : ℕ) : ℤ) • symplecticDiagonalShift γ with hV
  have hres := characteristicToIntVec_intVecToCharacteristic hM V
  have hMCast2 : ((2 * t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun j => V (Sum.inl j) / (2 * t : ℕ), fun j => V (Sum.inr j) / (2 * t : ℕ), ?_, ?_⟩
  · ext j
    have h1 : (((actOnCharacteristic γ hM c).1 j : ℕ) : ℤ) = V (Sum.inl j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inl j)
    have h2' : V (Sum.inl j) = (γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j -
        (γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j := by
      simp only [hV, ht, characteristicActionMatrix, characteristicToIntVec, symplecticDiagonalShift,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
    have hDivMod2 := Int.emod_add_mul_ediv (V (Sum.inl j)) (2 * t : ℕ)
    rw [← h1, h2'] at hDivMod2
    have hc := congrArg (fun s : ℤ => (s : ℂ)) hDivMod2
    have hTNeZero4 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, mulVec_characteristicFraction, characteristicFraction, intVecToComplex2]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc
  · ext j
    have h1 : (((actOnCharacteristic γ hM c).2 j : ℕ) : ℤ) = V (Sum.inr j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inr j)
    have h2' : V (Sum.inr j) = (γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j -
        (γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j := by
      simp only [hV, ht, characteristicActionMatrix, characteristicToIntVec, symplecticDiagonalShift,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
      ring
    have hDivMod2 := Int.emod_add_mul_ediv (V (Sum.inr j)) (2 * t : ℕ)
    rw [← h1, h2'] at hDivMod2
    have hc := congrArg (fun s : ℤ => (s : ℂ)) hDivMod2
    have hTNeZero4 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, mulVec_characteristicFraction, characteristicFraction, intVecToComplex2]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc

private theorem characteristic_phase_pow_eq_one (hM : 0 < M) (X Y a b e r l : Fin g → ℤ) :
    exp (2 * Real.pi * I *
      ((fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) / 2 -
        (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) / 2 +
        (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) -
        (fun j => (r j : ℂ) / M) ⬝ᵥ intVecToComplex2 l)) ^ (8 * M ^ 2) = 1 := by
  have hMCast2 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hXY : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) =
      ((∑ j, X j * Y j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hab : (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) =
      ((∑ j, a j * b j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hXe : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) =
      ((∑ j, X j * e j : ℤ) : ℂ) / (2 * M) := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hScaledDotEqSumDiv : (fun j => (r j : ℂ) / M) ⬝ᵥ intVecToComplex2 l = ((∑ j, r j * l j : ℤ) : ℂ) / M := by
    simp only [dotProduct, intVecToComplex2]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [hXY, hab, hXe, hScaledDotEqSumDiv, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨4 * (∑ j, X j * Y j) - 4 * (∑ j, a j * b j) + 4 * M * (∑ j, X j * e j) -
    8 * M * (∑ j, r j * l j), ?_⟩
  push_cast
  field_simp
  ring


private lemma characteristic_vector_eq_cast_div (a : Fin g → Fin M) :
    characteristicFraction M a = fun j => ((((a j : ℕ) : ℤ)) : ℂ) / M := by
  ext j; simp [characteristicFraction]

theorem theta_transform_of_characteristic_act : thetaTransformationAssembly := by
  intro hact hmem hTransform hnz g M hM γ hγ
  rcases Nat.eq_zero_or_pos M with rfl | hGammaProp3
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
      fun τ hτ => ⟨1, 1, 0, one_ne_zero, by simp, fun z c => ?_⟩⟩
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have h : symplecticAction2 γ τ = τ := Subsingleton.elim _ _
      simp [h]
    · exact (c.1 ⟨0, hg⟩).elim0
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hA
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hB
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hC
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hD
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  choose k l hSpec39 using fun c => exists_characteristic_integer_shifts γ hGammaProp3 hM c
  simp only [← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at hSpec39
  let π := characteristicActionEquiv hγ hGammaProp3
  let K : ThetaCharacteristic g M → ℂ := fun c =>
    (D *ᵥ characteristicFraction M c.1 - C *ᵥ characteristicFraction M c.2) ⬝ᵥ
        (A *ᵥ characteristicFraction M c.2 - B *ᵥ characteristicFraction M c.1) / 2 -
      characteristicFraction M c.1 ⬝ᵥ characteristicFraction M c.2 / 2 +
      (D *ᵥ characteristicFraction M c.1 - C *ᵥ characteristicFraction M c.2) ⬝ᵥ d₂
  refine ⟨π, fun c => exp (2 * Real.pi * I * (K c - characteristicFraction M (π c).1 ⬝ᵥ intVecToComplex2 (l c))),
    fun c => ?_, fun T hT => completeSystem_map_actionEquiv hγ hGammaProp3 hM T hT, fun τ hτ => ?_⟩
  ·
    have hX : D *ᵥ characteristicFraction M c.1 - C *ᵥ characteristicFraction M c.2 = fun j =>
        (((γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) - γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hD, hC, mulVec_characteristicFraction, mulVec_characteristicFraction]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    have hY : A *ᵥ characteristicFraction M c.2 - B *ᵥ characteristicFraction M c.1 = fun j =>
        (((γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) - γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hA, hB, mulVec_characteristicFraction, mulVec_characteristicFraction]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    simp only [K]
    rw [hX, hY, characteristic_vector_eq_cast_div c.1, characteristic_vector_eq_cast_div c.2, characteristic_vector_eq_cast_div (π c).1, hd₂]
    exact characteristic_phase_pow_eq_one hGammaProp3 _ _ _ _ _ _ _
  obtain ⟨hT, hInvMem, hA2, hPWeight, hPQ, hNBound⟩ := symplectic_inv_transpose_identities hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := exists_nonzero_symplectic_theta_scalar hact hTransform hnz hγ hτ
  simp only [intMatrixToComplex, ← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at hA2 hPWeight hPQ hNBound hs hInvMem
  set P := (symplecticDenominator γ τ)⁻¹ᵀ with hP
  set N := Cᵀ * P with hN
  refine ⟨s, P, N, hs0, hInvMem, fun z c => ?_⟩
  have hx : symplecticAction2 γ τ *ᵥ (D *ᵥ characteristicFraction M c.1 - C *ᵥ characteristicFraction M c.2) + (A *ᵥ characteristicFraction M c.2 - B *ᵥ characteristicFraction M c.1) =
      P *ᵥ (τ *ᵥ characteristicFraction M c.1 + characteristicFraction M c.2) := by
    rw [mulVec_add, mulVec_mulVec, hPWeight, hA2, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * C = N := by
    have h := hNBound.eq
    simp only [hN, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * D + N * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (D *ᵥ characteristicFraction M c.1 - C *ᵥ characteristicFraction M c.2) = characteristicFraction M c.1 - N *ᵥ (τ *ᵥ characteristicFraction M c.1 + characteristicFraction M c.2) := by
    have hTransposePMulD : Pᵀ * D = 1 - N * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hTransposePMulD, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) *
      thetaWithComplexCharacteristic (symplecticAction2 γ τ) d₁ d₂ (P *ᵥ w) = s * thetaWithComplexCharacteristic τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := theta_transform_shift_characteristic hτ.1 hT.1 hNBound d₁ d₂ s hs'
    (characteristicFraction M c.1) (characteristicFraction M c.2) _ _ z hx hy
  obtain ⟨h1, h2⟩ := hSpec39 c
  rw [← h1, ← h2, theta_add_int_alpha, theta_add_int_beta] at hgen
  rw [theta_series_eq_complex_characteristic, theta_series_eq_complex_characteristic,
    show π c = actOnCharacteristic γ hGammaProp3 c from rfl]
  apply mul_left_cancel₀ (Complex.exp_ne_zero
    (2 * Real.pi * I * (characteristicFraction M (actOnCharacteristic γ hGammaProp3 c).1 ⬝ᵥ intVecToComplex2 (l c))))
  rw [hgen]
  simp only [K, mul_sub, Complex.exp_sub]
  field_simp
  rfl

end ArithmeticCore.AbelianHeights2
