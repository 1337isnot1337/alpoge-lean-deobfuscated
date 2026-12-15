/- Reading edition
Combines the theta congruence transformation formula with continuity of theta series and
inverse symplectic denominators to obtain continuous transformation factors on the Siegel
domain.
-/

module

public import P.AbelianHeights.T.ThetaTransformationFormulaStatement
import P.AbelianHeights.S.SymplecticThetaScalarTransformation
import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2
import P.AbelianHeights.F.FourierExpansionAndThetaSpanning
import P.AbelianHeights.T.ThetaSeriesJointSmoothness
import P.AbelianHeights.T.ThetaFunctionNonvanishing
import P.AbelianHeights.R.ReducedChartPartialInversion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma mulVec_dot_eq_dot_transpose_mulVec (Z : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
    (Z *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Zᵀ *ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma symplectic_block_transpose_parity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {t : ℤ} (ht : t ≠ 0) {α β κ δ : Matrix (Fin g) (Fin g) ℤ}
    (hA : γ.toBlocks₁₁ = 1 + (2 * t) • α) (hB : γ.toBlocks₁₂ = (2 * t) • β)
    (hC : γ.toBlocks₂₁ = (2 * t) • κ) (hD : γ.toBlocks₂₂ = 1 + (2 * t) • δ) :
    βᵀ = β + (2 : ℤ) • (t • (β * αᵀ - α * βᵀ)) ∧ κᵀ = κ + (2 : ℤ) • (t • (κ * δᵀ - δ * κᵀ)) ∧
      δᵀ = α + (2 : ℤ) • (-α - t • (α * δᵀ - β * κᵀ)) := by
  obtain ⟨-, -, -, hAB, hCD, hAD⟩ :=
    symplectic_block_relations5 (fromBlocks_toBlocks_mem_symplectic hγ)
  rw [hA, hB] at hAB
  rw [hC, hD] at hCD
  rw [hA, hB, hC, hD] at hAD
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hAB hCD hAD
  have h2t : (2 * t : ℤ) ≠ 0 := by positivity
  refine ⟨smul_right_injective _ h2t ?_, smul_right_injective _ h2t ?_,
    smul_right_injective _ h2t ?_⟩
  · linear_combination (norm := module) hAB
  · linear_combination (norm := module) -hCD
  · linear_combination (norm := module) hAD

private def thetaPhaseNumerator (α β κ δ : Matrix (Fin g) (Fin g) ℤ) (N M : ℤ) (a b : Fin g → ℤ) : ℤ :=
  (N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ b - a ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)) +
    M * ((N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)))

private lemma dvd_theta_phase_numerator_sub {α β κ δ X₁ X₂ X₃ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : βᵀ = β + (2 : ℤ) • X₁) (h₂ : κᵀ = κ + (2 : ℤ) • X₂) (h₃ : δᵀ = α + (2 : ℤ) • X₃) (N t : ℤ)
    (a b u v : Fin g → ℤ) :
    2 * (N * (2 * t)) ∣ thetaPhaseNumerator α β κ δ N (N * (2 * t)) (a + (2 * t) • u) (b + (2 * t) • v) -
      thetaPhaseNumerator α β κ δ N (N * (2 * t)) a b := by
  have hDeltaDotExpand : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [mulVec_dot_eq_dot_transpose_mulVec, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [mulVec_dot_eq_dot_transpose_mulVec, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hKappaDotComm : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
  have hKappaDotExpand : (κ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ κ *ᵥ v + 2 * (b ⬝ᵥ X₂ *ᵥ v) := by
    rw [mulVec_dot_eq_dot_transpose_mulVec, h₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hBetaDotExpand : a ⬝ᵥ β *ᵥ u = u ⬝ᵥ β *ᵥ a + 2 * (u ⬝ᵥ X₁ *ᵥ a) := by
    rw [dotProduct_comm, mulVec_dot_eq_dot_transpose_mulVec, h₁, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  refine ⟨(u ⬝ᵥ X₃ *ᵥ b + a ⬝ᵥ X₃ *ᵥ v - b ⬝ᵥ κ *ᵥ v - b ⬝ᵥ X₂ *ᵥ v + u ⬝ᵥ β *ᵥ a +
      u ⬝ᵥ X₁ *ᵥ a) +
    t * ((δ *ᵥ u) ⬝ᵥ v - (κ *ᵥ v) ⬝ᵥ v - u ⬝ᵥ α *ᵥ v + u ⬝ᵥ β *ᵥ u) +
    N * N * t * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ b - β *ᵥ a) + (δ *ᵥ a - κ *ᵥ b) ⬝ᵥ (α *ᵥ v - β *ᵥ u)) +
    N * N * t * (2 * t) * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ v - β *ᵥ u)), ?_⟩
  simp only [thetaPhaseNumerator, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub,
    smul_add]
  linear_combination (N * (2 * t)) * (hDeltaDotExpand + G2 - hKappaDotComm - hKappaDotExpand + hBetaDotExpand)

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
  obtain ⟨v, hWitness⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← hWitness] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have hTranslateEq : z + τ *ᵥ m₁ + m₂ = z + v := by rw [hWitness]; abel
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
  have hMOneDotV : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [hWitness, dotProduct_add]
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

private lemma mul_vec_characteristic_vector {M : ℕ} (X : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ characteristicFraction M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, characteristicFraction, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma intVecToComplex_add (u v : Fin g → ℤ) : intVecToComplex2 (u + v) = intVecToComplex2 u + intVecToComplex2 v := by
  ext j; simp [intVecToComplex2]

private lemma intCast_dotProduct2 (u v : Fin g → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℂ) = intVecToComplex2 u ⬝ᵥ intVecToComplex2 v := by
  simp [dotProduct, intVecToComplex2]

private lemma characteristicFraction_eq_inv_smul {M : ℕ} (a : Fin g → Fin M) :
    characteristicFraction M a = (M : ℂ)⁻¹ • intVecToComplex2 (fun j => ((a j : ℕ) : ℤ)) := by
  ext j; simp [characteristicFraction, intVecToComplex2, div_eq_inv_mul]

private lemma shifted_characteristic_phase_expand {M : ℕ} (hM : 0 < M) (a b p q e : Fin g → ℤ) :
    ((M : ℂ)⁻¹ • intVecToComplex2 a + intVecToComplex2 p) ⬝ᵥ ((M : ℂ)⁻¹ • intVecToComplex2 b + intVecToComplex2 q) / 2 -
        ((M : ℂ)⁻¹ • intVecToComplex2 a) ⬝ᵥ ((M : ℂ)⁻¹ • intVecToComplex2 b) / 2 +
        ((M : ℂ)⁻¹ • intVecToComplex2 a + intVecToComplex2 p) ⬝ᵥ intVecToComplex2 e =
      ((M : ℂ)⁻¹ • intVecToComplex2 a) ⬝ᵥ intVecToComplex2 (q + e) +
        ((p ⬝ᵥ b - a ⬝ᵥ q + (M : ℤ) * (p ⬝ᵥ q) : ℤ) : ℂ) / (2 * M) + ((p ⬝ᵥ e : ℤ) : ℂ) := by
  have hMCast2 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [intVecToComplex_add, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, intCast_dotProduct2]
  field_simp
  ring

private theorem exists_theta_congruence_phase_formula (g N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        IsCongruentToIdentity (M * N) γ → ∃ ε : ThetaCharacteristic g M → ℂ, (∀ c, ε c ≠ 0) ∧
          (∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c') ∧
          ∀ τ, sourceSiegel τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
            thetaSeries M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
              s * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
                (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaSeries M τ z c := by
  refine ⟨2 * N, by omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  obtain ⟨t, hMEqEvenMul⟩ : ∃ t : ℕ, M = N * (2 * t) := by
    obtain ⟨k, hk⟩ := hKM
    exact ⟨k, by rw [hk]; ring⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at hMEqEvenMul; omega
    · exact h
  have hCastMEqEvenMul : (M : ℤ) = N * (2 * t) := by rw [hMEqEvenMul]; push_cast; ring
  set r : ℤ := N * N * t with hr
  have hr0 : r ≠ 0 := by positivity
  have hT : ((M * N : ℕ) : ℤ) = 2 * r := by push_cast; rw [hCastMEqEvenMul, hr]; ring
  have hc : ∀ i j, ∃ k : ℤ, (γ - 1) i j = 2 * r * k := fun i j => by
    obtain ⟨k, hk⟩ := hcong i j
    exact ⟨k, by rw [hk, hT]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∀ i j, (γ - 1) i j = 2 * r * Γ i j :=
    ⟨fun i j => (hc i j).choose, fun i j => (hc i j).choose_spec⟩
  set α := Γ.toBlocks₁₁ with hα
  set β := Γ.toBlocks₁₂ with hβ
  set κ := Γ.toBlocks₂₁ with hκ
  set δ := Γ.toBlocks₂₂ with hδ
  have hA₁ : γ.toBlocks₁₁ = 1 + (2 * r) • α := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inl.injEq] at this
    simp only [hα, toBlocks₁₁, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  have hB₁ : γ.toBlocks₁₂ = (2 * r) • β := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hβ, toBlocks₁₂, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hC₁ : γ.toBlocks₂₁ = (2 * r) • κ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hκ, toBlocks₂₁, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hBottomRightEq : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := symplectic_block_transpose_parity hγ hr0 hA₁ hB₁ hC₁ hBottomRightEq
  obtain ⟨W, hW⟩ : ∃ W : ThetaCharacteristic g M → ℤ, ∀ c, W c = thetaPhaseNumerator α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have hMCast2 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))),
    fun _ => Complex.exp_ne_zero _, fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [hMEqEvenMul, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v hWitness using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := hWitness j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    obtain ⟨k, hk⟩ := dvd_theta_phase_numerator_sub h₁ h₂ h₃ N t (fun j => ((c'.1 j : ℕ) : ℤ))
      (fun j => ((c'.2 j : ℕ) : ℤ)) u v
    have hWShift : W c = W c' + 2 * M * k := by
      rw [hW, hW, ha, hb, hCastMEqEvenMul]; linear_combination hk
    have hExpIntPeriod : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by ring⟩
    have hsplit : 2 * Real.pi * I * (((W c' + 2 * M * k : ℤ) : ℂ) / (2 * M)) =
        2 * Real.pi * I * ((W c' : ℂ) / (2 * M)) + 2 * Real.pi * I * (k : ℂ) := by
      push_cast
      field_simp
    simp only
    rw [hWShift, hsplit, Complex.exp_add, hExpIntPeriod, mul_one]
  have hact := symplectic_action_well_defined
  set blockAC := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hCeilBound3
  set blockBC := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set blockCC := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hMapEq48
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hCoeffZero25
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, hInvMem, hA2, hPWeight, hPQ, hNBound⟩ := symplectic_inv_transpose_identities hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := exists_nonzero_symplectic_theta_scalar hact theta_functions_spanned_by_basis
    theta_not_identically_zero hγ hτ
  simp only [intMatrixToComplex, ← hCeilBound3, ← hBc, ← hMapEq48, ← hCoeffZero25, ← hd₁, ← hd₂] at hA2 hPWeight hPQ hNBound hs hInvMem
  set P := (symplecticDenominator γ τ)⁻¹ᵀ with hP
  set transposeMulP := blockCCᵀ * P with hWeightBound
  refine ⟨s, hs0, fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set pVec : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with hvAux6
  set qVec : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
  set e₁ : Fin g → ℤ := fun i => r * (κ * γ.toBlocks₂₂ᵀ) i i with he₁
  set e₂ : Fin g → ℤ := fun i => r * (γ.toBlocks₁₁ * βᵀ) i i with he₂
  have hFirstDEq : d₁ = intVecToComplex2 e₁ := by
    ext i
    simp only [hd₁, he₁, intVecToComplex2]
    rw [hC₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hSecondDEq : d₂ = intVecToComplex2 e₂ := by
    ext i
    simp only [hd₂, he₂, intVecToComplex2]
    rw [hB₁, transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hFirstBlockDiff : Dc *ᵥ characteristicFraction M c.1 - blockCC *ᵥ characteristicFraction M c.2 =
      characteristicFraction M c.1 + intVecToComplex2 pVec := by
    rw [hCoeffZero25, hMapEq48, mul_vec_characteristic_vector, mul_vec_characteristic_vector]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * pVec j := by
      rw [hBottomRightEq, hC₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hvAux6, Pi.sub_apply]
      rw [hCastMEqEvenMul, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, characteristicFraction, intVecToComplex2]
    field_simp
    simp only [ha] at hIc
    linear_combination hIc
  have hSecondBlockDiff : blockAC *ᵥ characteristicFraction M c.2 - blockBC *ᵥ characteristicFraction M c.1 =
      characteristicFraction M c.2 + intVecToComplex2 qVec := by
    rw [hCeilBound3, hBc, mul_vec_characteristic_vector, mul_vec_characteristic_vector]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * qVec j := by
      rw [hA₁, hB₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hqv, Pi.sub_apply]
      rw [hCastMEqEvenMul, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, characteristicFraction, intVecToComplex2]
    field_simp
    simp only [hb] at hIc
    linear_combination hIc
  have hx : symplecticAction2 γ τ *ᵥ (Dc *ᵥ characteristicFraction M c.1 - blockCC *ᵥ characteristicFraction M c.2) +
      (blockAC *ᵥ characteristicFraction M c.2 - blockBC *ᵥ characteristicFraction M c.1) =
      P *ᵥ (τ *ᵥ characteristicFraction M c.1 + characteristicFraction M c.2) := by
    rw [mulVec_add, mulVec_mulVec, hPWeight, hA2, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * blockCC = transposeMulP := by
    have h := hNBound.eq
    simp only [hWeightBound, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + transposeMulP * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ characteristicFraction M c.1 - blockCC *ᵥ characteristicFraction M c.2) =
      characteristicFraction M c.1 - transposeMulP *ᵥ (τ *ᵥ characteristicFraction M c.1 + characteristicFraction M c.2) := by
    have hTransposePMulD : Pᵀ * Dc = 1 - transposeMulP * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hTransposePMulD, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [hFirstBlockDiff, hSecondBlockDiff] at hx
  rw [hFirstBlockDiff] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ transposeMulP *ᵥ w))) *
      thetaWithComplexCharacteristic (symplecticAction2 γ τ) d₁ d₂ (P *ᵥ w) = s * thetaWithComplexCharacteristic τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := theta_transform_shift_characteristic hτ.1 hTs.1 hNBound d₁ d₂ s hs'
    (characteristicFraction M c.1) (characteristicFraction M c.2) _ _ z hx hy
  have hx1 : characteristicFraction M c.1 + intVecToComplex2 pVec + intVecToComplex2 e₁ =
      characteristicFraction M c.1 + intVecToComplex2 (pVec + e₁) := by rw [intVecToComplex_add, add_assoc]
  have hy1 : characteristicFraction M c.2 + intVecToComplex2 qVec + intVecToComplex2 e₂ =
      characteristicFraction M c.2 + intVecToComplex2 (qVec + e₂) := by rw [intVecToComplex_add, add_assoc]
  rw [hFirstDEq, hSecondDEq, hx1, hy1, theta_add_int_alpha, theta_add_int_beta,
    characteristicFraction_eq_inv_smul c.1, characteristicFraction_eq_inv_smul c.2, shifted_characteristic_phase_expand hM] at hgen
  rw [show siegelAction γ τ = symplecticAction2 γ τ from rfl, theta_series_eq_complex_characteristic,
    theta_series_eq_complex_characteristic, characteristicFraction_eq_inv_smul c.1, characteristicFraction_eq_inv_smul c.2]
  have hWExpand : W c = pVec ⬝ᵥ b - a ⬝ᵥ qVec + (M : ℤ) * (pVec ⬝ᵥ qVec) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((pVec ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨pVec ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • intVecToComplex2 a) ⬝ᵥ intVecToComplex2 (qVec + e₂))))
  rw [hgen]
  simp only [hWExpand, ha, hb, mul_add, Complex.exp_add, hpe]
  ring


private lemma perturbedPeriod_coords_sub {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hSymm10 : τ₀.IsSymm) : perturbedPeriod τ₀ (symmetricMatrixCoords (τ - τ₀)) = τ := by
  change τ₀ + symmetricMatrixOfCoords (symmetricMatrixCoords (τ - τ₀)) = τ
  rw [matrix_of_symmetric_coords (hτ.sub hSymm10)]
  abel

private lemma continuous_symmetricMatrixCoords : Continuous (symmetricMatrixCoords (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold symmetricMatrixCoords
  split_ifs <;> fun_prop

private theorem continuousOn_thetaSeries (M : ℕ) (c : ThetaCharacteristic g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaSeries M x.1 x.2 c)
      {x | sourceSiegel x.1} := by
  intro x₀ hx₀
  have hSourceAtPoint : sourceSiegel x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := thetaSeries_contDiff_joint g M x₀.1 hSourceAtPoint
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (SymmetricIndex g → ℂ) × (Fin g → ℂ) :=
    fun x => (symmetricMatrixCoords (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuous_symmetricMatrixCoords.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : symmetricMatrixCoords (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [symmetricMatrixCoords]
  have hmem : φ x₀ ∈ Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : sourceSiegel x.1 := hx
    simp only [Function.comp_apply, φ, perturbedPeriod_coords_sub hx'.1 hSourceAtPoint.1]
  · simp only [Function.comp_apply, φ, perturbedPeriod_coords_sub hSourceAtPoint.1 hSourceAtPoint.1]

private lemma continuousAt_symplecticDenominator_inv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hSymm10 : sourceSiegel τ₀) :
    ContinuousAt (fun τ => (symplecticDenominator γ τ)⁻¹) τ₀ := by
  have hu := (symplectic_action_well_defined g γ hγ τ₀ hSymm10).1
  have hd : Continuous (symplecticDenominator γ) := by
    unfold symplecticDenominator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuousAt_denominator_inv_transpose
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hSymm10 : sourceSiegel τ₀) :
    ContinuousAt (fun τ => (symplecticDenominator γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuousAt_symplecticDenominator_inv hγ hSymm10)

private lemma continuousAt_siegelAction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (hSymm10 : sourceSiegel τ₀) :
    ContinuousAt (siegelAction γ) τ₀ := by
  have hn : Continuous (symplecticNumerator γ) := by
    unfold symplecticNumerator
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuousAt_symplecticDenominator_inv hγ hSymm10))

private theorem continuousOn_theta_transform_scalar {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : ThetaCharacteristic g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, sourceSiegel τ → ∀ z c,
      thetaSeries M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaSeries M τ z c) :
    ContinuousOn S {τ | sourceSiegel τ} := by
  intro τ₀ hSymm10
  have hSourceAtTau : sourceSiegel τ₀ := hSymm10
  let c₀ : ThetaCharacteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := theta_not_identically_zero g M τ₀ hSourceAtTau c₀
  have hθ := continuousOn_thetaSeries M c₀
  have hP := continuousAt_denominator_inv_transpose hγ hSourceAtTau
  have hden : ContinuousWithinAt (fun τ => thetaSeries M τ z₀ c₀) {τ | sourceSiegel τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaSeries M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) hSourceAtTau)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have hContinuousMulVec : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have hContinuousAtPair : ContinuousAt (fun τ => (siegelAction γ τ, (symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuousAt_siegelAction hγ hSourceAtTau).prodMk (hContinuousMulVec.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => thetaSeries M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | sourceSiegel τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaSeries M x.1 x.2 c₀)
      (f := fun τ => (siegelAction γ τ, (symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (symplectic_action_well_defined g γ hγ τ₀ hSourceAtTau).2.1) hContinuousAtPair.continuousWithinAt
      (fun τ (hτ : sourceSiegel τ) => (symplectic_action_well_defined g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have hCompContinuousWithin := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | sourceSiegel τ})
  have hEventuallyNeZero : ∀ᶠ τ in nhdsWithin τ₀ {τ | sourceSiegel τ}, thetaSeries M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((hCompContinuousWithin.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hEventuallyNeZero, self_mem_nhdsWithin] with τ hτ hScaledLe2
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ hScaledLe2 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ hSourceAtTau z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring

theorem continuous_theta_congruence_transform : thetaTransformationFormula := by
  intro g N hN
  obtain ⟨K, hK, hT⟩ := exists_theta_congruence_phase_formula g N hN
  refine ⟨K, hK, fun M hM hKM hNM γ hγ hcong => ?_⟩
  obtain ⟨ε, hε0, hε, hτ⟩ := hT M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : sourceSiegel τ then (hτ τ h).choose else 0
  have hS : ∀ τ, sourceSiegel τ → S τ ≠ 0 ∧ ∀ z c,
      thetaSeries M (siegelAction γ τ) ((symplecticDenominator γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (symplecticDenominator γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * thetaSeries M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := continuousOn_theta_transform_scalar hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (symplecticDenominator γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (symplecticDenominator γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuousAt_denominator_inv_transpose hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuousAt_denominator_inv_transpose hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end ArithmeticCore.AbelianHeights2
