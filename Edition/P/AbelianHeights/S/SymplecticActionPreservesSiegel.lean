/- Reading edition
Shows integer symplectic matrices act on the Siegel upper half space with invertible
denominator, via complexified positive definiteness and a pairing identity relating τ − σ
to block products.
-/

module
public import P.AbelianHeights.T.ThetaLevelStructureHypotheses

public section

namespace ArithmeticCore.AbelianHeights2

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n]

private lemma pos_def_map_of_real {S : Matrix n n ℝ} (hS : S.PosDef) :
    (S.map ((↑) : ℝ → ℂ)).PosDef := by
  have hH : (S.map ((↑) : ℝ → ℂ)).IsHermitian := by
    ext i j
    have := hS.1.apply i j
    simp only [star_trivial] at this
    simp [conjTranspose_apply, this]
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  set a : n → ℝ := fun i => (x i).re
  set b : n → ℝ := fun i => (x i).im
  have hImZero : (star x ⬝ᵥ (S.map ((↑) : ℝ → ℂ) *ᵥ x)).im = 0 := by
    simpa using hH.im_star_dotProduct_mulVec_self x
  have hReEq : (star x ⬝ᵥ (S.map ((↑) : ℝ → ℂ) *ᵥ x)).re =
      a ⬝ᵥ (S *ᵥ a) + b ⬝ᵥ (S *ᵥ b) := by
    simp only [dotProduct, mulVec, Complex.re_sum, Pi.star_apply, Complex.star_def,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, map_apply, Complex.re_sum,
      Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, a, b, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zero_mul, sub_zero, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hpos : ∀ c : n → ℝ, 0 ≤ c ⬝ᵥ (S *ᵥ c) ∧ (c ≠ 0 → 0 < c ⬝ᵥ (S *ᵥ c)) := by
    intro c
    have h1 : c ≠ 0 → 0 < c ⬝ᵥ (S *ᵥ c) := fun hc => by
      simpa using hS.dotProduct_mulVec_pos hc
    refine ⟨?_, h1⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact (h1 hc).le
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hx
    ext i
    apply Complex.ext
    · simpa [a] using congrFun h.1 i
    · simpa [b] using congrFun h.2 i
  rw [Complex.lt_def]
  refine ⟨?_, by simpa using hImZero.symm⟩
  simp only [Complex.zero_re, hReEq]
  rcases hab with ha | hb
  · exact add_pos_of_pos_of_nonneg ((hpos a).2 ha) (hpos b).1
  · exact add_pos_of_nonneg_of_pos (hpos a).1 ((hpos b).2 hb)

private lemma pos_def_of_map_of_real {S : Matrix n n ℝ} (h : (S.map ((↑) : ℝ → ℂ)).PosDef) :
    S.PosDef := by
  have hH : S.IsHermitian := by
    ext i j
    have := congrFun (congrFun h.1 i) j
    simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal] at this
    simpa using this
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  have hx' : (fun i => (x i : ℂ)) ≠ 0 := by
    intro h0
    apply hx
    ext i
    simpa using congrFun h0 i
  have := h.dotProduct_mulVec_pos hx'
  have heq : star (fun i => (x i : ℂ)) ⬝ᵥ (S.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      ((star x ⬝ᵥ (S *ᵥ x) : ℝ) : ℂ) := by
    simp [dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
  rwa [heq, Complex.zero_lt_real] at this

variable {g : ℕ}

private lemma symplectic_matrix_complex_cast {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    let Γ := γ.map (Int.cast : ℤ → ℂ)
    Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₁ + -(Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₁) = 0 ∧
      Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₂ + -(Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₂) = -1 ∧
      Γ.toBlocks₂₂ᵀ * Γ.toBlocks₁₁ + -(Γ.toBlocks₁₂ᵀ * Γ.toBlocks₂₁) = 1 ∧
      Γ.toBlocks₂₂ᵀ * Γ.toBlocks₁₂ + -(Γ.toBlocks₁₂ᵀ * Γ.toBlocks₂₂) = 0 := by
  intro Γ
  have hS : Γ ∈ symplecticGroup (Fin g) ℂ := by
    rw [SymplecticGroup.mem_iff] at hγ ⊢
    have := congrArg (Int.castRingHom ℂ).mapMatrix hγ
    rw [map_mul, map_mul] at this
    simp only [RingHom.mapMatrix_apply, transpose_map, map_J] at this
    rw [Int.coe_castRingHom] at this
    exact this
  rw [SymplecticGroup.mem_iff'] at hS
  rw [← fromBlocks_toBlocks Γ, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at hS
  simpa using hS

private lemma symplectic_pairing_identity_complex {A B C D σ τ : Matrix (Fin g) (Fin g) ℂ}
    (h₁ : Cᵀ * A + -(Aᵀ * C) = 0) (h₂ : Cᵀ * B + -(Aᵀ * D) = -1)
    (h₃ : Dᵀ * A + -(Bᵀ * C) = 1) (h₄ : Dᵀ * B + -(Bᵀ * D) = 0) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) =
      σ * (Cᵀ * A + -(Aᵀ * C)) * τ + σ * (Cᵀ * B + -(Aᵀ * D)) +
        (Dᵀ * A + -(Bᵀ * C)) * τ + (Dᵀ * B + -(Bᵀ * D)) := by
    noncomm_ring
  rw [this, h₁, h₂, h₃, h₄]
  noncomm_ring

private lemma sub_conj_transpose_eq_smul_im_of_is_symm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * Complex.I) • (τ.map Complex.im).map ((↑) : ℝ → ℂ) := by
  ext i j
  have hij : τ j i = τ i j := by simpa using congrFun (congrFun hτ i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast
  ring

theorem symplectic_action_well_defined2 : symplecticActionWellDefined := by
  intro g γ τ hγ hτ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := symplectic_matrix_complex_cast hγ
  set Γ := γ.map (Int.cast : ℤ → ℂ)
  set A := Γ.toBlocks₁₁
  set B := Γ.toBlocks₁₂
  set C := Γ.toBlocks₂₁
  set D := Γ.toBlocks₂₂
  set X := A * τ + B with hX
  set Y := C * τ + D with hY
  have hYDef : siegelDenominator γ τ = Y := rfl
  have hXDef : siegelAction γ τ = X * Y⁻¹ := rfl
  have hBlockCases : ∀ M : Matrix (Fin g) (Fin g) ℂ, M = Γ.toBlocks₁₁ ∨ M = Γ.toBlocks₁₂ ∨
      M = Γ.toBlocks₂₁ ∨ M = Γ.toBlocks₂₂ → Mᴴ = Mᵀ := by
    rintro M (rfl | rfl | rfl | rfl) <;>
    · ext i j
      simp [conjTranspose_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Γ]
  have hTauSymm : τᵀ = τ := hτ.1
  have hT : Yᵀ * X - Xᵀ * Y = 0 := by
    have := symplectic_pairing_identity_complex (σ := τ) (τ := τ) h₁ h₂ h₃ h₄
    rw [sub_self] at this
    simpa [hX, hY, transpose_add, transpose_mul, hTauSymm] using this
  have hH : Yᴴ * X - Xᴴ * Y = (2 * Complex.I) • (τ.map Complex.im).map ((↑) : ℝ → ℂ) := by
    rw [← sub_conj_transpose_eq_smul_im_of_is_symm hτ.1]
    have := symplectic_pairing_identity_complex (σ := τᴴ) (τ := τ) h₁ h₂ h₃ h₄
    rw [hX, hY, conjTranspose_add, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      hBlockCases A (by simp [A]), hBlockCases B (by simp [B]), hBlockCases C (by simp [C]),
      hBlockCases D (by simp [D])]
    exact this
  have hQ := pos_def_map_of_real hτ.2
  have hYDetNe : Y.det ≠ 0 := by
    intro h0
    obtain ⟨v, hvNe, hMulVecZero⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have hQuadZero : star v ⬝ᵥ ((Yᴴ * X - Xᴴ * Y) *ᵥ v) = 0 := by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMulVecZero, mulVec_zero, sub_zero,
        dotProduct_mulVec, ← star_mulVec, hMulVecZero, star_zero, zero_dotProduct]
    rw [hH, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hQuadZero
    have hTwoINe : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (hQ.dotProduct_mulVec_pos hvNe).ne' ((mul_eq_zero.mp hQuadZero).resolve_left hTwoINe)
  have hU : IsUnit Y.det := isUnit_iff_ne_zero.mpr hYDetNe
  refine ⟨hYDef ▸ hYDetNe, ?_⟩
  rw [hXDef]
  have hXTrans : Xᵀ = Yᵀ * X * Y⁻¹ := by
    rw [sub_eq_zero.mp hT, mul_nonsing_inv_cancel_right Y Xᵀ hU]
  have hsymm : (X * Y⁻¹)ᵀ = X * Y⁻¹ := by
    rw [transpose_mul, hXTrans, transpose_nonsing_inv, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left Yᵀ (X * Y⁻¹) (by rwa [det_transpose])]
  refine ⟨hsymm, pos_def_of_map_of_real ?_⟩
  have hdiff : X * Y⁻¹ - (X * Y⁻¹)ᴴ = Y⁻¹ᴴ * (Yᴴ * X - Xᴴ * Y) * Y⁻¹ := by
    have hU' : IsUnit Yᴴ.det := by rw [det_conjTranspose]; exact hU.star
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_sub, Matrix.sub_mul,
      nonsing_inv_mul_cancel_left Yᴴ X hU', ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right Y (Yᴴ⁻¹ * Xᴴ) hU]
  rw [sub_conj_transpose_eq_smul_im_of_is_symm hsymm, hH, Matrix.mul_smul, Matrix.smul_mul] at hdiff
  have hTwoINe : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [smul_right_injective (Matrix (Fin g) (Fin g) ℂ) hTwoINe hdiff]
  refine hQ.conjTranspose_mul_mul_same ?_
  rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
  exact isUnit_nonsing_inv_det Y hU

end ArithmeticCore.AbelianHeights2
