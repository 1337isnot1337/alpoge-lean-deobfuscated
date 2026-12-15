/- Reading edition
Proves the toolkit facts about abelian coordinates z = a − τb, including surjectivity,
symplectic block relations, automorphy of coordinates and quadratic terms, and exponential
identities characterizing Jacobi forms.
-/

import P.MixedShimura.J.JacobiPointsAndSpecialSetModel

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2

namespace SymplecticCoordProofs
variable {g : ℕ}

def leftComplexCoords (v : SymplecticIndex g → ℝ) : Fin g → ℂ := fun i => (v (.inl i) : ℂ)
def rightComplexCoords (v : SymplecticIndex g → ℝ) : Fin g → ℂ := fun i => (v (.inr i) : ℂ)

theorem jacobi_point_eq_sub_mul_vec (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) : remaining_condition τ v = leftComplexCoords v - τ *ᵥ rightComplexCoords v := by
  funext i
  simp [remaining_condition, leftComplexCoords, rightComplexCoords, mulVec, dotProduct, fromCols, Fintype.sum_sum_type, one_apply, sub_eq_add_neg]

theorem quadPart_eq_dot (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) : jacobiPhase τ v = rightComplexCoords v ⬝ᵥ remaining_condition τ v := rfl

theorem re_mulVec_ofReal (τ : CoordinateFamily g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).re = (τ.map re *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

theorem im_mulVec_ofReal2 (τ : CoordinateFamily g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).im = (τ.map im *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

theorem isUnit_det_imPart2 {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 h.2.det_pos.ne'

theorem abelCoord_surjective {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : Function.Surjective (remaining_condition τ) := by
  intro z
  let a : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun i => (z i).im)
  let b : Fin g → ℝ := fun i => (z i).re + (τ.map re *ᵥ a) i
  have ha : τ.map im *ᵥ a = -fun i => (z i).im := by
    simp only [a, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_imPart2 h), one_mulVec]
  refine ⟨Sum.elim b a, ?_⟩
  funext i
  rw [jacobi_point_eq_sub_mul_vec]
  have e : rightComplexCoords (Sum.elim b a) = fun j => (a j : ℂ) := rfl
  apply Complex.ext
  · rw [Pi.sub_apply, sub_re, e, re_mulVec_ofReal]
    simp [leftComplexCoords, b]
  · rw [Pi.sub_apply, sub_im, e, im_mulVec_ofReal2, ha]
    simp [leftComplexCoords]

theorem of_real_mul_vec_eq_int_cast_mul_vec (γ : MatrixFamily g ℤ) (v : SymplecticIndex g → ℝ) :
    (fun i => ((toR (intToRat γ) *ᵥ v) i : ℂ)) = γ.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (v i : ℂ) := by
  funext i
  simp [toR, intToRat, mulVec, dotProduct]

theorem symplecticJ_intCast : (J (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  simp [J, fromBlocks_map]
  ext i j
  by_cases h : i = j <;> simp [h, one_apply]

theorem symplectic_block_relations6 (γ : SubFamily g) {A B C D : CoordinateFamily g} (e : γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧ Dᵀ * B - Bᵀ * D = 0 := by
  have hSymp : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := SymplecticGroup.mem_iff'.1 γ.2
  have h := congrArg (Int.castRingHom ℂ).mapMatrix hSymp
  simp only [map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [transpose_map, e, symplecticJ_intCast, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; noncomm_ring
  · rw [← h2]; noncomm_ring
  · rw [← h3]; noncomm_ring
  · rw [← h4]; noncomm_ring

theorem action_mem_upperHalf (h2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 γ.1 τ ∈ siegelProof g := by
  rw [(h2 g).1]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1

theorem isUnit_det_denominator (h2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : IsUnit (den γ.1 τ).det :=
  isUnit_iff_ne_zero.2 (((h2 g).2.1 γ).2 τ h).1

theorem change_support_weight_bound (h2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    ((den γ.1 τ)⁻¹)ᵀ * fromCols (1 : CoordinateFamily g) (-τ) =
      fromCols (1 : CoordinateFamily g) (-act2 γ.1 τ) * γ.1.map (Int.cast : ℤ → ℂ) := by
  have hd := isUnit_det_denominator h2 γ h
  have hs : (act2 γ.1 τ)ᵀ = act2 γ.1 τ := (action_mem_upperHalf h2 γ h).1
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : CoordinateFamily g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨e1, e2, hBlock, hBlockAux⟩ := symplectic_block_relations6 γ e
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hact : act2 γ.1 τ * den γ.1 τ = A * τ + B := by
    rw [act2, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, nonsing_inv_mul_cancel_right _ _ hd]
  rw [e]
  generalize act2 γ.1 τ = t at hs hact ⊢
  generalize den γ.1 τ = d at hd hden hact ⊢
  subst hden
  have hτ : τᵀ = τ := h.1
  have hdt : IsUnit (C * τ + D)ᵀ.det := by rwa [det_transpose]
  have hTransEq : (C * τ + D)ᵀ * t = (A * τ + B)ᵀ := by rw [← hact, transpose_mul, hs]
  have hInvA : (C * τ + D)ᵀ * (A - t * C) = 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hTransEq, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by noncomm_ring
      _ = 1 := by rw [e1, hBlock]; simp
  have hNegTau : (C * τ + D)ᵀ * (B - t * D) = -τ := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hTransEq, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = -τ := by rw [e2, hBlockAux, hτ]; simp
  rw [fromCols_mul_fromBlocks, mul_fromCols, transpose_nonsing_inv]
  congr 1
  · rw [Matrix.mul_one, inv_eq_right_inv hInvA]; noncomm_ring
  · rw [← hNegTau, ← Matrix.mul_assoc, nonsing_inv_mul _ hdt, Matrix.one_mul]; noncomm_ring

theorem automorphy_abelCoord (h2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) :
    fiberAction γ.1 τ (remaining_condition τ v) = remaining_condition (act2 γ.1 τ) (toR (intToRat γ.1) *ᵥ v) := by
  rw [fiberAction, remaining_condition, remaining_condition, mulVec_mulVec, change_support_weight_bound h2 γ h, ← mulVec_mulVec, ← of_real_mul_vec_eq_int_cast_mul_vec]


theorem exp_two_pi_i_add3 (x y : ℂ) : hIdem4 (x + y) = hIdem4 x * hIdem4 y := by
  rw [hIdem4, hIdem4, hIdem4, ← Complex.exp_add]; ring_nf

theorem exp_two_pi_i_zero : hIdem4 0 = 1 := by simp [hIdem4]

theorem exp_two_pi_i_int_cast (n : ℤ) : hIdem4 n = 1 := by
  rw [hIdem4]; convert Complex.exp_int_mul_two_pi_mul_I n using 2; ring

theorem norm_exp_two_pi_i2 (w : ℂ) : ‖hIdem4 w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [hIdem4, Complex.norm_exp]; congr 1; simp [mul_re]

theorem eq_twisted_mul_exp_two_pi_i (m : ℕ) (f : CoordinateFamily g → (Fin g → ℂ) → ℂ) (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) :
    f τ (remaining_condition τ v) = twistedJacobiFunction m f τ v * hIdem4 (m * jacobiPhase τ v) := by
  rw [twistedJacobiFunction, mul_assoc, ← exp_two_pi_i_add3, neg_add_cancel, exp_two_pi_i_zero, mul_one]

theorem quadPart_action (h2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) :
    jacobiPhase (act2 γ.1 τ) (toR (intToRat γ.1) *ᵥ v) =
      remaining_condition τ v ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ remaining_condition τ v + jacobiPhase τ v := by
  have hd := isUnit_det_denominator h2 γ h
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : CoordinateFamily g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hA : rightComplexCoords (toR (intToRat γ.1) *ᵥ v) = C *ᵥ leftComplexCoords v + D *ᵥ rightComplexCoords v := by
    funext j
    have := congrFun (of_real_mul_vec_eq_int_cast_mul_vec γ.1 v) (.inr j)
    rw [rightComplexCoords, this, e, fromBlocks_mulVec]
    rfl
  have hz : C *ᵥ leftComplexCoords v + D *ᵥ rightComplexCoords v = C *ᵥ remaining_condition τ v + den γ.1 τ *ᵥ rightComplexCoords v := by
    rw [jacobi_point_eq_sub_mul_vec, hden, mulVec_sub, add_mulVec, ← mulVec_mulVec]; abel
  rw [quadPart_eq_dot, quadPart_eq_dot, ← automorphy_abelCoord h2 γ h, fiberAction, hA, dotProduct_mulVec, vecMul_transpose, hz, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, add_dotProduct, e, toBlocks_fromBlocks₂₁,
    dotProduct_comm (((den γ.1 τ)⁻¹ * C) *ᵥ remaining_condition τ v)]

theorem lowerHalf_add_intShift (v : SymplecticIndex g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    rightComplexCoords (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = rightComplexCoords v - fun i => (a₀ i : ℂ) := by
  funext i; simp [rightComplexCoords, sub_eq_add_neg]

theorem upperHalf_add_intShift (v : SymplecticIndex g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    leftComplexCoords (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = leftComplexCoords v + fun i => (b₀ i : ℂ) := by
  funext i; simp [leftComplexCoords]

theorem jacobi_point_add_lattice (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    remaining_condition τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) =
      remaining_condition τ v + τ *ᵥ (fun i => (a₀ i : ℂ)) + fun i => (b₀ i : ℂ) := by
  rw [jacobi_point_eq_sub_mul_vec, jacobi_point_eq_sub_mul_vec, lowerHalf_add_intShift, upperHalf_add_intShift, mulVec_sub]; abel

theorem symplecticPairing_split (l v : SymplecticIndex g → ℝ) : l ⬝ᵥ J (Fin g) ℝ *ᵥ v =
    -((fun i => l (.inl i)) ⬝ᵥ fun i => v (.inr i)) + (fun i => l (.inr i)) ⬝ᵥ fun i => v (.inl i) := by
  rw [J, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Function.comp_def, Finset.sum_neg_distrib, neg_mulVec, one_mulVec]

theorem exponent_identity_intShift {τ : CoordinateFamily g} (hτ : τᵀ = τ) (m : ℕ) (v : SymplecticIndex g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    -((m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a₀ i : ℂ)) + (2 : ℂ) • remaining_condition τ v))) +
      -((m : ℂ) * jacobiPhase τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ))) =
    (m : ℂ) * (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) + -((m : ℂ) * jacobiPhase τ v) +
      ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) := by
  have hs : (fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ rightComplexCoords v) = rightComplexCoords v ⬝ᵥ (τ *ᵥ fun i => (a₀ i : ℂ)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ, dotProduct_comm]
  have hj : (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) =
      -((fun i => (b₀ i : ℂ)) ⬝ᵥ rightComplexCoords v) - (fun i => (a₀ i : ℂ)) ⬝ᵥ leftComplexCoords v := by
    rw [symplecticPairing_split]; simp [dotProduct, rightComplexCoords, leftComplexCoords, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hn : ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) = (m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ fun i => (b₀ i : ℂ)) := by
    simp [dotProduct]
  rw [quadPart_eq_dot, quadPart_eq_dot, jacobi_point_eq_sub_mul_vec, jacobi_point_eq_sub_mul_vec, lowerHalf_add_intShift, upperHalf_add_intShift, hj, hn]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination (m : ℂ) * hs - (m : ℂ) * dotProduct_comm (rightComplexCoords v) (fun i => (b₀ i : ℂ))

theorem exp_cancel_rearrange (m X Y F d : ℂ) : d * hIdem4 (m * X) * F * hIdem4 (-(m * (X + Y))) = d * (F * hIdem4 (-(m * Y))) := by
  rw [show -(m * (X + Y)) = -(m * X) + -(m * Y) by ring, exp_two_pi_i_add3]
  have := exp_two_pi_i_add3 (m * X) (-(m * X))
  rw [add_neg_cancel, exp_two_pi_i_zero] at this
  linear_combination (-(d * F * hIdem4 (-(m * Y)))) * this

theorem exp_product_of_int_diff {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + Q = R + S + n) : hIdem4 P * F * hIdem4 Q = hIdem4 R * (F * hIdem4 S) := by
  have : hIdem4 P * hIdem4 Q = hIdem4 R * hIdem4 S := by rw [← exp_two_pi_i_add3, ← exp_two_pi_i_add3, h, exp_two_pi_i_add3 (R + S), exp_two_pi_i_int_cast, mul_one]
  linear_combination F * this

theorem exp_product_of_int_diff_neg {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + -Q = R + -S + n) : hIdem4 R * F * hIdem4 Q = hIdem4 P * (F * hIdem4 S) := by
  have : hIdem4 R * hIdem4 Q = hIdem4 P * hIdem4 S := by
    rw [← exp_two_pi_i_add3, ← exp_two_pi_i_add3, show P + S = R + Q + n by linear_combination h, exp_two_pi_i_add3 (R + Q), exp_two_pi_i_int_cast, mul_one]
  linear_combination F * this

theorem im_abelCoord (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) :
    (fun i => (remaining_condition τ v i).im) = -(τ.map im *ᵥ fun j => v (.inr j)) := by
  funext i
  rw [jacobi_point_eq_sub_mul_vec, Pi.sub_apply, sub_im, show rightComplexCoords v = fun j => ((v (.inr j) : ℝ) : ℂ) from rfl, im_mulVec_ofReal2]
  simp [leftComplexCoords]

theorem im_quadPart (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) : (jacobiPhase τ v).im = (fun j => v (.inr j)) ⬝ᵥ fun i => (remaining_condition τ v i).im := by
  simp [quadPart_eq_dot, rightComplexCoords, dotProduct, Complex.im_sum]

theorem imPart_quadratic_form {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) :
    (fun i => (remaining_condition τ v i).im) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (fun i => (remaining_condition τ v i).im) = -(jacobiPhase τ v).im := by
  rw [im_quadPart, im_abelCoord, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_imPart2 h), one_mulVec, neg_dotProduct,
    dotProduct_neg, neg_neg, dotProduct_neg, dotProduct_comm, neg_neg]

theorem is_jacobi_form_iff (h2 : GramDeterminantBounds) (Γ : Subgroup (SubFamily g)) (k m : ℕ) (f : CoordinateFamily g → (Fin g → ℂ) → ℂ) :
    IsJacobiForm Γ k m f ↔ DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ siegelProof g} ∧ IsRealJacobiLaw Γ k m (twistedJacobiFunction m f) := by
  constructor
  · intro hf
    refine ⟨hf.holo, fun γ hγ τ h v => ?_, fun τ h v l => ?_, fun γ c hc => ?_⟩
    · rw [twistedJacobiFunction, twistedJacobiFunction, ← automorphy_abelCoord h2 γ h, hf.inv γ hγ τ h, quadPart_action h2 γ h v, exp_cancel_rearrange]
    · obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀ : Fin g → ℤ, l = Sum.elim b₀ (-a₀) :=
        ⟨fun i => -l (.inr i), fun i => l (.inl i), by funext i; cases i <;> simp⟩
      rw [twistedJacobiFunction, twistedJacobiFunction, jacobi_point_add_lattice, hf.shiftOverlap τ h (remaining_condition τ v) a₀ b₀]
      exact exp_product_of_int_diff _ _ (exponent_identity_intShift h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hf.bdd γ c hc
      refine ⟨C, fun τ h hp v => ?_⟩
      have hb := hC τ h hp (remaining_condition (act2 γ.1 τ) v)
      rw [imPart_quadratic_form (action_mem_upperHalf h2 γ h)] at hb
      rw [twistedJacobiFunction, norm_mul, norm_exp_two_pi_i2]
      have e1 : (-((m : ℂ) * jacobiPhase (act2 γ.1 τ) v)).im = -(m * (jacobiPhase (act2 γ.1 τ) v).im) := by simp
      rw [e1]
      generalize (jacobiPhase (act2 γ.1 τ) v).im = R at hb ⊢
      calc _ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m * -R) *
            Real.exp (-2 * Real.pi * -(m * R)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = C * ‖(den γ.1 τ).det‖ ^ k := by
          rw [mul_assoc, ← Real.exp_add, show 2 * Real.pi * m * -R + -2 * Real.pi * -(m * R) = 0 by ring,
            Real.exp_zero, mul_one]
  · rintro ⟨hh, hi, he, hb⟩
    refine ⟨hh, fun γ hγ τ h z => ?_, fun τ h z a₀ b₀ => ?_, fun γ c hc => ?_⟩
    · obtain ⟨v, rfl⟩ := abelCoord_surjective h z
      rw [automorphy_abelCoord h2 γ h v, eq_twisted_mul_exp_two_pi_i m f (act2 γ.1 τ) (toR (intToRat γ.1) *ᵥ v), hi γ hγ τ h v, eq_twisted_mul_exp_two_pi_i m f τ v, quadPart_action h2 γ h v,
        mul_add, exp_two_pi_i_add3]
      ring
    · obtain ⟨v, rfl⟩ := abelCoord_surjective h z
      rw [← jacobi_point_add_lattice τ v a₀ b₀, eq_twisted_mul_exp_two_pi_i m f τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)), he τ h v (Sum.elim b₀ (-a₀)),
        eq_twisted_mul_exp_two_pi_i m f τ v]
      exact exp_product_of_int_diff_neg _ _ (exponent_identity_intShift h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hb γ c hc
      refine ⟨C, fun τ h hp z => ?_⟩
      obtain ⟨v, rfl⟩ := abelCoord_surjective (action_mem_upperHalf h2 γ h) z
      have hCBound := hC τ h hp v
      rw [imPart_quadratic_form (action_mem_upperHalf h2 γ h), eq_twisted_mul_exp_two_pi_i m f (act2 γ.1 τ) v, norm_mul, norm_exp_two_pi_i2]
      have e1 : ((m : ℂ) * jacobiPhase (act2 γ.1 τ) v).im = m * (jacobiPhase (act2 γ.1 τ) v).im := by simp
      rw [e1]
      generalize (jacobiPhase (act2 γ.1 τ) v).im = R
      refine (mul_le_mul_of_nonneg_right hCBound (Real.exp_pos _).le).trans_eq ?_
      congr 2; ring

end SymplecticCoordProofs

theorem abelianToolkit_holds (h2 : GramDeterminantBounds) : JacobiRealModelStatement := fun _ =>
  ⟨fun _ h => ⟨SymplecticCoordProofs.abelCoord_surjective h, fun γ v => SymplecticCoordProofs.automorphy_abelCoord h2 γ h v⟩, fun Γ k m f => SymplecticCoordProofs.is_jacobi_form_iff h2 Γ k m f⟩

end MixedShimura2.ProjectiveTransfer
