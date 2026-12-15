/- Reading edition
Characterizes compatible Galois lifts of Siegel theta values through the general transport
structure, shows integral symplectic actions preserve Siegel space and give trivial lifts
at level two, and proves composition, inverse and rational action transport.
-/

import P.Siegel.T.TransportOfEndomorphismsAndSimilitudes
import P.Siegel.R.RiemannThetaSeriesConvergence
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {g : ℕ}

theorem theta_rational_eq2 (τ : CoordinateFamily g) (m : SymplecticIndex g → ℤ) (N : ℕ) : (exceptionRateNNReal τ fun i => (m i : ℚ) / N) = complexEquality τ ((N : ℂ)⁻¹ • matrixCentralizer m) := by
  rw [epsilon_eq_first_offset_mul_ratio]; congr 1; ext i; simp [intVecToComplex_apply, div_eq_inv_mul]
theorem compatibleLift_iff_transport {σ : ℂ ≃+* ℂ} {τ τ' : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} :
    GaloisCompatibleData σ τ τ' u ↔ τ ∈ siegelProof g ∧ τ' ∈ siegelProof g ∧ GaloisThetaTransport (J (Fin g) ℤ) σ (complexEquality τ) (complexEquality τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.action_entry_compatible, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.action_entry_compatible, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, hWitness⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := hWitness N N' a b m
    rwa [theta_rational_eq2, theta_rational_eq2, ← intToComplex_mulVec_cast, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, hWitness⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [theta_rational_eq2, theta_rational_eq2, ← intToComplex_mulVec_cast, ← mulVec_smul]
    exact hWitness N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact cast_mem_lattice m)
theorem toR_intCast_eq_real (A : MatrixFamily g ℤ) : toR (intToRat A) = realSquareMatrix A := by ext i j; simp [toR, intToRat, intToReal_apply]
theorem toR_smul (c : ℚ) (A : MatrixFamily g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem rat_matrix_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := by ext i j; simp [intToRat, mul_apply]
theorem intToRat_smul (c : ℤ) (A : MatrixFamily g ℤ) : intToRat (c • A) = (c : ℚ) • intToRat A := by
  ext i j; rw [intToRat, intToRat, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem ratCast_transpose (A : MatrixFamily g ℤ) : intToRat Aᵀ = (intToRat A)ᵀ := rfl
theorem intToRat_J : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, intToRat, one_apply]
theorem intToRat_injective {A B : MatrixFamily g ℤ} (h : intToRat A = intToRat B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem exists_integral_matrix_multiple (α : MatrixFamily g ℚ) : ∃ (D : ℕ) (A : MatrixFamily g ℤ), 0 < D ∧ intToRat A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem isUnit_det_realCast_symplectic {α : MatrixFamily g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem periodComplexStructure_action (routing_lower_bound : GramDeterminantBounds) {α : MatrixFamily g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    rationalSymplecticAction α τ ∈ siegelProof g ∧ toR α * hcLe2 τ = hcLe2 (rationalSymplecticAction α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((routing_lower_bound g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (isUnit_det_realCast_symplectic h)]⟩
theorem integral_action_preserves_siegel (routing_lower_bound : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g ∧ realSquareMatrix γ.1 * hcLe2 τ = hcLe2 (act2 γ.1 τ) * realSquareMatrix γ.1 := by
  rw [(routing_lower_bound g).1, ← toR_intCast_eq_real]; exact periodComplexStructure_action routing_lower_bound ((routing_lower_bound g).2.1 γ).1 hτ
theorem theta_transform_exists_scalar (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (hχ : ∀ m, ratIndicator (γ.1 *ᵥ m) = ratIndicator m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, complexEquality τ y = κ * complexEquality (act2 γ.1 τ) (hMem8 γ.1 *ᵥ y) :=
  theta_eq_scaled_pullback (theta_datum l1 hτ) (theta_datum l1 (integral_action_preserves_siegel routing_lower_bound γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (integral_action_preserves_siegel routing_lower_bound γ hτ).2
theorem ratIndicator_invariant_of_level_two (l1 : coefficientNorm2) {γ : MatrixFamily g ℤ} {N : ℕ} (h : CongruentMod (2 * N) γ 1 ∨ CongruentMod (2 * N) γ (-1)) (m : SymplecticIndex g → ℤ) :
    ratIndicator (γ *ᵥ m) = ratIndicator m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : sameValueAt 2 γ 1 := by
    rcases h with h | h
    · exact sameValueAt.of_dvd3 h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (sameValueAt.of_dvd3 h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : MatrixFamily g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : MatrixFamily g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (theta_datum l1 hτ).char_add_double]
theorem compatibleLift_of_integral_action (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (hχ : ∀ m, ratIndicator (γ.1 *ᵥ m) = ratIndicator m) :
    GaloisCompatibleData (RingEquiv.refl ℂ) τ (act2 γ.1 τ) fun _ => γ.1 :=
  compatibleLift_iff_transport.2 ⟨hτ, (integral_action_preserves_siegel routing_lower_bound γ hτ).1, transport_refl_of_theta_eq (SymplecticGroup.mem_iff'.1 γ.2) (theta_transform_exists_scalar l1 routing_lower_bound γ hτ hχ)⟩

theorem galois_composition_and_level_four (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) : GaloisCompositionAndLevelFourAction := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => compatibleLift_iff_transport.2 ⟨h.src, h'.tgt, (compatibleLift_iff_transport.1 h).2.2.trans (compatibleLift_iff_transport.1 h').2.2⟩,
    fun γ _ hτ h => compatibleLift_of_integral_action l1 routing_lower_bound γ hτ (ratIndicator_invariant_of_level_two l1 (N := 2) h)⟩
theorem galois_symplectic_action_transport (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) : GaloisSymplecticActionTransport := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := exists_integral_matrix_multiple α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, hBProp, hBSpec, hBCond⟩ := change_support_weight_bound (theta_datum l1 h.src) (theta_datum l1 h'.src) (theta_datum l1 h.tgt) (theta_datum l1 h'.tgt)
    (compatibleLift_iff_transport.1 h).2.2 (compatibleLift_iff_transport.1 h').2.2 (A := A) hD (intToRat_injective (by
      rw [rat_matrix_mul, rat_matrix_mul, ratCast_transpose, intToRat_smul, intToRat_J, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← toR_intCast_eq_real, hA, toR_smul, smul_mul_assoc, mul_smul_comm, (periodComplexStructure_action routing_lower_bound hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • intToRat B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← intToRat_J, ← ratCast_transpose,
      ← rat_matrix_mul, ← rat_matrix_mul, hBProp, intToRat_smul, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := periodComplexStructure_action routing_lower_bound hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, hBSpec⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (isUnit_det_realCast_symplectic hβ)).mul_right_cancel ?_
  rw [← c2, toR_smul, toR_intCast_eq_real, smul_mul_assoc, mul_smul_comm, hBCond]
theorem galois_inverse_and_commutant (l1 : coefficientNorm2) : GaloisInverseAndCommutantTransport := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (compatibleLift_iff_transport.1 h).2.2.inv2 (theta_datum l1 h.tgt)
    exact ⟨w, compatibleLift_iff_transport.2 ⟨h.tgt, h.src, a⟩, fun N hN => congr_iff_limMatrix_eq.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := exists_integral_matrix_multiple φ
    obtain ⟨Δ, T, a, b, c⟩ := exists_transported_endomorphism (theta_datum l1 h.src) (theta_datum l1 h.tgt) (compatibleLift_iff_transport.1 h).2.2 (φ := A) (by
      rw [← toR_intCast_eq_real, hA, toR_smul, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • intToRat (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => congr_iff_limMatrix_eq.2 ?_⟩, ?_⟩
    · rw [intToRat_smul, intToRat_smul, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, reduceMod_smul, reduceMod_smul N Δ (T * _), congr_iff_limMatrix_eq.1 (b N hN)]
    · rw [toR_smul, toR_intCast_eq_real, realCast_smul]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end Siegel2.GaloisActionOnDomainPoints
