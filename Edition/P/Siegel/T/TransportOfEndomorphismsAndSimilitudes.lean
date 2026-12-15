/- Reading edition
Shows Galois transports of theta data carry similitudes and commuting integral
endomorphisms to compatible integral matrices, and that form-preserving matrices relating
complex structures identify theta functions up to a nonzero scalar.
-/

import P.Siegel.G.GaloisTransportOfThetaFunctions
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem scaled_similitude_preserves_form {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • hMem8 A)ᵀ * hMem8 Ω * ((D : ℂ)⁻¹ • hMem8 A) = hMem8 Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← intToComplex_transpose, ← map_mul, ← map_mul, hA, complexMatrix_smul,
    smul_smul, smul_smul]
  convert one_smul ℂ (hMem8 Ω); push_cast; field_simp
theorem inverse_of_form_preserving (h : CoordDual Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * hMem8 Ω * a = hMem8 Ω) :
    (-(hMem8 Ω * aᵀ * hMem8 Ω)) * a = 1 ∧ a * (-(hMem8 Ω * aᵀ * hMem8 Ω)) = 1 := by
  have : (-(hMem8 Ω * aᵀ * hMem8 Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (hMem8 Ω), mul_assoc (hMem8 Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem complexCast_injective {A B : Matrix ι ι ℤ} (h : hMem8 A = hMem8 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem change_support_weight_bound {χ₁ χ₂ chiThird chiFourth : (ι → ℤ) → ℂ} {J₁ J₂ J₁' jSecondPrime : Matrix ι ι ℝ} {xFirst thetaAlt phiThird profile : (ι → ℂ) → ℂ}
    {u₁ secondSeq : ℕ → Matrix ι ι ℤ} (D₁ : ActionCompatibilityData Ω χ₁ J₁ xFirst) (D₂ : ActionCompatibilityData Ω χ₂ J₂ thetaAlt) (D₁' : ActionCompatibilityData Ω chiThird J₁' phiThird)
    (D₂' : ActionCompatibilityData Ω chiFourth jSecondPrime profile) (h₁ : GaloisThetaTransport Ω σ xFirst phiThird u₁) (h₂ : GaloisThetaTransport Ω σ thetaAlt profile secondSeq)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hIndexJ : realSquareMatrix A * J₁ = J₂ * realSquareMatrix A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → sameValueAt N (secondSeq N * A) (B * u₁ N)) ∧
      realSquareMatrix B * J₁' = jSecondPrime * realSquareMatrix B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := scaled_similitude_preserves_form hD hA
  set a := (D : ℂ)⁻¹ • hMem8 A with hadamardBlockMatrix
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨hAPrimeMulA, hAMulAPrime⟩ := inverse_of_form_preserving hF ha
  have hOmegaATranspose : -(hMem8 Ω * aᵀ * hMem8 Ω) = (D : ℂ)⁻¹ • hMem8 A' := by
    simp [hadamardBlockMatrix, hA', intToComplex_transpose]
  rw [hOmegaATranspose] at hAPrimeMulA hAMulAPrime
  have hAMulAPrimeEq : A * A' = ((D : ℤ) ^ 2) • 1 := complexCast_injective (by
    rw [map_mul, complexMatrix_smul, map_one, ← hAMulAPrime, hadamardBlockMatrix, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • hMem8 A' with hAScale
  have ha' : a'ᵀ * hMem8 Ω * a' = hMem8 Ω := by
    calc a'ᵀ * hMem8 Ω * a' = (a * a')ᵀ * hMem8 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hAMulAPrime]; simp
  have hIntertwineA : a * local_rules J₁ = local_rules J₂ * a := by
    rw [hadamardBlockMatrix, smul_mul_assoc, mul_smul_comm, ← ofReal_realMatrix, ← map_mul, ← map_mul, hIndexJ]
  have hIntertwineAPrime : a' * local_rules J₂ = local_rules J₁ * a' := by
    rw [← mul_one (a' * _), ← hAMulAPrime, ← mul_assoc, mul_assoc a', ← hIntertwineA, ← mul_assoc, hAPrimeMulA, one_mul]
  have hp := D₂.proj (comp_mem_thetaSpace ha' hIntertwineAPrime D₁.holomorphic) (fun h => D₁.ne (funext fun y => by
      simpa [hAPrimeMulA] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ matrixCentralizer (((2 * D : ℕ) : ℤ) • m) = matrixCentralizer (A' *ᵥ m + A' *ᵥ m) := by
      rw [intVecToComplex_zsmul, hAScale, mulVec_smul, smul_mulVec, smul_smul, intToComplex_mulVec_cast, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [translate_comp_linear ha', this, D₁.law, D₁.char_double_eq_one, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := span_preserves_translation_bound (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : IsTorsionPoint (a' *ᵥ x) := by rw [hAScale, smul_mulVec]; exact (hx.mul _).isBetweenAt_of_affine hD
    convert h₁.isTranslationBound_translate D₁' hq using 2
    rw [translate_comp_linear ha', mulVec_mulVec, hAPrimeMulA, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.inv2 D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.inv2 D₂'
  obtain ⟨κ, hκ, hWitness⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => secondSeq N * A * w₁ N
  have action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (b N) (b N') := fun N N' h h' => congr_iff_limMatrix_eq.2 (by
    simp only [b, map_mul, congr_iff_limMatrix_eq.1 (h₂.action_entry_compatible N N' h h'), congr_iff_limMatrix_eq.1 (m₁.action_entry_compatible N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ integerLattice4 ι →
      κ * profile (hMem8 (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 hCond t ht => by
    have hSmulMem : (N : ℂ) • (D : ℂ) • t ∈ integerLattice4 ι := by rw [smul_comm]; exact nsmul_mem_lattice D ht
    have e1 := (hrel N N' c1 c2 hCond _ (smul_mulVec_mem_lattice (w₁ N') hSmulMem)).1
    obtain ⟨v, hv', e⟩ := (congr_iff_limMatrix_eq.2 (by simpa using (hw₁ N' c2).2) : sameValueAt N' (u₁ N' * w₁ N') 1).mulVec_shift_two_mul_level hCond hSmulMem
    rw [mulVec_mulVec _ (hMem8 (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 hCond _ hSmulMem).2 v hv'] at e1
    have e2 := hWitness N N' c2 hCond _ (smul_mulVec_mem_lattice A (smul_mulVec_mem_lattice (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, hadamardBlockMatrix, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have hGProp := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.continuous_level_four_map action_entry_compatible (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (smul_mem_lattice_of_dvd2 (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.norm_theta_add_lattice_real (IsTorsionPoint.mul ⟨N, hN, ht⟩ _).taggedConsistencyRows (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.isBetweenAt_of_affine hD).isBetweenAt_of_affine hD
      refine ⟨_, IsTorsionPoint.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : sameValueAt n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := congr_iff_limMatrix_eq.2 (by
        rw [map_mul, ← congr_iff_limMatrix_eq.1 (action_entry_compatible n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (rho2 n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (rho2 n A), ← map_mul _ A, hAMulAPrimeEq, reduceMod_smul,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, hWitness, e⟩ := this.mul_vec_eq_of_cm_fixed_torsion (e := 1) (N := n) (by simp) hz
      rw [complexMatrix_smul, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert hWitness using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → sameValueAt N (secondSeq N * A) (B * u₁ N) := fun N hN => congr_iff_limMatrix_eq.2 (by
    rw [map_mul _ B, congr_iff_limMatrix_eq.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := eq_of_forall_congruent fun N hN => congr_iff_limMatrix_eq.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := intCast_eq_of_exp_div_eq hN (e₁.symm.trans e₂)
    rw [congr_iff_limMatrix_eq, map_mul, map_mul, reduceMod_transpose, reduceMod_smul] at c₁ c₂
    have c₃ := congrArg (rho2 N) hA
    rw [map_mul, map_mul, reduceMod_transpose, reduceMod_smul] at c₃ ⊢
    rw [congr_iff_limMatrix_eq.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize rho2 N (u₁ N) = U at *
    generalize rho2 N (secondSeq N) = V at *
    generalize rho2 N (w₁ N) = W at *
    generalize rho2 N A = X at *
    generalize rho2 N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := scaled_similitude_preserves_form hD hBs
  set β := (D : ℂ)⁻¹ • hMem8 B with hBeta2
  have hKappaMulEqG : ∀ y, κ * profile (β *ᵥ y) = G y := by
    refine IsSeparatelyHolomorphic.eq_of_eq_on_torsion ((isEntire_const κ).mul (by simpa using D₂'.holomorphic.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.isBetweenAt_of_affine hD
    have ht' := smul_mem_lattice_of_dvd2 (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, hWitness, e⟩ := (hB _ c).mulVec_shift_two_mul_level dvd_rfl ht'
    rw [hBeta2, smul_mulVec, ← mulVec_smul, e, D₂'.remaining_condition (smul_mulVec_mem_lattice _ ht') hWitness,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have hPairEqZero : ∀ p q, logDeriv2 Ω (hMem8 B *ᵥ (local_rules J₁' *ᵥ p + I • p)) (local_rules jSecondPrime *ᵥ q + I • q) = 0 := fun p q => by
    refine eq_zero_of_zsmul_eq_zero hF D₂'.ne (fun c y => ?_) (D₂'.holomorphic.2 _ (mulVec_add_I_eigen D₂'.sq q))
    set v := (c * D) • (local_rules J₁' *ᵥ p + I • p) with hScaleDef8
    have e1 : c • hMem8 B *ᵥ (local_rules J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [hBeta2, hScaleDef8, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(hMem8 Ω * βᵀ * hMem8 Ω) *ᵥ y, by rw [mulVec_mulVec, (inverse_of_form_preserving hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [hScaleDef8, mulVec_smul, mulVec_add_I_eigen D₁'.sq, smul_comm]) z
    rw [← hKappaMulEqG, ← hKappaMulEqG, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, form_mulVec_mulVec, hβ]; rfl
  have hPos22 : realSquareMatrix Ω * realSquareMatrix Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (realSquareMatrix B * J₁')ᵀ * realSquareMatrix Ω + (realSquareMatrix B)ᵀ * (realSquareMatrix Ω * jSecondPrime) = 0 := by
    ext i j
    have := congrArg im (hPairEqZero (realPeriodCoords (Pi.single i 1)) (realPeriodCoords (Pi.single j 1)))
    rw [← ofReal_realMatrix B, mulVec_add, mulVec_smul] at this
    simp only [realToComplex_mulVec_cast, form_add_left, form_add_right, form_smul_left, form_smul_right, logDeriv2, ← ofReal_realMatrix Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, realPeriodCoords, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * realSquareMatrix Ω) h3
  simp only [mul_assoc, hPos22, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ thetaTwo2 thetaTwist : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem realCast_smul (n : ℤ) (X : Matrix ι ι ℤ) : realSquareMatrix (n • X) = (n : ℝ) • realSquareMatrix X := by
  ext i j; rw [intToReal_apply, Matrix.smul_apply, Matrix.smul_apply, intToReal_apply]; simp
theorem isUnit_realCast_of_det_ne_zero {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (realSquareMatrix S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, realSquareMatrix, ← RingHom.map_det]; simpa using h
theorem exists_transported_infinitesimal (D₁ : ActionCompatibilityData Ω χ J Θ) (D₁' : ActionCompatibilityData Ω χ' J' thetaTwo2) (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (hIndexJ : realSquareMatrix t * J = J * realSquareMatrix t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → sameValueAt N (u N * (Δ • t)) (T * u N)) ∧ realSquareMatrix T * J' = J' * realSquareMatrix T := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 t.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots t.charpoly_monic.ne_zero, not_or,
    Polynomial.IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hc
  obtain ⟨hc, hδ⟩ := hc
  set P := c • (1 : Matrix ι ι ℤ) + t with hP
  set Q := c • (1 : Matrix ι ι ℤ) - t with hQ
  have hD : 0 < Q.det.natAbs ^ 2 := by positivity
  have hD' : ((Q.det.natAbs ^ 2 : ℕ) : ℤ) = Q.det * Q.det := by push_cast; rw [sq_abs, sq]
  set D := Q.det.natAbs ^ 2
  set A := Q.det • (P * Q.adjugate) with hA
  have hAMulQEq : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have hPCommJ : realSquareMatrix P * J = J * realSquareMatrix P := by simp only [hP, map_add, realCast_smul, map_one, add_mul, mul_add, hIndexJ]; simp
  have hQCommJ : realSquareMatrix Q * J = J * realSquareMatrix Q := by simp only [hQ, map_sub, realCast_smul, map_one, sub_mul, mul_sub, hIndexJ]; simp
  obtain ⟨B, -, hB, hBSpec⟩ := change_support_weight_bound D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((isUnit_realCast_of_det_ne_zero hδ).mul_right_cancel (by
      rw [mul_assoc, ← hQCommJ, ← mul_assoc, mul_assoc J, ← map_mul, hAMulQEq, realCast_smul, smul_mul_assoc, mul_smul_comm, hPCommJ]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (rho2 N (u N) * ((c : ZMod N) • 1 + rho2 N t)) =
      rho2 N B * rho2 N (u N) * ((c : ZMod N) • 1 - rho2 N t) := fun N hN => by
    have e1 := congrArg (rho2 N) hAMulQEq
    have e2 := congr_iff_limMatrix_eq.1 (hB N hN)
    simp only [map_mul, reduceMod_smul, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have hModSEq : ∀ N, rho2 N S = ((D : ℤ) : ZMod N) • 1 + rho2 N B := fun N => by rw [hS, map_add, reduceMod_smul, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.inv2 D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := eq_zero_of_forall_dvd fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : rho2 N S * (rho2 N (u N) * ((c : ZMod N) • 1 - rho2 N t)) = ((2 * c * D : ℤ) : ZMod N) • rho2 N (u N) := by
        rw [hModSEq, add_mul, ← mul_assoc (rho2 N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * rho2 N (w N)).det) e1
      have hModSDetZero : (rho2 N S).det = 0 := by rw [rho2, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, hModSDetZero, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => congr_iff_limMatrix_eq.2 ?_, (isUnit_realCast_of_det_ne_zero hΔ).mul_left_cancel ?_⟩
  · have e1 : rho2 N S * (rho2 N (u N) * rho2 N t) = rho2 N (c • (B - (D : ℤ) • 1)) * rho2 N (u N) := by
      have := hE N hN
      simp only [hModSEq, reduceMod_smul, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, reduceMod_smul,
      reduceMod_smul, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : realSquareMatrix S * J' = J' * realSquareMatrix S := by simp only [hS, map_add, realCast_smul, map_one, add_mul, mul_add, hBSpec]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS,           mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, realCast_smul, map_sub, map_one,   smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      hBSpec]
theorem GaloisThetaTransport.abelianProd (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) : GaloisThetaTransport (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => thetaTwo2 (y ∘ .inl) * thetaTwo2 (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, hWitness⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.action_entry_compatible N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (hMem8 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = hMem8 (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, intToComplex_apply]
    have e2 : (hMem8 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = hMem8 (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, intToComplex_apply]
    rw [map_mul, e1, e2, hWitness N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      hWitness N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem exists_transported_endomorphism (D₁ : ActionCompatibilityData Ω χ J Θ) (D₁' : ActionCompatibilityData Ω χ' J' thetaTwo2) (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) {φ : Matrix ι ι ℤ}
    (hIndexJ : realSquareMatrix φ * J = J * realSquareMatrix φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → sameValueAt N (u N * (Δ • φ)) (T * u N)) ∧ realSquareMatrix T * J' = J' * realSquareMatrix T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, realSquareMatrix (fromBlocks a b c d) = fromBlocks (realSquareMatrix a) (realSquareMatrix b) (realSquareMatrix c) (realSquareMatrix d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have hPos22 : realSquareMatrix Ω * realSquareMatrix Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * realSquareMatrix Ω = -(realSquareMatrix Ω * Jᵀ) := by
    have := congrArg (fun X => realSquareMatrix Ω * X * realSquareMatrix Ω) a1
    simp only [← mul_assoc, hPos22, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (realSquareMatrix Ω), hPos22] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := exists_transported_infinitesimal D₁.abelianProd D₁'.abelianProd h.abelianProd (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have b1 : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.fiberPerm, mul_assoc, D₁.form.sq]
      have hOmegaPhiSumZero : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, b1, hOmegaPhiSumZero, fromBlocks_zero]) (by
      have b1 : realSquareMatrix (Ω * φᵀ * Ω) * J = J * realSquareMatrix (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, intToReal_transpose, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (realSquareMatrix Ω), mul_assoc (realSquareMatrix Ω) Jᵀ, ← transpose_mul, ← transpose_mul, hIndexJ]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, b1, hIndexJ])
  refine ⟨Δ, T.toBlocks₁₂, h1, fun N hN i j => ?_, ?_⟩
  · have := h2 N hN (.inl i) (.inr j)
    rw [← fromBlocks_toBlocks T] at this
    simp only [fromBlocks_smul, fromBlocks_multiply, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this
  · rw [← fromBlocks_toBlocks T, hb] at h3
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at h3
    exact h3.2.1
theorem GaloisThetaTransport.trans {σ' : ℂ ≃+* ℂ} (h : GaloisThetaTransport Ω σ Θ thetaTwo2 u) (h' : GaloisThetaTransport Ω σ' thetaTwo2 thetaTwist u') :
    GaloisThetaTransport Ω (σ.trans σ') Θ thetaTwist fun N => u' N * u N := by
  obtain ⟨κ, hκ, hWitness⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => congr_iff_limMatrix_eq.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, congr_iff_limMatrix_eq.1 (h.action_entry_compatible N N' a b), congr_iff_limMatrix_eq.1 (h'.action_entry_compatible N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, galois_exp_zmul a', Int.cast_mul, mul_div_assoc]
    · simp only [congr_iff_limMatrix_eq, map_mul, reduceMod_transpose, reduceMod_smul, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (rho2 N Ω), ← mul_assoc (rho2 N (u' N))ᵀ, ← mul_assoc (rho2 N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, hWitness N N' a b y hy, map_mul, hv' N N' a b _ (smul_mulVec_mem_lattice _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem theta_eq_scaled_pullback (D₁ : ActionCompatibilityData Ω χ J Θ) (D₁' : ActionCompatibilityData Ω χ' J' thetaTwo2) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (hIndexJ : realSquareMatrix γ * J = J' * realSquareMatrix γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * thetaTwo2 (hMem8 γ *ᵥ y) := by
  have ha : (hMem8 γ)ᵀ * hMem8 Ω * hMem8 γ = hMem8 Ω := by rw [← intToComplex_transpose, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (comp_mem_thetaSpace ha (by rw [← ofReal_realMatrix, ← map_mul, ← map_mul, hIndexJ]) D₁'.holomorphic) fun m =>
    funext fun y => by rw [translate_comp_linear ha, intToComplex_mulVec_cast, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (inverse_of_form_preserving D₁.form ha).2, -mul_neg] using congrFun hc ((-(hMem8 Ω * (hMem8 γ)ᵀ * hMem8 Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show thetaTwo2 (hMem8 γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem char_compat_of_theta_eq (D₁ : ActionCompatibilityData Ω χ J Θ) (D₁' : ActionCompatibilityData Ω χ' J' thetaTwo2) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, IsTorsionPoint y → Θ y = κ * thetaTwo2 (hMem8 γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (hMem8 γ)ᵀ * hMem8 Ω * hMem8 γ = hMem8 Ω := by rw [← intToComplex_transpose, ← map_mul, ← map_mul, hγ]
  have h' := D₁.holomorphic.1.eq_of_eq_on_torsion ((isEntire_const κ).mul (by simpa using D₁'.holomorphic.1.comp (hMem8 γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + matrixCentralizer m)
  rw [mulVec_add, intToComplex_mulVec_cast, D₁.theta_add_lattice, D₁'.theta_add_lattice, ← intToComplex_mulVec_cast, form_mulVec_mulVec, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (ex_ne_zero _) (mul_right_cancel₀ hy this)).symm
theorem transport_refl_of_theta_eq {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * thetaTwo2 (hMem8 γ *ᵥ y)) :
    GaloisThetaTransport Ω (RingEquiv.refl ℂ) Θ thetaTwo2 fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => congr_iff_limMatrix_eq.2 rfl, fun N _ => ⟨1, by simp, congr_iff_limMatrix_eq.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end Siegel2.GaloisActionOnDomainPoints
