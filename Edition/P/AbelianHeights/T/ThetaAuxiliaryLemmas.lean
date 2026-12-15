/- Reading edition
Collects helper results on ring map evaluation, degree bounds for adjoined algebraic
elements, linear expression of theta gradients via minors, monotonicity of energy
conditions and growth bounds.
-/

module
public import P.AbelianHeights.H.HeightAndKernelStatements
public import P.AbelianHeights.C.ConeDiscriminantBound
public import P.AbelianHeights.C.ConeIdealRefinement
public import P.AbelianHeights.T.ThetaHeightDiscriminantAssembly
public import P.Arithmetic.N.NumberFieldHeightUnderExtension
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeftBaseConditionReduction
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Matrix

theorem map_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

theorem finrank_adjoin_image_le_prod_degree {K E ι : Type*} [Field K] [Field E] [Algebra K E] (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

theorem exists_matrix_theta_gradient_via_minors {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E₀ : Fin g → ThetaCharacteristic g M)
    (h : gradientThetaDet M τ E₀ ≠ 0) (t : ℂ) (ht : t ≠ 0) : ∃ Λ : Matrix (Fin g) (Fin g) ℂ, ∀ e,
      (fun j => weightedThetaSeries2 {j} M τ 0 e) =
        (fun j => t * gradientThetaDet M τ (Function.update E₀ j e)) ᵥ* Λ := by
  classical
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => weightedThetaSeries2 {j} M τ 0 (E₀ i) with hA
  have hDetNeZero : A.det ≠ 0 := h
  refine ⟨(t * A.det)⁻¹ • A, fun e => ?_⟩
  set u : Fin g → ℂ := fun j => weightedThetaSeries2 {j} M τ 0 e with hu
  have hDetUpdate : ∀ j, gradientThetaDet M τ (Function.update E₀ j e) = (A.updateRow j u).det := by
    intro j
    unfold gradientThetaDet
    congr 1
    ext a b
    by_cases hab : a = j
    · subst hab; simp [A, u]
    · simp [A, u, Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have hc : (fun j => t * gradientThetaDet M τ (Function.update E₀ j e)) = t • Aᵀ.cramer u := by
    funext j
    rw [hDetUpdate, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
      Matrix.det_transpose]
  rw [hc, Matrix.vecMul_smul, Matrix.smul_vecMul, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer,
    Matrix.det_transpose, smul_smul, smul_smul]
  have : (t * A.det)⁻¹ * (t * A.det) = 1 := inv_mul_cancel₀ (mul_ne_zero ht hDetNeZero)
  rw [mul_assoc, this, one_smul]

theorem energy_condition_mono {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} {H : E → Fin g → F} {D : ℕ}
    {A A' : ℝ} (h : HomogeneousSubstitutionHeightLowerBound H D A') (hA : A ≤ A') : HomogeneousSubstitutionHeightLowerBound H D A :=
  fun Ψ hΨ hD => hA.trans (h Ψ hΨ hD)

theorem cone_is_bounded_mono {𝒞 : Cone} {N N' : ℕ} (h : 𝒞.HasComplexityAtMost N) (hN : N ≤ N') : 𝒞.HasComplexityAtMost N' := by
  obtain ⟨coneGenerators, q, hSpan, hcard, hInvGen, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, hVPrimeSq⟩ := h
  have hN' : ((N : ℤ)) ≤ N' := by exact_mod_cast hN
  exact ⟨coneGenerators, q, hSpan, hcard.trans hN, fun G hG => ⟨(hInvGen G hG).1.trans hN, fun a => ((hInvGen G hG).2 a).trans hN'⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hN, fun k => ⟨((hq y).2.2.2 k).1.trans hN,
      fun a => (((hq y).2.2.2 k).2 a).trans hN'⟩⟩, hθ.trans hN, hη.trans hN, hΦ.trans hN, hA.trans hN,
    fun y => (hwt y).trans hN, hk.trans hN, fun f => ⟨(hW f).1.trans hN, fun a => ((hW f).2 a).trans hN'⟩,
    fun α => ⟨(hΔ α).1.trans hN, fun a => ((hΔ α).2 a).trans hN'⟩,
    fun α i => ⟨(hVPrimeSq α i).1.trans hN, fun a => ((hVPrimeSq α i).2 a).trans hN'⟩⟩

theorem size_bounds_of_lift {G G' : ℕ → ℕ} (hG : Lift G G') (s n d : ℕ) (hd : 1 ≤ d) :
    G (s + n) ≤ G' (s + n + d) ∧ (s + 1) ^ s * d ≤ G' (s + n + d) ∧
      discriminantGrowthBound (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) * d ≤ G' (s + n + d) := by
  set b := s + n + d
  have h := hG.1
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => h.up hx hij
  have hb : ∀ i, b ≤ G^[i] b := fun i => h.le_growth_iterate i b
  have h1 : ∀ i, 1 ≤ G^[i] b := fun i => (by omega : 1 ≤ b).trans (hb i)
  have h2 : ∀ i, 2 ≤ G^[i + 1] b := fun i => (by omega : 2 ≤ b + (i + 1)).trans (h.add_le_iterate (i + 1) b)
  have hs : ∀ i, s ≤ G^[i] b := fun i => (by omega : s ≤ b).trans (hb i)
  have hs1 : ∀ i, s + 1 ≤ G^[i] b := fun i => (by omega : s + 1 ≤ b).trans (hb i)
  have hd' : ∀ i, d ≤ G^[i] b := fun i => (by omega : d ≤ b).trans (hb i)
  have hsLeIter : s + 2 ≤ G^[1] b := (by omega : s + 2 ≤ b + 1).trans (h.add_le_iterate 1 b)
  refine ⟨?_, ?_, ?_⟩
  · exact hG.le (i := 1) (by simpa using h.1 (by omega : s + n ≤ b)) (by norm_num)
  · exact hG.le (i := 2) (h.val_prod_le_add (h.twice_pow_le (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num)
  · set X := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d
    have hsq : (s + 2) ^ 2 ≤ G^[2] b := h.twice_pow_le hsLeIter (h2 0)
    have hX : X ≤ G^[5] b := h.val_add_le (h.two_pow_le_growth (h.val_add_le (hs 2) hsq))
      (U (h.val_prod_le_add (h.twice_pow_le (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num))
    have hX1 : X + 1 ≤ G^[6] b := h.val_add_le hX (h1 5)
    have hPowLeIter : (X + 1) ^ X ≤ G^[7] b := h.twice_pow_le hX1 (U hX (by norm_num))
    have hX2 : X ^ 2 ≤ G^[6] b := h.twice_pow_le hX (U (h2 3) (by norm_num))
    have hgen : innerPowerBound X ≤ G^[9] b :=
      h.val_add_le (h1 8) (h.val_prod_le_add (U hX2 (by norm_num)) hPowLeIter |>.trans (h.iterate_growth_le_tower (by norm_num) le_rfl))
    have hCubeLe : X ^ 3 ≤ G^[6] b := h.twice_pow_le hX (U (h.val_add_le (h1 2) (h2 1)) (by norm_num))
    have hprim : cubicPowerBound X ≤ G^[11] b :=
      h.val_add_le (h1 10) (h.val_prod_le_add (U hCubeLe (by norm_num)) (U hgen (by norm_num)))
    have hSqAddLe : X ^ 2 + 1 ≤ G^[7] b := h.val_add_le hX2 (h1 6)
    have hMulLe : X * (X ^ 2 + 1) ≤ G^[8] b := h.val_prod_le_add (U hX (by norm_num)) hSqAddLe
    have hSumLe : 1 + cubicPowerBound X + X * (X ^ 2 + 1) ≤ G^[13] b :=
      h.val_add_le (h.val_add_le (h1 11) hprim) (U hMulLe (by norm_num))
    have hTwoSqLe : 2 * X ^ 2 ≤ G^[7] b := h.val_prod_le_add (U (h2 0) (by norm_num)) hX2
    have hcd : discriminantGrowthBound X ≤ G^[14] b := h.val_prod_le_add (U hTwoSqLe (by norm_num)) hSumLe
    exact hG.le (i := 15) (h.val_prod_le_add hcd (hd' 14)) (by norm_num)

theorem theta_frame_exponent_le_sq {g s : ℕ} (h : g ≤ s) : thetaFrameExponent g ≤ (s + 2) ^ 2 := by
  unfold thetaFrameExponent
  have h1 : g * (g + 1) / 2 ≤ g * (g + 1) := Nat.div_le_self _ _
  have h2 : g * (g + 1) ≤ s * (s + 1) := Nat.mul_le_mul h (by omega)
  nlinarith

theorem aeval_aeval_int {σ τ A : Type*} [CommRing A] (x : τ → A) (F : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) : aeval x (aeval F P) = aeval (fun o => aeval x (F o)) P :=
  MvPolynomial.aeval_bind₁ x F P

theorem discriminant_twist_root_pow_eq_one {M : ℕ} (hM : 0 < M) : thetaRootOfUnity M ^ (8 * M ^ 2) = 1 := by
  unfold thetaRootOfUnity
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (8 * M ^ 2)) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeftBaseConditionReduction
