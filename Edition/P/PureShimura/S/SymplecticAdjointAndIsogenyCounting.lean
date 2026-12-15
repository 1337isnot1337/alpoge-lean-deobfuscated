/- Reading edition
Defines the symplectic adjoint of a matrix, proves it is an involutive anti-automorphism
compatible with casts and intertwiners, and uses it to bound isogeny-type correspondences
between Siegel points.
-/

import P.PureShimura.R.RationalBaseChangeAndTraceForms
import P.PureShimura.G.GaloisConjugatesAndFieldDegreeBounds
import P.PureShimura.I.IntegralReductionOfQuadraticForms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Siegel2 Siegel2.GaloisActionOnDomainPoints
open scoped Kronecker
variable {g : ℕ}
section
variable {R : Type} [CommRing R] {x y : MatrixFamily g R}
def degree4 (x : MatrixFamily g R) : MatrixFamily g R := -J (Fin g) R * xᵀ * J (Fin g) R
theorem transpose_mul_J_eq (x : MatrixFamily g R) : xᵀ * J (Fin g) R = J (Fin g) R * degree4 x := by
  rw [degree4, ← mul_assoc, ← mul_assoc, mul_neg, J_squared, neg_neg, one_mul]
theorem symplecticAdjoint_eq_of_transpose_mul (h : xᵀ * J (Fin g) R = J (Fin g) R * y) : degree4 x = y := by
  rw [degree4, mul_assoc, h, ← mul_assoc, neg_mul, J_squared, neg_neg, one_mul]
theorem degree_mul4 (x y : MatrixFamily g R) : degree4 (x * y) = degree4 y * degree4 x :=
  symplecticAdjoint_eq_of_transpose_mul (by rw [transpose_mul, mul_assoc, transpose_mul_J_eq, ← mul_assoc, transpose_mul_J_eq, mul_assoc])
theorem degree_basis : degree4 (1 : MatrixFamily g R) = 1 := symplecticAdjoint_eq_of_transpose_mul (by simp)
theorem symplecticAdjoint_neg (x : MatrixFamily g R) : degree4 (-x) = -degree4 x := by simp [degree4]
theorem symplecticAdjoint_involutive (x : MatrixFamily g R) : degree4 (degree4 x) = x := symplecticAdjoint_eq_of_transpose_mul (by
  simpa [J_transpose] using (congrArg transpose (transpose_mul_J_eq x)).symm)
theorem isInfSymplectic_iff_adjoint_eq_neg : IsInfinitesimallySymplectic x ↔ degree4 x = -x :=
  ⟨fun h => symplecticAdjoint_eq_of_transpose_mul (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h), fun h => by rw [IsInfinitesimallySymplectic, transpose_mul_J_eq, h, mul_neg, neg_add_cancel]⟩
theorem symplecticAdjoint_mem_matrix {Γ : Subring R} (h : x ∈ Γ.matrix) : degree4 x ∈ Γ.matrix := by
  have : J (Fin g) R ∈ Γ.matrix := by
    rw [← Matrix.map_J _ (Int.castRingHom R)]; exact fun i j => intCast_mem Γ _
  exact mul_mem (mul_mem (neg_mem this) fun i j => h j i) this
theorem adjoint_intertwine {a a' b b' : MatrixFamily g R} (h : x * a = b * x) (p : degree4 a = a') (q : degree4 b = b') : degree4 x * b' = a' * degree4 x := by
  rw [← p, ← q, ← degree_mul4, ← h, degree_mul4]
end
theorem cast_adjoint (K : Type) [Field K] [CharZero K] (x : MatrixFamily g ℚ) : auxWidth K (degree4 x) = degree4 (auxWidth K x) := by
  rw [degree4, degree4, map_mul, map_mul, map_neg, ← Matrix.map_J _ (Rat.castHom K)]; rfl
theorem transpose_mul_hodgeMetric (l1 : coefficientNorm2) {τ₁ τ₂ : CoordinateFamily g} (h₁ : τ₁ ∈ siegelProof g) (h₂ : τ₂ ∈ siegelProof g) {ψ : MatrixFamily g ℝ} (h : ψ * hcLe2 τ₁ = hcLe2 τ₂ * ψ) :
    ψᵀ * extendModuli τ₂ = extendModuli τ₁ * degree4 ψ := by
  have := adjoint_intertwine h (isInfSymplectic_iff_adjoint_eq_neg.1 ((l1 g).1 _ h₁).2.1) (isInfSymplectic_iff_adjoint_eq_neg.1 ((l1 g).1 _ h₂).2.1)
  rw [extendModuli, extendModuli, ← mul_neg, ← mul_neg, ← mul_assoc, transpose_mul_J_eq, mul_assoc, this, mul_assoc]
def HasBoundedIsogeny (δ : ℕ) (τ₁ τ₂ : CoordinateFamily g) : Prop := ∃ 𝔞 : Submodule ℚ (MatrixFamily g ℚ), (∃ φ ∈ 𝔞, IsUnit φ) ∧
  (∀ φ ∈ 𝔞, auxWidth ℝ φ * hcLe2 τ₁ = hcLe2 τ₂ * auxWidth ℝ φ) ∧ ∀ T, Wi2 T → ∃ φ ∈ 𝔞, Wi2 ((δ : ℚ) • φ) ∧ ∀ ψ ∈ 𝔞, (degree4 ψ * φ).trace = (degree4 ψ * T).trace
theorem HasBoundedIsogeny.act2 (routing_lower_bound : GramDeterminantBounds) {δ : ℕ} {τ₁ τ₂ : CoordinateFamily g} (h₁ : τ₁ ∈ siegelProof g) (h₂ : τ₂ ∈ siegelProof g) (h : HasBoundedIsogeny δ τ₁ τ₂) (γ₁ γ₂ : SubFamily g) :
    HasBoundedIsogeny δ (Siegel2.act2 γ₁.1 τ₁) (Siegel2.act2 γ₂.1 τ₂) := by
  obtain ⟨𝔞, ⟨φ, a, u⟩, b, c⟩ := h
  have k : ∀ γ : SubFamily g, ∃ x : MatrixFamily g ℚ, Wi2 x ∧ Wi2 (degree4 x) ∧ degree4 x * x = 1 ∧ ∀ τ ∈ siegelProof g, auxWidth ℝ x * hcLe2 τ = hcLe2 (Siegel2.act2 γ.1 τ) * auxWidth ℝ x :=
    fun γ => ⟨intToRat γ.1, is_integral_cast_int _, symplecticAdjoint_mem_matrix (Γ := (Int.castRingHom ℚ).range) (is_integral_cast_int _), by
      rw [degree4, mul_assoc, mul_assoc, ← mul_assoc _ᵀ, SymplecticGroup.mem_iff'.1 ((routing_lower_bound g).2.1 γ).1, neg_mul, J_squared, neg_neg],
      fun τ m => by rw [(routing_lower_bound g).1]; exact (periodComplexStructure_action routing_lower_bound ((routing_lower_bound g).2.1 γ).1 m).2⟩
  obtain ⟨x, x1, hXCondition, hXMulEqOne, hXAction⟩ := k γ₁
  obtain ⟨y, hYMem, y2, hYMulEqOne, hYAction⟩ := k γ₂
  have hXMulEqOneRev := mul_eq_one_comm.1 hXMulEqOne
  refine ⟨𝔞.map (LinearMap.mulLeft ℚ y ∘ₗ LinearMap.mulRight ℚ (degree4 x)), ⟨_, ⟨φ, a, rfl⟩, (IsUnit.of_mul_eq_one_right _ hYMulEqOne).mul
    (u.mul (.of_mul_eq_one _ hXMulEqOne))⟩, ?_, fun T z => ?_⟩
  · rintro _ ⟨φ, a, rfl⟩
    refine ((IsUnit.of_mul_eq_one_right _ hXMulEqOne).map (auxWidth ℝ)).mul_right_cancel ?_
    change auxWidth ℝ (y * (φ * degree4 x)) * _ * _ = _ * auxWidth ℝ (y * (φ * degree4 x)) * _
    rw [mul_assoc, ← hXAction _ h₁, ← mul_assoc, mul_assoc (hcLe2 _), ← map_mul, mul_assoc y, mul_assoc φ, hXMulEqOne, mul_one, map_mul, mul_assoc,
      b φ a, ← mul_assoc, hYAction _ h₂, mul_assoc]
  · obtain ⟨φ, a, d, e⟩ := c _ (y2.mul (z.mul x1))
    refine ⟨_, ⟨φ, a, rfl⟩, by simpa using hYMem.mul (d.mul hXCondition), ?_⟩
    rintro _ ⟨ψ, m, rfl⟩
    change (degree4 (y * (ψ * degree4 x)) * (y * (φ * degree4 x))).trace = (degree4 (y * (ψ * degree4 x)) * T).trace
    simp only [degree_mul4, symplecticAdjoint_involutive, mul_assoc, ← mul_assoc (degree4 y) y, hYMulEqOne, one_mul]
    rw [trace_mul_comm x, trace_mul_comm x]
    simp only [mul_assoc, hXMulEqOne, mul_one, e ψ m]
theorem count2 (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (red : Siegel2.AdaptedPolynomialBasis) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (exists_lower_bound_of_four_places : placesFour) (hFrame7 : TraceBoundedConjugatesInSet) (g : ℕ) : ∃ c : ℕ, ∀ δ, 0 < δ →
    ∀ τ₁ ∈ siegelProof g, ∃ F : Finset (CoordinateFamily g), F.card ≤ (δ + 2) ^ c ∧ ∀ τ₂ ∈ siegelProof g, HasBoundedIsogeny δ τ₁ τ₂ → ∃ γ : SubFamily g, Siegel2.act2 γ.1 τ₂ ∈ F := by
  obtain ⟨c₀, c0, red⟩ := red g
  obtain ⟨c₁, c1, exists_lower_bound_of_four_places⟩ := exists_lower_bound_of_four_places g c₀ c0
  obtain ⟨c₂, c2, s1⟩ := s1 (SymplecticIndex g) c₁ c1
  have hMinPos := lt_min c1 c2
  obtain ⟨C, haStep⟩ := PureShimura2.R.haStep hFrame7 (SymplecticIndex g × SymplecticIndex g) (pow_pos hMinPos 2)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨c, hc⟩ := submoduleComap2 (((2 * (Polynomial.C A * (Polynomial.X * (Polynomial.X * Polynomial.C (Fintype.card (SymplecticIndex g × SymplecticIndex g))) + 1)) + 1) ^
    Fintype.card (SymplecticIndex g × SymplecticIndex g)) ^ Fintype.card (SymplecticIndex g × SymplecticIndex g))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : ApproximableFamily _ fun τ => IsReduced3 c₀ τ ∧ HasBoundedIsogeny δ (Siegel2.act2 γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.act2 routing_lower_bound h₁ h₂ _ _⟩⟩
  generalize Siegel2.act2 γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + 1) = X
  have : ∀ τ, IsReduced3 c₀ τ ∧ HasBoundedIsogeny δ τ₁ τ → ∃ M : Matrix (SymplecticIndex g × SymplecticIndex g) (SymplecticIndex g × SymplecticIndex g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, intMatrixToReal2 M *ᵥ w = lowerUnit T → T * hcLe2 τ₁ = hcLe2 τ * T) ∧ ∃ φ w, IsUnit φ ∧ intMatrixToReal2 M *ᵥ w = lowerUnit φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 e3 using fun q : SymplecticIndex g × SymplecticIndex g => e (height_mul2 (single q.1 q.2 1)) (is_integral_cast_int _)
    choose Z hDataZ using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (SymplecticIndex g × SymplecticIndex g) (SymplecticIndex g × SymplecticIndex g) ℝ, P = Matrix.of fun p q => lowerUnit (auxWidth ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : intMatrixToReal2 (Matrix.of fun p q : SymplecticIndex g × SymplecticIndex g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [intMatrixToReal2, height_mul2, hP, lowerUnit] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hDataZ q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((mulVec_eq_zero_of_det_ne_zero _ (SymplecticIndex g) _ _ _ hMinPos ((mulVec_eq_zero_of_det_ne_zero _ (SymplecticIndex g) _ _ _ c1 (exists_lower_bound_of_four_places τ r).1).1 _ hMinPos (min_le_left _ _))).2 _ _
      ((mulVec_eq_zero_of_det_ne_zero _ (SymplecticIndex g) _ _ _ c2 (s1 _ _ (exists_lower_bound_of_four_places τ₁ r₁).1).2).1 _ hMinPos (min_le_right _ _))).1
    have hKronecker := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, lowerUnit (auxWidth ℝ ψ) ᵥ* (extendModuli τ ⊗ₖ (extendModuli τ₁)⁻¹ * P) = lowerUnit (auxWidth ℝ ψ) ᵥ* (extendModuli τ ⊗ₖ (extendModuli τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := vecFlatten_kronecker_form_eq_trace p1 (transpose_mul_hodgeMetric l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (auxWidth ℝ (φ q))).trans ?_
      rw [← cast_adjoint, ← map_mul, trace_ratCast2, e3 q ψ m, ← trace_ratCast2, map_mul, cast_adjoint, ← this,
        show lowerUnit (auxWidth ℝ (height_mul2 (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [lowerUnit, height_mul2]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [lowerUnit, height_mul2, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize extendModuli τ ⊗ₖ (extendModuli τ₁)⁻¹ = G at w hKronecker k
    have s : Gᵀ = G := hKronecker.1
    have hTransposeMulGPEq : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have hSelfAdjoint : Pᵀ * G = G * P := by
      have := congrArg transpose hTransposeMulGPEq
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, hTransposeMulGPEq, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, hJCondition, hSum⟩ := PureShimura2.R.trace_idempotent_eq_nat_le_card (hKronecker.isUnit.mul_left_cancel (by rw [← mul_assoc, ← hSelfAdjoint, mul_assoc, hTransposeMulGPEq]) : P * P = P)
    have hPIdempotent : P * P = P := hKronecker.isUnit.mul_left_cancel (by rw [← mul_assoc, ← hSelfAdjoint, mul_assoc, hTransposeMulGPEq])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • lowerUnit (auxWidth ℝ φ₀), u.map (auxWidth ℝ), ?_⟩
    · have := haStep G _ 1 1 _ (δ * (δ * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + 1) (one_mul 1) (by simpa [intMatrixToReal2] using w) hKronecker.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, hSelfAdjoint, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, hPIdempotent, trace_smul, trace_smul, hSum, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • auxWidth ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, lowerUnit, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← hSelfAdjoint, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit hKronecker.isUnit this
  choose! f f1 f2 hCombined3 using this
  refine approximableFamily_of_injective (boundedSupport_pi fun _ => boundedSupport_pi fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := hCombined3 τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))

end PureShimura2.HasPermutationExpansion
