/- Reading edition
Collects facts on the conjugation action of integral symplectic matrices, including the
identity law, compatibility of automorphisms with the operator 1 + 2·ad², and a norm
bound. These facts are assembled into the transfer statement.
-/

import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities
import P.SpecialSubvarieties.H.HodgeTraceFormPositivity
import P.Siegel.R.RiemannThetaSeriesConvergence

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.U
open Matrix Siegel4 HermitianTransfer.B
open Siegel2 (CoordinateFamily MatrixFamily SubFamily SymplecticIndex act2 domain2 siegelProof hcLe2 toR IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds LocalUniformization AdaptedPolynomialBasis placesFour TraceBoundedConjugatesInSet intMatrixToReal2)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 IsAut2)
open Siegel4.Determinant3.N (traceQuadForm intToRealMatrix castMatrix_inv_mul adjoint_eq_conj biquadraticEval_ad isInfinitesimallySymplectic_ad complexStructure_action conj_transpose_eq_complexStructure_mul trace_hodge_conj_eq_biquadraticEval biquadraticEval_nonneg)
open Siegel4.Determinant3.N renaming ad → matrixAction3
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

theorem den {κ : Type} [Fintype κ] (A : κ → MatrixFamily g ℚ) :
    ∃ (D : ℤ) (C : κ → MatrixFamily g ℤ), (D : ℝ) ≠ 0 ∧ ∀ k, intToRealMatrix (C k) = (D : ℝ) • toR (A k) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × SymplecticIndex g × SymplecticIndex g => A p.1 p.2.1 p.2.2
  choose c hc using h
  exact ⟨D, fun k => of fun i j => c (k, i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero D.2), fun k =>
    Matrix.ext fun i j => by simpa [intToRealMatrix, toR] using congrArg (Rat.cast : ℚ → ℝ) (hc (k, i, j))⟩

theorem powAct_mul (δ ε : SubFamily g) (Y) : matrixAction3 (δ * ε) Y = matrixAction3 δ (matrixAction3 ε Y) := by
  rw [adjoint_eq_conj, adjoint_eq_conj, adjoint_eq_conj]
  simp only [_root_.mul_inv_rev, Submonoid.coe_mul, map_mul, mul_assoc]

theorem pow_act_one (Y : MatrixFamily g ℝ) : matrixAction3 1 Y = Y := by
  rw [adjoint_eq_conj, inv_one, Submonoid.coe_one, map_one, mul_one, one_mul]

open scoped MatrixOrder in
theorem exists_diag_le_trace {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosDef) :
    ∃ C : ℝ, ∀ X, (P * X).PosSemidef → ∀ i, (P * X) i i ≤ C * X.trace := by
  obtain ⟨c, c0, H⟩ := Siegel2.GaloisActionOnDomainPoints.posDef_quadratic_lower_bound h.inv
  refine ⟨c⁻¹, fun X p i => (le_inv_mul_iff₀ c0).2 ?_⟩
  obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  conv_rhs => rw [← nonsing_inv_mul_cancel_left P X ((isUnit_iff_isUnit_det _).1 h.isUnit), e, ← mul_assoc,
    trace_mul_comm]
  rw [e, mul_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left ((sq (B k i)).ge.trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (B k j)) (Finset.mem_univ i))) c0.le).trans (H (B k))

theorem index {G A : Type} [Group G] (H : Subgroup G) (f : G → A) (h : (Set.range f).Finite)
    (k : ∀ a b, f a = f b → a * b⁻¹ ∈ H) : H.FiniteIndex := by
  have := h.to_subtype
  have := Finite.of_injective (fun q : G ⧸ H => (⟨f q.out⁻¹, _, rfl⟩ : Set.range f)) fun p q e => by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (inv_inv q.out ▸ k _ _ (Subtype.ext_iff.1 e))
  exact H.finiteIndex_of_finite_quotient

variable {c : PeriodRepresentation L J₀ g m}

theorem exceptionRateNNReal (l1 : coefficientNorm2) {τ x} (h : c.Corresponds τ x) (u) :
    hcLe2 τ * rhoLinear ℝ c u * hcLe2 τ = -rhoLinear ℝ c ((1 + (2 : ℝ) • ad L ℝ x ^ 2) *ᵥ u) := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_add, map_smul, ← affine_commutator_rho,
    ← smul_right_inj (two_ne_zero' ℝ), smul_neg, smul_add, smul_sub, ← mul_smul_comm 2 _ (rhoLinear ℝ c _),
    ← smul_mul_assoc 2 (rhoLinear ℝ c _), ← affine_commutator_rho, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) a * rhoLinear ℝ c u + rhoLinear ℝ c u * a

theorem conj_combination_eq_neg (l1 : coefficientNorm2) {τ x} (h : c.Corresponds τ x) (w) : hcLe2 τ * zCombination ℝ c w * hcLe2 τ = -zCombination ℝ c w := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [← show zCombination ℝ c w * c.coordinateEmbedding2 x = c.coordinateEmbedding2 x * _ from ((central_commutes_rho c w x).smul_right 2).add_right (central_commutes_central c w _), mul_assoc, a,
    mul_neg_one]

theorem automorphism_conj_ad_sq_comm {γ} (h : IsAut2 L J₀ γ) (x) : (1 + (2 : ℝ) • ad L ℝ (hgZero2 ℝ γ *ᵥ x) ^ 2) * hgZero2 ℝ γ =
    hgZero2 ℝ γ * (1 + (2 : ℝ) • ad L ℝ x ^ 2) := by
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, ← cast_matrix_intertwines_ad h, ← mul_assoc,
    ← cast_matrix_intertwines_ad h, mul_assoc]

theorem toFamily2 (locUnif : LocalUniformization) (x w) : IsInfinitesimallySymplectic (rhoLinear ℝ c x + zCombination ℝ c w) := by
  obtain ⟨s, a, b⟩ := (locUnif g).2.1
  exact (b _).1 (Submodule.span_mono (Set.image_mono fun A h => (a A).2 (generated_lie_is_symplectic c locUnif A h)) ((mem_real_span_iff_rho_add_central c _).2 ⟨x, w, rfl⟩))

theorem norm (l1 : coefficientNorm2) (locUnif : LocalUniformization) (p : J₀ ∈ periodPoints2 L) : ∃ C : ℝ, ∀ γ, IsAut2 L J₀ γ → ∀ τ, c.Corresponds τ (hgZero2 ℝ γ *ᵥ J₀) → ∀ i,
    traceQuadForm (hcLe2 τ) (rhoLinear ℝ c (hgZero2 ℝ γ *ᵥ Pi.single i 1)) (rhoLinear ℝ c (hgZero2 ℝ γ *ᵥ Pi.single i 1)) ≤ C := by
  obtain ⟨C, H⟩ := exists_diag_le_trace p.2
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n) ℝ, ∀ u v, u ⬝ᵥ T *ᵥ v = (rhoLinear ℝ c u * rhoLinear ℝ c v).trace :=
    ⟨of fun i j => (toR (c.ρ i) * toR (c.ρ j)).trace, fun u v => by
      rw [rho_linear_apply, rho_linear_apply, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec,
        Finset.mul_sum, of_apply, smul_eq_mul, toR, mul_assoc, mul_comm (v _)]⟩
  have hTransposeEq := (conjTranspose_eq_transpose_of_trivial _).symm.trans p.2.1
  refine ⟨C * ((killingMatrix2 L ℝ)⁻¹ * T).trace, fun γ a τ o i => ?_⟩
  have k : ∀ u v, u ⬝ᵥ (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) * (hgZero2 ℝ γ⁻¹ * ((killingMatrix2 L ℝ)⁻¹ * T * hgZero2 ℝ γ))) *ᵥ v =
      traceQuadForm (hcLe2 τ) (rhoLinear ℝ c (hgZero2 ℝ γ *ᵥ u)) (rhoLinear ℝ c (hgZero2 ℝ γ *ᵥ v)) := fun u v => by
    rw [traceQuadForm, exceptionRateNNReal l1 o, neg_mul (rhoLinear ℝ c _), trace_neg, ← hT, mulVec_mulVec u, automorphism_conj_ad_sq_comm a, ← hTransposeEq,
      transpose_neg, transpose_mul, killing_matrix_transpose, neg_mul, neg_mulVec, dotProduct_neg, mul_assoc, ← mul_assoc (killingMatrix2 L ℝ),
      show killingMatrix2 L ℝ * hgZero2 ℝ γ⁻¹ = (hgZero2 ℝ γ)ᵀ * killingMatrix2 L ℝ by
        conv_lhs => rw [← cast_matrix_preserves_killing a, mul_assoc, (cast_integral_matrix_inv_products γ).1, mul_one], mul_assoc, mul_assoc _ T,
      mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero p).isUnit, ← mul_assoc, ← transpose_mul, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec v]
  have := H _ (.of_dotProduct_mulVec_nonneg (matrix_ext_of_dot_mul_vec fun u v => by
    rw [conjTranspose_eq_transpose_of_trivial, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, k, k, traceQuadForm, traceQuadForm,
      mul_assoc, trace_mul_comm, ← mul_assoc]) fun u => (biquadraticEval_nonneg l1 o.1.1 (by simpa using toFamily2 (c := c) locUnif _ 0)).trans_eq
        (k u u).symm) i
  rw [trace_mul_comm, mul_assoc _ (hgZero2 ℝ γ), (cast_integral_matrix_inv_products γ).1, mul_one] at this
  rw [← k, mulVec_single_one, single_one_dotProduct]
  exact this

theorem transfer_statement_of_inputs (l1 : coefficientNorm2) (gramBounds : GramDeterminantBounds) (locUnif : LocalUniformization) (red : AdaptedPolynomialBasis) (hLevelStep2 : placesFour) (hPointBound9 : TraceBoundedConjugatesInSet) (pt : DomainPointsHaveHermitianLifts) : UpperComparisonAndFiniteKernel := by
  intro g n m L J₀ c p Γ a hΓ ha
  have o : ∀ γ : Γ, c.Corresponds (a γ c.τ₀) (hgZero2 ℝ γ.1 *ᵥ J₀) := fun γ => ha γ _ _ (base_point_corresponds c l1)
  have sg : ∀ (δ : SubFamily g), ∀ τ ∈ siegelProof g, act2 δ.1 τ ∈ siegelProof g := fun δ τ s => by
    rw [(gramBounds g).1]; exact (((gramBounds g).2.2.2 _ ((gramBounds g).2.1 _).1).2 _ s).1
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hReduced16, red⟩ := red g
    obtain ⟨r', r1, hLevelStep2⟩ := hLevelStep2 g r hReduced16
    obtain ⟨B, hPointBound9⟩ := hPointBound9 (SymplecticIndex g) r' r1
    obtain ⟨D, C, hD, hC⟩ := den (Sum.elim c.ρ c.z)
    obtain ⟨N, hN⟩ := norm (c := c) l1 locUnif p
    choose δ hδ using fun γ => red _ (o γ).1.1
    obtain ⟨F, f1, f2⟩ : ∃ F : Γ → Fin n ⊕ Fin m → MatrixFamily g ℤ,
        (∀ γ i, intMatrixToReal2 (F γ (.inl i)) = (D : ℝ) • matrixAction3 (δ γ) (rhoLinear ℝ c (hgZero2 ℝ γ.1 *ᵥ Pi.single i 1))) ∧
          ∀ γ k, intMatrixToReal2 (F γ (.inr k)) = (D : ℝ) • matrixAction3 (δ γ) (zCombination ℝ c (Pi.single k 1)) :=
      ⟨fun γ k => (δ γ).1 * Sum.elim (fun i => ∑ j, γ.1.1 j i • C (.inl j)) (fun k => C (.inr k)) k * (δ γ)⁻¹.1,
        fun γ i => by
          rw [← map_smul, adjoint_eq_conj, mulVec_single_one, rho_linear_apply, Finset.smul_sum]
          refine (map_mul intToRealMatrix _ _).trans (congrArg (· * _) ((map_mul intToRealMatrix _ _).trans (congrArg _
            ((map_sum intToRealMatrix _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))))
          rw [map_zsmul, hC, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
          rfl, fun γ k => by
          rw [← map_smul, adjoint_eq_conj, zCombination, Fintype.linearCombination_apply_single, one_smul]
          exact (map_mul intToRealMatrix _ _).trans (congrArg (· * _) ((map_mul intToRealMatrix _ _).trans (congrArg _ (hC (.inr k)))))⟩
    have g1 : ∀ γ v, matrixAction3 (δ γ) (rhoLinear ℝ c (hgZero2 ℝ γ.1 *ᵥ v)) = ∑ i, (v i / D) • intMatrixToReal2 (F γ (.inl i)) := fun γ v => by
      simp only [f1, smul_smul, div_mul_cancel₀ _ hD, ← map_smul, ← mulVec_smul, ← map_sum, ← mulVec_sum,
        ← pi_eq_sum_univ']
    have g2 : ∀ γ w, matrixAction3 (δ γ) (zCombination ℝ c w) = ∑ i, (w i / D) • intMatrixToReal2 (F γ (.inr i)) := fun γ v => by
      simp only [f2, smul_smul, div_mul_cancel₀ _ hD, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
    have s1 : ∀ x, IsInfinitesimallySymplectic (rhoLinear ℝ c x) := fun x => by simpa using toFamily2 (c := c) locUnif x 0
    have s2 : ∀ w, IsInfinitesimallySymplectic (zCombination ℝ c w) := fun w => by simpa using toFamily2 (c := c) locUnif 0 w
    obtain ⟨ν, hν⟩ := ((Set.finite_range fun k => (-zCombination ℝ c (Pi.single k 1) * zCombination ℝ c (Pi.single k 1)).trace).insert
      N).insert 1 |>.bddAbove
    have hFEntryBound : ∀ γ k i j, |(F γ k i j : ℝ)| ≤ B * (D * (D * ν)) := fun γ k => by
      have s := (o γ).1.1
      have d := mul_self_pos.2 hD
      refine hPointBound9 _ _ _ (Set.range (F γ)) (hLevelStep2 _ (hδ γ)).1 (mul_assoc (D : ℝ) _ _ ▸ mul_pos d
        (one_pos.trans_le (hν (.inl rfl)))) ?_ _ ⟨k, rfl⟩ ?_
      · rintro _ ⟨j | j, rfl⟩ <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul,
          smul_eq_mul, ← mul_assoc (D : ℝ)] <;> refine mul_le_mul_of_nonneg_left ?_ d.le
        · rw [trace_hodge_conj_eq_biquadraticEval l1 (sg _ _ s) (isInfinitesimallySymplectic_ad _ (s1 _)), complexStructure_action gramBounds _ s, biquadraticEval_ad]
          exact (hN _ (hΓ _ γ.2) _ (o γ) j).trans (hν (.inr (.inl rfl)))
        · rw [trace_hodge_conj_eq_biquadraticEval l1 (sg _ _ s) (isInfinitesimallySymplectic_ad _ (s2 _)), complexStructure_action gramBounds _ s, biquadraticEval_ad, traceQuadForm, conj_combination_eq_neg l1 (o γ)]
          exact hν (.inr (.inr ⟨j, rfl⟩))
      · obtain k | k := k <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm] <;>
          refine Submodule.smul_mem _ _ ?_
        · rw [conj_transpose_eq_complexStructure_mul l1 (sg _ _ s) (isInfinitesimallySymplectic_ad _ (s1 _)), complexStructure_action gramBounds _ s, ← map_mul, ← map_mul, exceptionRateNNReal l1 (o γ), map_neg,
            mulVec_mulVec, show _ * hgZero2 ℝ γ.1 = _ from automorphism_conj_ad_sq_comm (hΓ _ γ.2) J₀, ← mulVec_mulVec, g1]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
        · rw [conj_transpose_eq_complexStructure_mul l1 (sg _ _ s) (isInfinitesimallySymplectic_ad _ (s2 _)), complexStructure_action gramBounds _ s, ← map_mul, ← map_mul, conj_combination_eq_neg l1 (o γ), map_neg, g2]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
    obtain ⟨b, hb⟩ := exists_nat_ge (B * (D * (D * ν)))
    have hInvPowAct : ∀ (ε : SubFamily g) Y, matrixAction3 ε⁻¹ (matrixAction3 ε Y) = Y := fun ε Y => by rw [← powAct_mul, inv_mul_cancel, pow_act_one]
    let H : Subgroup Γ :=
      { carrier := {γ | ∃ ε, (∀ v, matrixAction3 ε (rhoLinear ℝ c v) = rhoLinear ℝ c (hgZero2 ℝ γ.1 *ᵥ v)) ∧ ∀ w, matrixAction3 ε (zCombination ℝ c w) = zCombination ℝ c w}
        one_mem' := ⟨1, fun v => by rw [pow_act_one, Subgroup.coe_one, cast_integral_matrix_one, one_mulVec], fun _ => pow_act_one _⟩
        mul_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨ε * ε', fun v => by
          rw [powAct_mul, a', a, Subgroup.coe_mul, cast_integral_matrix_mul, mulVec_mulVec], fun w => by rw [powAct_mul, b', b]⟩
        inv_mem' := fun {γ} ⟨ε, a, b⟩ => ⟨ε⁻¹, fun v => by
          rw [← hInvPowAct ε (rhoLinear ℝ c (_ *ᵥ _)), a, mulVec_mulVec, Subgroup.coe_inv, (cast_integral_matrix_inv_products γ.1).1, one_mulVec],
          fun w => (congrArg _ (b w).symm).trans (hInvPowAct _ _)⟩ }
    refine ⟨H, index H F ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.finite_Icc (-b : ℤ) b).subset (by
        rintro _ ⟨γ, rfl⟩ k i j
        exact abs_le.1 (by exact_mod_cast (hFEntryBound γ k i j).trans hb))) fun γ γ' e => ⟨(δ γ)⁻¹ * δ γ', fun v => ?_,
          fun w => by rw [powAct_mul, g2, ← e, ← g2, hInvPowAct]⟩, fun γ ⟨ε, e1, e2⟩ => ⟨ε, Subgroup.subset_closure fun A h => ?_,
            fun τ h => ?_⟩⟩
    · rw [Subgroup.coe_mul, cast_integral_matrix_mul, ← mulVec_mulVec, ← hInvPowAct (δ γ) (rhoLinear ℝ c (_ *ᵥ _)), g1, e, ← g1, mulVec_mulVec,
        Subgroup.coe_inv, (cast_integral_matrix_inv_products γ'.1).1, one_mulVec, powAct_mul]
    · obtain ⟨x, w, rfl⟩ := (mem_lie_span_iff_rho_add_central c A).1 h
      refine ⟨_, (mem_lie_span_iff_rho_add_central c _).2 ⟨hgZero2 ℚ γ.1 *ᵥ x, w, rfl⟩, ?_⟩
      change intToRealMatrix _ * toR _ = toR _ * intToRealMatrix _
      rw [toR_add2, toR_add2, to_real_rho_linear, to_real_rho_linear, to_real_central_linear, show (fun i => ((hgZero2 ℚ γ.1 *ᵥ x) i : ℝ)) = hgZero2 ℝ γ.1 *ᵥ fun i => x i from
        funext fun i => by simp [mulVec, dotProduct], ← e1]
      conv_rhs => rw [← e2, ← map_add, adjoint_eq_conj, mul_assoc, castMatrix_inv_mul, mul_one]
    · obtain ⟨x, -, q⟩ := pt g n m L J₀ c p τ h
      refine (l1 g).2.1 (ha γ _ _ q).1.1 (sg _ _ h.1) ?_
      rw [(ha γ _ _ q).2, complexStructure_action gramBounds _ h.1, q.2, double_eq_add, double_eq_add, map_add, map_smul, e1, e2]
      rfl
  · obtain ⟨r, hReduced16, H⟩ := Siegel2.GaloisActionOnDomainPoints.posDef_quadratic_lower_bound p.2
    choose b hb using fun j => exists_nat_ge
      ((-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) : Matrix _ _ ℝ) j j / r)
    refine .of_finite_image (f := fun γ : Γ => γ.1.1) ((Set.Finite.pi' fun _ => Set.Finite.pi' fun j =>
      Set.finite_Icc (-b j : ℤ) (b j)).subset ?_) fun _ _ _ _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, h, rfl⟩ i j
    have e : hgZero2 ℝ γ.1 *ᵥ J₀ = J₀ := affine_representation_injective c ((o γ).2.symm.trans ((congrArg hcLe2 (h _ (base_point_corresponds c l1).1)).trans (base_point_corresponds c l1).2))
    have t := automorphism_conj_ad_sq_comm (hΓ _ γ.2) J₀
    have := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)) hReduced16.le).trans
      (H (hgZero2 ℝ γ.1 *ᵥ Pi.single j 1))
    rw [e] at t
    rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← mul_assoc, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, cast_matrix_preserves_killing (hΓ _ γ.2), mulVec_single_one, mulVec_single_one,
      dotProduct_single_one, ← le_div_iff₀' hReduced16] at this
    have k : γ.1.1 i j ^ 2 ≤ b j := by exact_mod_cast show ((γ.1.1 i j : ℤ) : ℝ) ^ 2 ≤ b j from this.trans (hb j)
    exact abs_le.1 ((Int.le_self_sq _).trans ((sq_abs _).trans_le k))

end HermitianTransfer.U
