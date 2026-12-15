/- Reading edition
Shows real matrices in a Lie algebra span commute with commuting rational matrices, bounds
rescaled integer matrices, and combines bounded projectors and subspace counting to prove
the algebraic-integer Galois statement.
-/

import P.MixedShimura.A.AdmissibleLocusEquations
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G

theorem real_matrix_commutes_of_commutes {𝔥 : Lie g} {x : MatrixFamily g ℚ} (h : ∀ A ∈ 𝔥, A * x = x * A) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔥) :
    Y * realMatrix x = realMatrix x * Y :=
  sub_eq_zero.1 (linear_map_mem_of_mem_scalar_extension (U := 𝔥.toSubmodule) (LinearMap.mulRight ℝ (realMatrix x) - LinearMap.mulLeft ℝ (realMatrix x)) ⊥
    (fun A hA => sub_eq_zero.2 ((real_matrix_mul A x).symm.trans ((congrArg realMatrix (h A hA)).trans (real_matrix_mul x A)))) Y hY)

theorem scaled_int_matrix_height_le {m n : Type} {q N : ℕ} {z : Matrix m n ℤ} (hq : 0 < q) (h : ∀ i j, |z i j| ≤ N) {X : ℝ} (hX : (N : ℝ) ≤ X) :
    Control (X ^ 1) (ratMatrixToComplex3 (rationalMatrixQuotient q z)) := fun i j => by
  have e : ratMatrixToComplex3 (rationalMatrixQuotient q z) i j = (z i j : ℂ) / q := by simp [ratMatrixToComplex3, rationalMatrixQuotient, div_eq_inv_mul]
  rw [e, norm_div, Complex.norm_intCast, Complex.norm_natCast, pow_one]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (le_trans ?_ hX)
  exact_mod_cast h i j

theorem finiteness_statement_holds (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (adm : AdmissibleLocusCharacterization) (left_independent_input_proof : SubspaceCountingAndSeparationBounds) (hSecondBound21 : BoundedProjectorStatement) : hTwoLeC := by
  intro g r
  obtain ⟨e₁, h₁⟩ := hSecondBound21 g r
  obtain ⟨e₂, h₂⟩ := left_independent_input_proof (SymplecticIndex g) (Fin r)
  obtain ⟨e₃, h₃⟩ := left_independent_input_proof (Fin r) (Fin r)
  obtain ⟨e₄, h₄⟩ := exists_pow_bound_const_mul (Fintype.card (SymplecticIndex g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, ?_⟩
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, hQAux, hs₀, hV, hs, ht, hj, -, sU, hUAux⟩ h0 hγ ⟨⟨hT₁, -, hTAux, -⟩, hTransferCondition⟩ hA hcomm hε hFinalBound
  obtain ⟨P, p1, p2, hPSpec⟩ := h₁ 𝔥 U _ B hB hA hTAux ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have hNAddTwoPowLe : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have hFirstExponentBound := up e₁ (by omega)
  have hSecondExponentBound := (hNAddTwoPowLe e₂).trans (up _ (by omega))
  have hThirdExponentBound := (hNAddTwoPowLe e₃).trans (up _ (by omega))
  have hFourthBound := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at hFinalBound
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at hFourthBound
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 hFirstExponentBound hSecondExponentBound hThirdExponentBound hFourthBound hFinalBound
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (SymplecticIndex g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) hFourthBound
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) hFourthBound
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast hQAux) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((pow_add_self_le_pow_succ hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (rationalMatrixQuotient q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : SubstitutionDerivativeSystem B T) => pairedRow_binaryField_height_bounds hX hg hr (P := fun j k => ratMatrixToComplex3 (P j k)) (T := T)
    (fun j k a b => by
      have : ‖ratMatrixToComplex3 (P j k) a b‖ = ‖P j k a b‖ := by simp [ratMatrixToComplex3, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((hPSpec j k).1 a b).trans hFirstExponentBound)
    (scaled_int_matrix_height_le hq hV (hN.trans x1)) (scaled_int_matrix_height_le hq hs (hN.trans x1)) (bound_mono8 hT.2.1 (by rwa [pow_one]))
  have hem := pairedRow_binaryField_extend (fun j k => ratMatrixToComplex3 (P j k)) (ratMatrixToComplex3 (rationalMatrixQuotient q v₀)) (ratMatrixToComplex3 (rationalMatrixQuotient q s₀))
  have hI : Support2 ((q : ℚ) • rationalMatrixQuotient q v₀) := by
    rw [rationalMatrixQuotient, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact Support2.map v₀
  generalize rationalMatrixQuotient q v₀ = b₀ at ad hfb hem hI
  generalize rationalMatrixQuotient q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ siegelBlockMatrices g r) (h : Siegel2.IsAdmissibleExtension 𝔥 (tau2 T)) =>
    interp l1 base_ad_cube_mul_vec hT P (fun j k => real_matrix_commutes_of_commutes (hPSpec j k).2 h.2.2) (ratMatrixToComplex3 b₀) (ratMatrixToComplex3 c₀)
  have hCastWeightedCopies : ∀ x, weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) (ratMatrixToComplex3 x) = ratMatrixToComplex3 (blockMatrixAction P x) := fun x => (map_block_matrix_action (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ baseChangeSubmodule ℂ U, weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) y = y := fun y hy => sub_eq_zero.1
    (linear_map_mem_of_mem_scalar_extension (weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((hCastWeightedCopies x).trans (congrArg ratMatrixToComplex3 (p2 x hx)))) y hy)
  have hMapMemComplexU : ∀ y, weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) y ∈ baseChangeSubmodule ℂ U := fun y =>
    linear_map_mem_of_mem_scalar_extension _ _ (fun x _ => (hCastWeightedCopies x).symm ▸ rat_cast_mem_scalar_extension2 ℂ (p1 x)) y (mem_rationalSpan_top y)
  have hMapSubRealMatrix : ∀ v : MixedShimura2.IsPowerProductForm g r ℝ, local_rules (v - realMatrix b₀) = local_rules v - ratMatrixToComplex3 b₀ := fun v => by rw [of_real_matrix_sub, of_real_matrix_real_matrix]
  have cS : ∀ (c : ReducedFourVertexData r ℚ) (b : MixedShimura2.IsPowerProductForm g r ℚ) (v : MixedShimura2.IsPowerProductForm g r ℝ),
      local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) v) = ratMatrixToComplex3 c + (2 : ℂ)⁻¹ • symplecticBracket ℂ (ratMatrixToComplex3 b) (local_rules v) := fun c b v => by
    rw [of_real_matrix_add, of_real_matrix_smul, of_real_matrix_real_matrix, ← of_real_matrix_real_matrix b, show local_rules (scaledBoxBudget (realMatrix b) v) = scaledBoxBudget (local_rules (realMatrix b)) (local_rules v) from map_symplectic_bracket2 ofRealHom _ _]
    push_cast
    rfl
  have hRelationsAtBase : ∀ T, MixedShimura2.IsAdmissibleExtension 𝔮 T → pairedRowProduct (fun j k => ratMatrixToComplex3 (P j k)) (ratMatrixToComplex3 b₀) T = 0 ∧
      BinaryField (fun j k => ratMatrixToComplex3 (P j k)) (ratMatrixToComplex3 b₀) (ratMatrixToComplex3 c₀) T ∈ baseChangeSubmodule ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have hEqZero3 := complexify_mem_rationalSpan a2
    rw [hMapSubRealMatrix] at hEqZero3
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ hEqZero3)
    exact ⟨by rw [g1, fix _ hEqZero3, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (bracket_mem_complex_span ht.2.2.2 hEqZero3 (hMapMemComplexU f)))⟩
  obtain ⟨hPQ, γ₀, b, c, hBlockCondition, eγ⟩ := (rho_inv_mul_rho g r).2.2.1 γ hγ
  have hGammaSymplectic := ((routing_lower_bound g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have hLowerLeftEq := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at hLowerLeftEq
    rwa [hLowerLeftEq]
  have hb := Support2.map b
  have hMappedCSupported := Support2.map c
  have hMappedGammaSupported : Support2 (intToRat γ₀.1) := Support2.map γ₀.1
  rw [← hBlockCondition] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ hMappedCSupported hcs
  generalize intToRat γ₀.1 = γ₁ at eγ hGammaSymplectic hMappedGammaSupported hcomm
  obtain ⟨z0, hZBaseSpec, -⟩ := (base_ad_cube_mul_vec g r).1 T₀ h0.1
  have e1 := ((base_ad_cube_mul_vec g r).2.1 (tau2 T₀) h0.1.2 (lowerUnit T₀) _ hZBaseSpec).2.2.2.2 γ₁ hGammaSymplectic b₁ _ hcs
  rw [z0, ← eγ, ← (routing_lower_bound (g + r)).1] at e1
  have hsy : (hSignSq T₀ + local_rules (realMatrix ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b₁) (toR γ₁ * lowerUnit T₀))).IsSymm := by
    refine hZBaseSpec.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, scaledBoxBudget, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, hTransformedSpec, -⟩ := (base_ad_cube_mul_vec g r).2.1 _ (((routing_lower_bound g).2.2.2 γ₁ hGammaSymplectic).2 (tau2 T₀) h0.1.2).1 (toR γ₁ * lowerUnit T₀ + realMatrix b₁) _ hsy
  rw [← e1] at ev hTransformedSpec
  generalize act2 γ.1 T₀ = T₁ at ev hTransformedSpec hT₁ hTAux hTransferCondition hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : realMatrix γ₁ * (lowerUnit T₀ - realMatrix b₀) ∈ baseChangeSubmodule ℝ U := by
    refine linear_map_mem_of_mem_scalar_extension ⟨⟨fun y => realMatrix γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = blockMatrixAction P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [blockMatrixAction, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (hPSpec _ _).2]
    change realMatrix γ₁ * realMatrix x ∈ _
    rw [← real_matrix_mul, this]
    exact rat_cast_mem_scalar_extension2 ℝ (p1 _)
  have hv1 : lowerUnit T₁ - realMatrix b₀ = realMatrix γ₁ * (lowerUnit T₀ - realMatrix b₀) + realMatrix (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, real_matrix_sub, real_matrix_add, real_matrix_mul, Matrix.mul_sub]
    change realMatrix γ₁ * lowerUnit T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, hlMem5, hSmall25, hA3Lt⟩ := (h₂ N).2 U _ sU hn
    have d := one_le_denom_mul_norm_pairing l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((hMappedGammaSupported.mul hI).add (hb.smul q)).sub2 hI) hSmall25
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← hMapSubRealMatrix, hv1, of_real_matrix_add, map_add, fix _ (complexify_mem_rationalSpan hu), of_real_matrix_real_matrix, hCastWeightedCopies, add_sub_add_left_eq_sub, ← rat_matrix_to_complex_sub2, ← of_real_matrix_real_matrix] at g1
    have s1 := bound_of_period_mul_bound base_ad_cube_mul_vec (τ := tau2 T₁) hT₁.2 (realMatrix (b' - blockMatrixAction P b')) hX hg' (by positivity) (bound_mono8 hTAux x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ hTransferCondition _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(hRelationsAtBase T hT).1]; rfl
    have s2 := norm_integerPairing_le hX (by positivity) hg hr (bound_mono8 hlMem5 hSecondExponentBound) s1
    rw [of_real_matrix_real_matrix, rat_matrix_to_complex_sub2, map_sub, integerPairing_ratCast l (blockMatrixAction P b'), hA3Lt _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have hLowerSubMemU : lowerUnit T₁ - realMatrix b₀ ∈ baseChangeSubmodule ℝ U := hv1 ▸ add_mem hu (rat_cast_mem_scalar_extension2 ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, hLowerSubMemU, ?_⟩
  have hEqZero3 := complexify_mem_rationalSpan hLowerSubMemU
  have hTranslateCondition := bracket_mem_complex_span ht.2.2.2 (p := ratMatrixToComplex3 (γ₁ * b₀ + b₁ - b₀)) (rat_cast_mem_scalar_extension2 ℂ hb') (complexify_mem_rationalSpan hu)
  rw [hMapSubRealMatrix] at hEqZero3
  obtain ⟨f, hf⟩ := g2 (fix _ hEqZero3)
  rw [cS] at a3 hTransformedSpec ⊢
  have hCastGammaSymplectic : (ratMatrixToComplex3 γ₁)ᵀ * J (Fin g) ℂ * ratMatrixToComplex3 γ₁ = J (Fin g) ℂ := by
    have := congrArg ratMatrixToComplex3 (SymplecticGroup.mem_iff'.1 hGammaSymplectic)
    rwa [rat_matrix_to_complex_mul2, rat_matrix_to_complex_mul2, show ratMatrixToComplex3 (J (Fin g) ℚ) = J (Fin g) ℂ from map_J2 (Rat.castHom ℂ)] at this
  have hCastBinaryOp : ∀ p p' : MixedShimura2.IsPowerProductForm g r ℚ, ratMatrixToComplex3 (symplecticBracket ℚ p p') = symplecticBracket ℂ (ratMatrixToComplex3 p) (ratMatrixToComplex3 p') := map_symplectic_bracket2 (Rat.castHom ℂ)
  have key : hSignSq T₁ - (ratMatrixToComplex3 c₀ + (2 : ℂ)⁻¹ • symplecticBracket ℂ (ratMatrixToComplex3 b₀) (local_rules (lowerUnit T₁))) =
      hSignSq T₀ - (ratMatrixToComplex3 c₀ + (2 : ℂ)⁻¹ • symplecticBracket ℂ (ratMatrixToComplex3 b₀) (local_rules (lowerUnit T₀))) +
      (2 : ℂ)⁻¹ • symplecticBracket ℂ (ratMatrixToComplex3 (γ₁ * b₀ + b₁ - b₀)) (local_rules (realMatrix γ₁ * (lowerUnit T₀ - realMatrix b₀))) +
      ratMatrixToComplex3 ((2 : ℚ)⁻¹ • (c₁ + symplecticBracket ℚ b₁ (γ₁ * b₀) - symplecticBracket ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [hTransformedSpec, ev, show toR γ₁ = realMatrix γ₁ from rfl]
    simp only [of_real_matrix_add, of_real_matrix_mul4, of_real_matrix_sub, of_real_matrix_real_matrix, rat_matrix_to_complex_add, rat_matrix_to_complex_sub2, rat_matrix_to_complex_mul2, rat_matrix_to_complex_smul, hCastBinaryOp, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, bracket_symplectic_invariant hCastGammaSymplectic, bracket_self3, Rat.cast_inv, Rat.cast_ofNat]
    module
  have hAddHalfMem := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ hTranslateCondition)
  rw [key] at hf ⊢
  refine add_mem hAddHalfMem (rat_cast_mem_scalar_extension2 ℂ ?_)
  by_contra hn
  obtain ⟨l, hlMem5, hSmall25, hA3Lt⟩ := (h₃ N).2 L _ hUAux hn
  have d := one_le_denom_mul_norm_pairing l _ (2 * (q * q)) (by positivity) (by
    have := (((hMappedCSupported.smul q).smul q).add ((supportedOn_altBilinear hb (hMappedGammaSupported.mul hI)).smul q)).sub2 (supportedOn_altBilinear hI ((hMappedGammaSupported.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) hSmall25
  have s2 := hTransferCondition _ (X ^ 3 * X ^ 14) (hem.2.prob l)
    (fun T hT => norm_integerPairing_le hX (by positivity) hr hr (bound_mono8 hlMem5 hThirdExponentBound) (hfb T hT).2) fun T hT => integerPairing_eq_zero_on_span hA3Lt _ (hRelationsAtBase T hT).2
  rw [hf, map_sub, map_add, integerPairing_eq_zero_on_span hA3Lt _ hAddHalfMem, integerPairing_eq_zero_on_span hA3Lt _ (Submodule.smul_mem _ _ (bracket_mem_complex_span ht.2.2.2 hEqZero3 (hMapMemComplexU f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr

end MixedShimura2.Special2.MainReduction3
