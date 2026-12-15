/- Reading edition
Constructs polynomial matrices giving frames at prescribed points and decomposes domain
points into automorphism translates and bounded imaginary shifts while transporting
frames.
-/

import P.Shimura.C.ComplexRepresentationsAndFrameTransport

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.PeriodFrames
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedDatum
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic periodGraphQuotient periodGraphInclusion)
open MixedShimura2 (toSubmodule2 scaledBoxBudget IsPowerProductForm ReducedFourVertexData LieBlockAlgebraStatement JacobiGroupLiftStatement MixedCoordinateStatement ComplexStructureEquivariance e3 local_rules)
variable {n g r k : ℕ} {D : ActionCompatibilityData n} {μ₀ μ x y s s' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)

section
variable (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D)
include idealUnit h₀
theorem exists_invertible_frame_change {F F' : Frame2 D μ₀} (f : IsAdaptedFrame2 D μ₀ μ F) (f' : IsAdaptedFrame2 D μ₀ μ F') :
    ∃ u : SquareMatrix (complexDimension2 D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u := by
  have k : ∀ {F F' : Frame2 D μ₀}, IsAdaptedFrame2 D μ₀ μ F → IsAdaptedFrame2 D μ₀ μ F' → ∃ (R : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) ℂ) (u : SquareMatrix (complexDimension2 D μ₀) ℂ),
      (of F)ᵀ * R = 1 ∧ of F' = of F * u := fun {F F'} f f' => by
    obtain ⟨R, a⟩ := exists_right_inverse_of_full_row_rank (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)
    refine ⟨R, ((of F')ᵀ * R)ᵀ, a, transpose_injective (matrix_ext_of_mul_vec fun x => ?_)⟩
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, frame_kernel_iff_mem_ad_range idealUnit h₀ f',
      ← frame_kernel_iff_mem_ad_range idealUnit h₀ f, mulVec_sub, mulVec_mulVec ((of F)ᵀ *ᵥ x), a, one_mulVec, sub_self]
  obtain ⟨R, u, a, b⟩ := k f f'
  obtain ⟨-, u', -, b'⟩ := k f' f
  replace a := congrArg transpose a
  rw [transpose_mul, transpose_transpose, transpose_one] at a
  exact ⟨u, (isUnit_det_of_right_inverse (B := u') (by
    rw [← one_mul u, ← a, Matrix.mul_assoc Rᵀ, ← b, Matrix.mul_assoc, ← b'])).ne_zero, b⟩
theorem exists_frame_of_mem_domain (h : μ ∈ hermitianDomain2 D μ₀) : ∃ F, IsAdaptedFrame2 D μ₀ μ F := by
  have : Module.finrank ℂ (LinearMap.ker (ad D.L ℂ μ + 1)ᵀ.mulVecLin) = complexDimension2 D μ₀ := by
    have a := (ad D.L ℂ μ + 1)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have b := growthRate idealUnit h₀ h
    rw [← rank_transpose] at b
    rw [Module.finrank_fin_fun] at a
    unfold rank at b
    omega
  let b := Module.finBasisOfFinrankEq ℂ _ this
  refine ⟨fun i j => (b j).1 i, h, Matrix.ext fun i j => eq_neg_of_add_eq_zero_left ?_, (rank_transpose _).symm.trans
    ((LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _))⟩
  have : ∀ z, (ad D.L ℂ μ + 1)ᵀ *ᵥ z = 0 → (ad D.L ℂ μ)ᵀ *ᵥ z + z = 0 := fun z a => by
    rwa [transpose_add, transpose_one, add_mulVec, one_mulVec] at a
  exact congrFun (this _ (b j).2) i
theorem exists_polynomial_frame_at_point (hwLe : ComplexStructureEquivariance) (hc : Lie.Comparison2) (height_condition_of_subgroup_vanishing : HasLocalProductExpansion.LocalStructureStatement) (h : μ ∈ hermitianDomain2 D μ₀) :
    ∃ L : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) (MvPolynomial (MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n) ℂ),
      IsAdaptedFrame2 D μ₀ μ (L.map (MvPolynomial.eval (lexKey (e.σ μ))) :) ∧ ∀ ν ∈ hermitianDomain2 D μ₀,
        (ad D.L ℂ ν)ᵀ * L.map (MvPolynomial.eval (lexKey (e.σ ν))) = -L.map (MvPolynomial.eval (lexKey (e.σ ν))) := by
  obtain ⟨B₀, _, _, _, -, -, -, fr⟩ := height_condition_of_subgroup_vanishing B.D
  obtain ⟨F, f⟩ := exists_frame_of_mem_domain idealUnit h₀ h
  let T := fun c : MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ => (of fun i j => c (.inl (i, j)) : CoordinateFamily (g + r))
  let N := fun c : MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ => fromRows ((B.D.e2 (c ∘ .inr) * of B₀)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α)
    (of fun (p : MixedShimura2.EuclideanPlane (g + r)) a => Y e (T c) (Pi.single a 1) p.1 p.2)
  have ap : ∀ ν x, N (lexKey (e.σ ν)) *ᵥ x = Sum.elim (((HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ ν).2)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α) *ᵥ x)
      fun p => Y e (e.σ ν).1 x p.1 p.2 := fun ν x => (fromRows_mulVec _ _ _).trans (congrArg _ (funext fun p => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _))
  have n0 : ∀ ν ∈ hermitianDomain2 D μ₀, N (lexKey (e.σ ν)) * (ad D.L ℂ ν + 1) = 0 := fun ν m => matrix_ext_of_mul_vec fun z => by
    have : (HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ ν).2)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α * (ad D.L ℂ ν + 1) = 0 := killing_frame_annihilates_ad_add_one e m (fr _ (sigma_complex_coordinates e m).2.1).1
    rw [← mulVec_mulVec, ap, mulVec_mulVec, this, tangent_map_kills_ad_add_one e hwLe m]
    ext (i | i) <;> simp
  obtain ⟨k, hk⟩ := exists_linear_factor_of_ker_le2 (toLin' (of F)ᵀ) (toLin' (N (lexKey (e.σ μ)))) fun x z => by
    obtain ⟨x', w, a, rfl⟩ := split e hwLe h x
    rw [toLin'_apply, mulVec_add, mulVec_mulVec, n0 μ h, zero_mulVec, add_zero, ap] at z
    rw [eq_zero_of_rho_alpha_zero e (rho_zero_of_tangent_kernel e hwLe h a (Matrix.ext fun i j => congrFun z (.inr (i, j))))
      (alpha_zero_of_killing_frame_kernel e h (fr _ (sigma_complex_coordinates e h).2.1).1 hc a (funext fun i => congrFun z (.inl i))), zero_add]
    exact (frame_kernel_iff_mem_ad_range idealUnit h₀ f).2 ⟨w, rfl⟩
  have pa : BoundedEntries fun c : MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ => ad B.D.L ℂ (c ∘ .inr) :=
    (BoundedEntries.ratio_scalar_descends (adLinear B.D.L ℂ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)).congr fun c => (ad_eq_ad_linear _).symm
  have hE2Analytic : BoundedEntries fun c : MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n → ℂ => B.D.e2 (c ∘ .inr) :=
    (((BoundedEntries.k 1).add pa).add ((BoundedEntries.k ((2 : ℂ)⁻¹ • 1)).mul (pa.mul pa))).congr fun c => by rw [Datum2.e2, smul_one_mul, pow_two]
  have hFstAnalytic : BoundedEntries fun c => periodGraphQuotient (T c) := .partitionEntropy (by
    rintro i (j | j)
    exacts [⟨.C ((1 : CoordinateFamily _) i j), fun _ => MvPolynomial.eval_C _⟩, ⟨-.X (.inl (i, j)), fun _ => by simp [periodGraphQuotient, T]⟩])
  have hSndAnalytic : BoundedEntries fun c => periodGraphInclusion (T c) := .partitionEntropy (by
    rintro (i | i) j
    exacts [⟨.X (.inl (i, j)), fun _ => MvPolynomial.eval_X _⟩, ⟨.C ((1 : CoordinateFamily _) i j), fun _ => MvPolynomial.eval_C _⟩])
  have hNAnalytic : BoundedEntries N := .partitionEntropy (by
    rintro (i | p) a
    exacts [(((hE2Analytic.mul (.k (of B₀))).translateWitt.mul (.k (killingMatrix2 B.D.L ℂ))).mul (.k (hqMem3 ℂ e.α))).entry_polynomial i a,
      ((hFstAnalytic.mul (.k (complexRho e (Pi.single a 1)))).mul hSndAnalytic).entry_polynomial p.1 p.2])
  obtain ⟨L, hL⟩ := ((BoundedEntries.k (LinearMap.toMatrix' k)).mul hNAnalytic).translateWitt
  refine ⟨L, ?_, fun ν m => ?_⟩
  · have : (of F)ᵀ = LinearMap.toMatrix' k * N (lexKey (e.σ μ)) := matrix_ext_of_mul_vec fun x => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact hk x
    rw [hL]; beta_reduce; rw [← this]; exact f
  · have := n0 ν m
    rw [Matrix.mul_add, Matrix.mul_one, add_eq_zero_iff_eq_neg] at this
    rw [hL, ← transpose_mul, Matrix.mul_assoc, this, Matrix.mul_neg, transpose_neg]
end
theorem exists_norm_le_sum_abs_entries {a b E : Type} [Fintype a] [Fintype b] [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : Matrix a b ℂ →ₗ[ℂ] E) :
    ∃ K, 0 ≤ K ∧ ∀ m : Matrix a b ℝ, ‖Λ (local_rules m)‖ ≤ K * ∑ i, ∑ j, |m i j| := by
  classical
  refine ⟨∑ p : a × b, ‖Λ (single p.1 p.2 1)‖, by positivity, fun m => ?_⟩
  rw [matrix_eq_sum_single (local_rules m), map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← mul_one (local_rules m i j), ← smul_eq_mul, ← smul_single, map_smul, norm_smul, mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun p : a × b => ‖Λ (single p.1 p.2 1)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (i, j))) (norm_real _).le (norm_nonneg _) (by positivity)
theorem real_imag_mem_grade (h : s ∈ G D ℂ k) : re ∘ s ∈ G D ℝ k ∧ im ∘ s ∈ G D ℝ k := by
  rw [mem_grade_iff2, ← mapMatrix_grading ofRealHom] at h
  refine ⟨mem_grade_iff2.2 (funext fun i => ?_), mem_grade_iff2.2 (funext fun i => ?_)⟩
  · simpa [mulVec, dotProduct] using congrArg re (congrFun h i)
  · simpa [mulVec, dotProduct] using congrArg im (congrFun h i)
theorem hFixC {a : SquareMatrix n ℝ} (h : IsAut2 D μ₀ a) (m : s ∈ G D ℂ 2) : a.map ofReal *ᵥ s = s := by
  rw [eq_re_add_I_smul_im s, mulVec_add, mulVec_smul, ← complexify_mulVec2, ← complexify_mulVec2, h.2.2.1 _ (real_imag_mem_grade m).1, h.2.2.1 _ (real_imag_mem_grade m).2]
theorem ofReal_one_add_ad (t : Vec2 n ℝ) : (1 + ad D.L ℝ t).map ofReal = 1 + ad D.L ℂ (permutationTags t) := by
  rw [Matrix.map_add _ ofReal_add, Matrix.map_one _ ofReal_zero ofReal_one, ad_complexify]
theorem isAut_one_add_ad_grade_two (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D) {t : Vec2 n ℝ} (m : t ∈ G D ℝ 2) : IsAut2 D μ₀ (1 + ad D.L ℝ t) := by
  have c : permutationTags t ∈ G D ℂ 2 := map_mem_grade ofRealHom m
  refine ⟨(isUnit_det_of_right_inverse (one_add_ad_preserves_bracket m).2).ne_zero, (one_add_ad_preserves_bracket m).1, fun s q => by
    rw [add_mulVec, one_mulVec, ad_grade_two_two_eq_zero m q, add_zero], ?_⟩
  rw [ofReal_one_add_ad]
  exact (Set.image_subset_iff.2 fun μ q => ((idealUnit n D μ₀ h₀).2.1 μ q).1 _ c).antisymm fun μ q =>
    ⟨_, ((idealUnit n D μ₀ h₀).2.1 μ q).1 _ (neg_mem c), (mulVec_mulVec _ _ _).trans (by rw [(one_add_ad_preserves_bracket c).2, one_mulVec])⟩
theorem star_ofReal_vector {m : ℕ} (t : Vec2 m ℝ) : star (permutationTags t) = permutationTags t := funext fun _ => conj_ofReal _
section
variable (hBase56 : LieBlockAlgebraStatement) (hwLe : ComplexStructureEquivariance) (l1 : Siegel2.coefficientNorm2)
include hBase56 hwLe l1
theorem traceOrthogonalCenter (h : μ ∈ hermitianDomain2 D μ₀) : complexRho e (ad D.L ℂ μ *ᵥ star μ) = toSubmodule2 0 0 0 ((2 * I) • local_rules ((MixedShimura2.hSignSq (e.σ μ).1).map im)) ∧
    ad D.L ℂ μ *ᵥ star μ ∈ G D ℂ 2 := by
  have a : hqMem3 ℂ e.α *ᵥ ad D.L ℂ μ *ᵥ star μ = 0 := by
    rw [alpha_preserves_lie_bracket, show hqMem3 ℂ e.α *ᵥ star μ = star (hqMem3 ℂ e.α *ᵥ μ) by ext; simp [hqMem3, mulVec, dotProduct], (sigma_complex_coordinates e h).2.2.1, star_smul,
      star_ofReal_vector, ad_smul, smul_mulVec, mulVec_smul, ad_mulVec_self, smul_zero, smul_zero]
  refine (and_iff_left_of_imp fun b => inj e ((complex_rho_weight_action e hBase56 exists_representation_and_projection b).trans ?_) ?_).2 ?_
  · rw [map_smul, b, smul_block_matrix _ _ _ _ hBase56]; simp
  · rw [W, alpha_preserves_lie_bracket, mulVec_smul, a, mulVec_zero, smul_zero]
  have c : -(2 * I) • complexRho e (star μ) = (MixedShimura2.inducedMap (e.σ μ).1).map (starRingEnd ℂ) := by
    rw [(sigma_complex_coordinates e h).2.2.2]; ext; simp [complexRho, Fintype.linearCombination_apply, Matrix.sum_apply, MixedShimura2.toC, map_ofNat]
  refine smul_right_injective _ two_mul_I_ne_zero (smul_right_injective _ (neg_ne_zero.2 two_mul_I_ne_zero) ?_)
  have p := sigma_period_block_condition e l1 h
  have q := (hwLe g r _ (sigma_complex_coordinates e h).1).2.2.1
  beta_reduce
  rw [← graph_commutator_eq_scaled_ad e h, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, c, smul_block_matrix _ _ _ _ hBase56, smul_block_matrix _ _ _ _ hBase56]
  generalize (e.σ μ).1 = T at *
  have q' : (MixedShimura2.inducedMap T).map (starRingEnd ℂ) = toSubmodule2 (-I) (local_rules (Siegel2.hcLe2 (MixedShimura2.tau2 T))) (-I • local_rules (MixedShimura2.lowerUnit T) - local_rules (Siegel2.hcLe2 (MixedShimura2.tau2 T) * MixedShimura2.lowerUnit T))
      (-(2 * I) • (MixedShimura2.hSignSq T - (2 * I) • local_rules ((MixedShimura2.hSignSq T).map im)) - (2 : ℂ)⁻¹ • local_rules (scaledBoxBudget (MixedShimura2.lowerUnit T) (Siegel2.hcLe2 (MixedShimura2.tau2 T) * MixedShimura2.lowerUnit T))) := by
    rw [q, map_blockMatrix, conj_I]
    congr 1 <;> ext i j <;> simp [local_rules, map_ofNat]
    linear_combination (norm := (push_cast; ring1)) -sub_conj (MixedShimura2.hSignSq T i j)
  rw [q', q, ((hBase56 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p, show local_rules (scaledBoxBudget _ _) = scaledBoxBudget (local_rules _) (local_rules _) from map_symplectic_bracket ofRealHom _ _,
    show local_rules (Siegel2.hcLe2 (MixedShimura2.tau2 T) * MixedShimura2.lowerUnit T) = local_rules _ * local_rules _ from ofReal_matrix_mul _ _]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
  · simp only [scaledBoxBudget, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]; module
theorem period_decomposition_with_frames (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D) : ∃ (l : MatrixFamily (g + r) ℂ × Vec2 B.D.n ℂ →ₗ[ℂ] Vec2 n ℂ) (C : ℝ), ∀ μ ∈ hermitianDomain2 D μ₀,
    μ = l (MixedShimura2.inducedMap (e.σ μ).1, permutationTags (e.σ μ).2) ∧ ∃ a t, IsAut2 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • permutationTags t ∧
      ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(MixedShimura2.hSignSq (e.σ μ).1 i j).im|) ∧ ∀ F, IsAdaptedFrame2 D μ₀ μ₀ F → IsAdaptedFrame2 D μ₀ (a.map ofReal *ᵥ μ₀)
        ((a⁻¹.map ofReal)ᵀ * of F :) ∧ IsAdaptedFrame2 D μ₀ μ ((1 + ad D.L ℂ (-(I • permutationTags t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :) := by
  obtain ⟨l, hl⟩ := (LinearMap.prod ((2 * I) • complexRho e) (I • (hqMem3 ℂ e.α).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x z => eq_zero_of_rho_alpha_zero e ((smul_eq_zero.1 (congrArg Prod.fst z)).resolve_left two_mul_I_ne_zero)
      ((smul_eq_zero.1 (congrArg Prod.snd z)).resolve_left I_ne_zero))
  replace hl : ∀ x, l ((2 * I) • complexRho e x, I • hqMem3 ℂ e.α *ᵥ x) = x := LinearMap.congr_fun hl
  let E : ReducedFourVertexData r ℂ →ₗ[ℂ] MatrixFamily (g + r) ℂ :=
    { toFun S := toSubmodule2 0 0 0 ((2 * I) • S)
      map_add' _ _ := by simp [lie_block_add _ _ _ _ hBase56]
      map_smul' t _ := by simp [smul_block_matrix _ _ _ _ hBase56, smul_comm t] }
  let Λ := l ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ E
  obtain ⟨K, K0, hK⟩ := exists_norm_le_sum_abs_entries Λ
  have m₀ : μ₀ ∈ hermitianDomain2 D μ₀ := mem_connectedComponentIn h₀
  have nu : ∀ ν ∈ hermitianDomain2 D μ₀, ∀ s ∈ G D ℂ 2, (1 + ad D.L ℂ s) *ᵥ ν = ν + s := fun ν m s q => by
    rw [add_mulVec, one_mulVec, ad_mul_vec_antisymm, ad_period_on_grade_two e hwLe m hBase56 l1 q, neg_neg]
  refine ⟨l, K + ‖Λ (local_rules ((MixedShimura2.hSignSq (e.σ μ₀).1).map im))‖, fun μ h => ⟨?_, ?_⟩⟩
  · rw [(sigma_complex_coordinates e h).2.2.2, ((e.pt μ _).1 ⟨h, rfl⟩).2.1]; exact (hl μ).symm
  obtain ⟨a, t, p, q, o⟩ : ∃ a t, IsAut2 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • permutationTags t := by
    obtain ⟨a, s, p, q, o⟩ := ((idealUnit n D μ₀ h₀).2.1 μ h).2.1
    refine ⟨_, _, ((idealUnit n D μ₀ h₀).1 _ _ (isAut_one_add_ad_grade_two idealUnit h₀ (real_imag_mem_grade q).1) p).1, (real_imag_mem_grade q).2, ?_⟩
    rw [ofReal_matrix_mul, ofReal_one_add_ad, ← mulVec_mulVec, nu _ (p.2.2.2.subset ⟨_, m₀, rfl⟩) (permutationTags _) (map_mem_grade ofRealHom (real_imag_mem_grade q).1), add_assoc, ← eq_re_add_I_smul_im, o,
      ← mulVec_mulVec, nu _ m₀ _ q, mulVec_add, hFixC p q]
  have m : a.map ofReal *ᵥ μ₀ ∈ hermitianDomain2 D μ₀ := p.2.2.2.subset ⟨_, m₀, rfl⟩
  have c : permutationTags t ∈ G D ℂ 2 := map_mem_grade ofRealHom q
  refine ⟨a, t, p, q, o, ?_, fun F f => ⟨transport_frame_by_inverse_transpose (complexification_of_aut p) f m, ?_⟩⟩
  swap
  · rw [← nu _ m _ (Submodule.smul_mem _ I c)] at o
    subst o
    exact transport_frame_by_inverse_transpose (one_add_ad_preserves_bracket (Submodule.smul_mem _ I c)) (transport_frame_by_inverse_transpose (complexification_of_aut p) f m) h
  have z : (2 * I) • permutationTags t = ad D.L ℂ μ *ᵥ star μ - ad D.L ℂ μ₀ *ᵥ star μ₀ := by
    have b := ad_period_on_grade_two e hwLe m hBase56 l1 c
    rw [← hFixC p (traceOrthogonalCenter e hBase56 hwLe l1 m₀).2, (complexification_of_aut p).1.monoElt, show a.map ofReal *ᵥ star μ₀ = star (a.map ofReal *ᵥ μ₀) by
      ext; simp [mulVec, dotProduct], o]
    generalize a.map ofReal *ᵥ μ₀ = ν at b ⊢
    have b' : ad D.L ℂ (permutationTags t) *ᵥ star ν = permutationTags t := by
      rw [show ad D.L ℂ (permutationTags t) *ᵥ star ν = star (ad D.L ℂ (permutationTags t) *ᵥ ν) by rw [ad_complexify]; ext; simp [mulVec, dotProduct], ad_mul_vec_antisymm, b,
        neg_neg, star_ofReal_vector]
    simp only [star_add, star_smul, star_ofReal_vector, ad_add, ad_smul, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, b, b', ad_mulVec_self,
      star_def, conj_I]
    module
  have w : permutationTags t = Λ (local_rules ((MixedShimura2.hSignSq (e.σ μ).1).map im)) - Λ (local_rules ((MixedShimura2.hSignSq (e.σ μ₀).1).map im)) := by
    rw [← hl (permutationTags t), alpha_vanishes_on_positive_grade e c, smul_zero, ← map_smul, z, map_sub, (traceOrthogonalCenter e hBase56 hwLe l1 h).1, (traceOrthogonalCenter e hBase56 hwLe l1 m₀).1, ← map_sub]
    exact congrArg (fun X => l (X, 0)) (map_sub E _ _).symm
  have b : ‖t‖ ≤ ‖permutationTags t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_real _).ge.trans (norm_le_pi_norm (permutationTags t) i)
  have hKBound := hK ((MixedShimura2.hSignSq (e.σ μ).1).map im)
  have hImSumNonneg : 0 ≤ ∑ i, ∑ j, |(MixedShimura2.hSignSq (e.σ μ).1 i j).im| := by positivity
  simp only [map_apply] at hKBound
  rw [w] at b
  nlinarith [b.trans (norm_sub_le _ _), mul_nonneg (norm_nonneg (Λ (local_rules ((MixedShimura2.hSignSq (e.σ μ₀).1).map im)))) hImSumNonneg]
end
end MixedShimura3.PeriodFrames
