/- Reading edition
Shows that block concatenation of points respects conjugation, matrix factors, norm
bounds, polynomial growth and modular transformation laws, so modular forms on a product
domain restrict to modular forms on each factor.
-/

import P.PureShimura.P.ProductPeriodDomains
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TranscendenceData
open Matrix PureShimura2.L MvPolynomial
variable {D D' : Datum2}

theorem realOp_concat {n n' : ℕ} (x : Vec2 n ℝ) (x' : Vec2 n' ℝ) : permutationTags (hJT x x') = hJT (permutationTags x) (permutationTags x') := map_concat_comp x x' fun t : ℝ => (t : ℂ)
theorem smul_concat {n n' : ℕ} (c : ℂ) (x : Vec2 n ℂ) (x' : Vec2 n' ℂ) : c • hJT x x' = hJT (c • x) (c • x') := ((concatLinear ℂ).map_smul c (x, x')).symm
theorem inv_block_diag {n n' : ℕ} {A : SquareMatrix n ℂ} {B : SquareMatrix n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (scaledBoxBudget ℂ (A, B))⁻¹ = scaledBoxBudget ℂ (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (scaledBoxBudget ℂ))
theorem adjoint_concat (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : (prodDatum D D').complexAdjoint (hJT x x') = scaledBoxBudget ℂ (D.complexAdjoint x, D'.complexAdjoint x') :=
  (congrArg (ad (hPlaceLPos D.L D'.L) ℂ) (realOp_concat x x')).trans (ad_concat _ _)
theorem pm_concat (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : (prodDatum D D').pm (hJT x x') = scaledBoxBudget ℂ (D.pm x, D'.pm x') := by
  have e : scaledBoxBudget ℂ (D.pm x, D'.pm x') = (2 : ℂ)⁻¹ • (Complex.I • scaledBoxBudget ℂ (D.complexAdjoint x, D'.complexAdjoint x') - scaledBoxBudget ℂ (D.complexAdjoint x, D'.complexAdjoint x') ^ 2) := by
    rw [← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
  rw [e, ← adjoint_concat]; rfl
theorem combo_concat (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : (prodDatum D D').bracket2 (hJT x x') = scaledBoxBudget ℂ (D.bracket2 x, D'.bracket2 x') := by
  have e : scaledBoxBudget ℂ (D.bracket2 x, D'.bracket2 x') = -((2 : ℂ)⁻¹ • (Complex.I • scaledBoxBudget ℂ (D.complexAdjoint x, D'.complexAdjoint x') + scaledBoxBudget ℂ (D.complexAdjoint x, D'.complexAdjoint x') ^ 2)) := by
    rw [← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
  rw [e, ← adjoint_concat]; rfl
theorem e2_concat (x : Vec2 D.n ℂ) (x' : Vec2 D'.n ℂ) : (prodDatum D D').e2 (hJT x x') = scaledBoxBudget ℂ (D.e2 x, D'.e2 x') := by
  have e : scaledBoxBudget ℂ (D.e2 x, D'.e2 x') = 1 + scaledBoxBudget ℂ (ad D.L ℂ x, ad D'.L ℂ x') + (2 : ℂ)⁻¹ • scaledBoxBudget ℂ (ad D.L ℂ x, ad D'.L ℂ x') ^ 2 := by
    rw [← map_pow, ← map_smul, ← map_one (scaledBoxBudget ℂ), ← map_add, ← map_add]; rfl
  rw [e, ← ad_concat]; rfl
theorem co_concat (ch : N.BoundedFrobeniusPrime) {y x : Vec2 D.n ℝ} {y' x' : Vec2 D'.n ℝ} (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    (prodDatum D D').co (hJT y y') (hJT x x') = hJT (D.co y x) (D'.co y' x') := by
  have e : hJT (D.co y x) (D'.co y' x') = Complex.I • ((scaledBoxBudget ℂ (D.pm x, D'.pm x') * scaledBoxBudget ℂ (D.pm y, D'.pm y') +
      (1 - scaledBoxBudget ℂ (D.pm x, D'.pm x')) * (1 - scaledBoxBudget ℂ (D.pm y, D'.pm y')))⁻¹ *ᵥ (scaledBoxBudget ℂ (D.pm x, D'.pm x') *ᵥ hJT (permutationTags y) (permutationTags y'))) := by
    have i := inv_block_diag (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
    rw [← map_one (scaledBoxBudget ℂ), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
    refine Eq.trans ?_ (congrArg (fun M => Complex.I • (M *ᵥ (scaledBoxBudget ℂ (D.pm x, D'.pm x') *ᵥ hJT (permutationTags y) (permutationTags y')))) i.symm)
    rw [block_diag_mulVec_concat, block_diag_mulVec_concat, smul_concat]; rfl
  rw [e, ← pm_concat, ← pm_concat, ← realOp_concat]; rfl
theorem base_point_mem_domain (D : Datum2) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem co_base_concat (ch : N.BoundedFrobeniusPrime) {x : Vec2 D.n ℝ} {x' : Vec2 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    (prodDatum D D').co (prodDatum D D').y₀ (hJT x x') = hJT (D.co D.y₀ x) (D'.co D'.y₀ x') := co_concat ch (base_point_mem_domain D) b (base_point_mem_domain D') b'
theorem point_map_block_diag_concat (ch : N.BoundedFrobeniusPrime) {x : Vec2 D.n ℝ} {x' : Vec2 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : SquareMatrix D.n ℂ) (g' : SquareMatrix D'.n ℂ) :
    (prodDatum D D').idx5 (scaledBoxBudget ℂ (g, g')) (hJT x x') = D.idx5 g x * D'.idx5 g' x' := by
  have e : D.idx5 g x * D'.idx5 g' x' = (scaledBoxBudget ℂ (D.bracket2 D.y₀, D'.bracket2 D'.y₀) * scaledBoxBudget ℂ (g, g') * scaledBoxBudget ℂ (D.e2 (D.co D.y₀ x), D'.e2 (D'.co D'.y₀ x')) *
      scaledBoxBudget ℂ (D.bracket2 D.y₀, D'.bracket2 D'.y₀) + (1 - scaledBoxBudget ℂ (D.bracket2 D.y₀, D'.bracket2 D'.y₀))).det := by
    rw [← map_one (scaledBoxBudget ℂ), ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, det_block_diag]; rfl
  rw [e, ← combo_concat, ← e2_concat, ← co_base_concat ch b b']; rfl
theorem one_add_norm_concat_le {n n' : ℕ} (x : Vec2 n ℝ) (x' : Vec2 n' ℝ) : 1 + ‖hJT x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖hJT x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := (hIdem4 n n').surjective i
    · rw [concat_apply_equiv]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [concat_apply_equiv]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem differentiable_concat {n n' : ℕ} : Differentiable ℂ fun p : Vec2 n ℂ × Vec2 n' ℂ => hJT p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (concatLinear ℂ (n := n) (n' := n'))).differentiable
theorem tagCoordMap {f : Vec2 (D.n + D'.n) ℝ → ℂ} {C : ℝ} {k : ℕ} (h : ∀ y ∈ (prodDatum D D').X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    {x : Vec2 D.n ℝ} {x' : Vec2 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) : ‖f (hJT x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (h _ ((concat_mem_domain_iff x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (one_add_norm_concat_le x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
theorem growth_restrict_left_slice (ch : N.BoundedFrobeniusPrime) {f : Vec2 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (prodDatum D D').polynomialGrowthFunctions) {x' : Vec2 D'.n ℝ} (b' : x' ∈ D'.X) :
    (fun x => f (hJT x x')) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => hJT ξ (D'.co D'.y₀ x'), d.comp (differentiable_concat.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (e _ ((concat_mem_domain_iff x x').2 ⟨b, b'⟩)).trans (congrArg φ (co_base_concat ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (tagCoordMap c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨hJT x x', (concat_mem_domain_iff x x').2 ⟨b, b'⟩, co_base_concat ch b b'⟩
theorem growth_restrict_right_slice (ch : N.BoundedFrobeniusPrime) {f : Vec2 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (prodDatum D D').polynomialGrowthFunctions) {x : Vec2 D.n ℝ} (b : x ∈ D.X) :
    (fun x' => f (hJT x x')) ∈ D'.polynomialGrowthFunctions := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => hJT (D.co D.y₀ x) ξ, d.comp (differentiable_concat.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (e _ ((concat_mem_domain_iff x x').2 ⟨b, b'⟩)).trans (congrArg φ (co_base_concat ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (tagCoordMap c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨hJT x x', (concat_mem_domain_iff x x').2 ⟨b, b'⟩, co_base_concat ch b b'⟩
theorem modular_transform_product (ch : N.BoundedFrobeniusPrime) (lv : F.CanonicalHeights2) {M k : ℕ} (h3 : 3 ∣ M) {f : Vec2 (D.n + D'.n) ℝ → ℂ} (h : (prodDatum D D').IsAutomorphicForm M k f)
    {γ δ} (g : γ ∈ D.level2 M) (g' : δ ∈ D'.level2 M) {x : Vec2 D.n ℝ} {x' : Vec2 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (hJT (act2 γ x) (act2 δ x')) = (D.idx5 (hgZero2 ℂ γ) x * D'.idx5 (hgZero2 ℂ δ) x') ^ k * f (hJT x x') := by
  rw [← action_pair_concat, ← point_map_block_diag_concat ch b b', ← pair_map_intCast]
  exact h.2 _ ((mem_congruence_product_iff lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((concat_mem_domain_iff x x').2 ⟨b, b'⟩)
theorem homogeneous_left_slice (ch : N.BoundedFrobeniusPrime) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) {M k : ℕ} (h3 : 3 ∣ M) {f : Vec2 (D.n + D'.n) ℝ → ℂ}
    (h : (prodDatum D D').IsAutomorphicForm M k f) {x' : Vec2 D'.n ℝ} (b' : x' ∈ D'.X) : D.IsAutomorphicForm M k fun x => f (hJT x x') :=
  ⟨growth_restrict_left_slice ch h.1 b', fun γ g x b => by
    have := modular_transform_product ch lv h3 h g (one_mem _) b b'
    rwa [PrimeFiltrationFamily.arithmeticAction_one_apply, cast_integral_matrix_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn b', mul_one] at this⟩
theorem homogeneous_right_slice (ch : N.BoundedFrobeniusPrime) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) {M k : ℕ} (h3 : 3 ∣ M) {f : Vec2 (D.n + D'.n) ℝ → ℂ}
    (h : (prodDatum D D').IsAutomorphicForm M k f) {x : Vec2 D.n ℝ} (b : x ∈ D.X) : D'.IsAutomorphicForm M k fun x' => f (hJT x x') :=
  ⟨growth_restrict_right_slice ch h.1 b, fun γ g x' b' => by
    have := modular_transform_product ch lv h3 h (one_mem _) g b b'
    rwa [PrimeFiltrationFamily.arithmeticAction_one_apply, cast_integral_matrix_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn b, one_mul] at this⟩

end PureShimura2.TranscendenceData
