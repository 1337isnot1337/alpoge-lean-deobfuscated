/- Reading edition
Shows that growth-bounded functions on a product domain are stable under polynomials,
pullbacks and slices, and that fixing one coordinate of a product modular form yields
homogeneous forms on each factor.
-/

import P.PureShimura.P.ProductDatumBlockConstructions
import P.PureShimura.B.BihomogeneousSeparatedExpansion

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.isChartPlace
open Matrix PureShimura2.L MvPolynomial
open Siegel2.F (coordForm)
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : IsProductDatum e) (ch : N.BoundedFrobeniusPrime) {f : Vec2 E.n ℝ → ℂ}
  {x : Vec2 D.n ℝ} {x' : Vec2 D'.n ℝ}

theorem product_theta_concat_apply {κ κ' : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (θ' : Vec2 D'.n ℝ → κ' → ℂ) (p : κ × κ') :
    stateAt e θ θ' (hJT e x x') p = θ x p.1 * θ' x' p.2 := by rw [stateAt, concat_left_part, concat_right_part]
theorem mem_growth_of_poly_eval {κ : Type} {s : Vec2 E.n ℝ → κ → ℂ} (m : ∀ i, (fun z => s z i) ∈ E.polynomialGrowthFunctions) (P : MvPolynomial κ ℂ) :
    (fun z => eval (s z) P) ∈ E.polynomialGrowthFunctions := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact (EntrywiseAnalyticAt.P.relMatrix E).algebraMap_mem a
  | add p q a b => simp only [map_add]; exact (EntrywiseAnalyticAt.P.relMatrix E).add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact (EntrywiseAnalyticAt.P.relMatrix E).mul_mem a (m i)
theorem pull {F : Datum2} (j : Fin F.n → Fin E.n) (k : ∀ z ∈ E.X, (fun i => z (j i)) ∈ F.X ∧
    F.co F.y₀ (fun i => z (j i)) = fun i => E.co E.y₀ z (j i)) {g : Vec2 F.n ℝ → ℂ} (m : g ∈ F.polynomialGrowthFunctions) :
    (fun z : Vec2 E.n ℝ => g fun i => z (j i)) ∈ E.polynomialGrowthFunctions := by
  obtain ⟨⟨φ, d, q⟩, C, w, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ i => ξ (j i), d.comp (differentiable_pi.2 fun i => differentiable_apply (j i)).differentiableOn ?_,
    fun z b => (q _ (k z b).1).trans (congrArg φ (k z b).2)⟩, |C|, w, fun z b => (c _ (k z b).1).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (add_le_add le_rfl
        ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z (j i))) w)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) w) (abs_nonneg C))⟩
  rintro _ ⟨z, b, rfl⟩
  exact ⟨_, (k z b).1, (k z b).2⟩
include h
theorem tagCoordMap {C : ℝ} {k : ℕ} (c : ∀ y ∈ E.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    ‖f (hJT e x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (c _ ((concat_mem_domain_iff h x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (one_add_norm_concat_le x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
include ch
theorem growth_pullback_left {g : Vec2 D.n ℝ → ℂ} (m : g ∈ D.polynomialGrowthFunctions) : (fun z : Vec2 E.n ℝ => g fun i => z (e (.inl i))) ∈ E.polynomialGrowthFunctions :=
  pull (fun i => e (.inl i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := exists_concat_eq e z
    have := (concat_mem_domain_iff h u v).1 b
    rw [co_base_concat h ch this.1 this.2, concat_left_part, concat_left_part]
    exact ⟨this.1, rfl⟩) m
theorem growth_pullback_right {g : Vec2 D'.n ℝ → ℂ} (m : g ∈ D'.polynomialGrowthFunctions) : (fun z : Vec2 E.n ℝ => g fun i => z (e (.inr i))) ∈ E.polynomialGrowthFunctions :=
  pull (fun i => e (.inr i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := exists_concat_eq e z
    have := (concat_mem_domain_iff h u v).1 b
    rw [co_base_concat h ch this.1 this.2, concat_right_part, concat_right_part]
    exact ⟨this.2, rfl⟩) m
theorem growth_restrict_left_slice (m : f ∈ E.polynomialGrowthFunctions) (b' : x' ∈ D'.X) : (fun x => f (hJT e x x')) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => hJT e ξ (D'.co D'.y₀ x'), d.comp (differentiable_concat.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (q _ ((concat_mem_domain_iff h x x').2 ⟨b, b'⟩)).trans (congrArg φ (co_base_concat h ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (tagCoordMap h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨hJT e x x', (concat_mem_domain_iff h x x').2 ⟨b, b'⟩, co_base_concat h ch b b'⟩
theorem growth_restrict_right_slice (m : f ∈ E.polynomialGrowthFunctions) (b : x ∈ D.X) : (fun x' => f (hJT e x x')) ∈ D'.polynomialGrowthFunctions := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => hJT e (D.co D.y₀ x) ξ, d.comp (differentiable_concat.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (q _ ((concat_mem_domain_iff h x x').2 ⟨b, b'⟩)).trans (congrArg φ (co_base_concat h ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (tagCoordMap h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨hJT e x x', (concat_mem_domain_iff h x x').2 ⟨b, b'⟩, co_base_concat h ch b b'⟩
variable (lv : F.CanonicalHeights2) {M k : ℕ} (h3 : 3 ∣ M) (m : E.IsAutomorphicForm M k f)
include lv h3 m
theorem modular_transform_product {γ δ} (g : γ ∈ D.level2 M) (g' : δ ∈ D'.level2 M) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (hJT e (act2 γ x) (act2 δ x')) = (D.idx5 (hgZero2 ℂ γ) x * D'.idx5 (hgZero2 ℂ δ) x') ^ k * f (hJT e x x') := by
  rw [← action_pair_concat, ← point_map_block_diag_concat h ch b b', ← pair_map_intCast]
  exact m.2 _ ((mem_congruence_product_iff h lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((concat_mem_domain_iff h x x').2 ⟨b, b'⟩)
theorem homogeneous_left_slice (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (b' : x' ∈ D'.X) : D.IsAutomorphicForm M k fun x => f (hJT e x x') :=
  ⟨growth_restrict_left_slice h ch m.1 b', fun γ g x b => by
    have := modular_transform_product h ch lv h3 m g (one_mem _) b b'
    rwa [PrimeFiltrationFamily.arithmeticAction_one_apply, cast_integral_matrix_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn b', mul_one] at this⟩
theorem homogeneous_right_slice (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (b : x ∈ D.X) : D'.IsAutomorphicForm M k fun x' => f (hJT e x x') :=
  ⟨growth_restrict_right_slice h ch m.1 b, fun γ g x' b' => by
    have := modular_transform_product h ch lv h3 m (one_mem _) g b b'
    rwa [PrimeFiltrationFamily.arithmeticAction_one_apply, cast_integral_matrix_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn b, one_mul] at this⟩
omit h ch lv h3 m

theorem product_theta_base_assembly (ch : N.BoundedFrobeniusPrime) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) : ProductClosedSetsViaThetaProducts := by
  intro D D' E e h M κ κ' _ _ θ 𝒯 θ' hTheta m0 hMem B B' W
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 hMem
    obtain ⟨T, hT, rfl⟩ := (hPrimeCase E M _ Θ 𝒮 m0 hMem A W).2 cl
    obtain ⟨k, hKBound, hKSmul⟩ := B.full
    obtain ⟨k', hkFull, hkSpec⟩ := B'.full
    obtain ⟨l, -, hlSpec⟩ := A.full
    have key : ∀ F ∈ T, ∀ p : κ × κ', ∃ G ∈ coordForm (stateAt e θ θ'), ∀ x ∈ D.X, ∀ x' ∈ D'.X, (F (hJT e x x') = 0 → G (hJT e x x') = 0) ∧
        (θ x p.1 ≠ 0 → θ' x' p.2 ≠ 0 → G (hJT e x x') = 0 → F (hJT e x x') = 0) := fun F hF p => by
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have coordForm : E.IsAutomorphicForm M (l * (j * (k * k'))) fun u => eval (Θ u) (P ^ (k * k')) := (hlSpec _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩
      have f1 := coordForm
      have f2 := coordForm
      rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
      rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
      obtain ⟨N, Q, R, ho, q⟩ := TranscendenceData.exists_finite_expansion D.X D'.X θ θ' (fun p q => eval (Θ (hJT e p q)) (P ^ (k * k'))) (l * j * k') (l * j * k)
        (fun q hq => (hKSmul _ _).1 (homogeneous_left_slice h ch lv hMem f1 cn hq))
        fun p hp => (hkSpec _ _).1 (homogeneous_right_slice h ch lv hMem f2 cn hp)
      refine ⟨_, ⟨l * j * k' + l * j * k, ∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i),
        IsHomogeneous.sum _ _ _ fun i _ => (ho i).1.rename_isHomogeneous.mul (ho i).2.rename_isHomogeneous,
        fun _ => trivial, rfl⟩, fun x b x' b' => ?_⟩
      have : eval (stateAt e θ θ' (hJT e x x')) (∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i)) =
          θ' x' p.2 ^ (l * j * k') * θ x p.1 ^ (l * j * k) * eval (Θ (hJT e x x')) P ^ (k * k') := by
        rw [← map_pow, show eval (Θ (hJT e x x')) (P ^ (k * k')) = _ from q x b x' b', map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_rename, eval_rename, show (stateAt e θ θ' (hJT e x x') ∘ fun a => (a, p.2)) = θ' x' p.2 • θ x from
          funext fun a => (product_theta_concat_apply θ θ' _).trans (mul_comm _ _), show (stateAt e θ θ' (hJT e x x') ∘ fun a => (p.1, a)) = θ x p.1 • θ' x' from
          funext fun a => product_theta_concat_apply θ θ' _, TranscendenceData.toFiltration_smul2 (ho i).1, TranscendenceData.toFiltration_smul2 (ho i).2]
        ring
      simp only [this]
      exact ⟨fun z => by rw [z, zero_pow (mul_pos hKBound hkFull).ne', mul_zero], fun u v z =>
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 z).resolve_left (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)))⟩
    choose! G hG hMemIff18 using key
    refine ⟨{g | ∃ F ∈ T, ∃ p, g = G F p}, by rintro _ ⟨F, a, p, rfl⟩; exact hG F a p, Set.ext fun z => and_congr_right fun b => ?_⟩
    obtain ⟨x, x', rfl⟩ := exists_concat_eq e z
    obtain ⟨c, c'⟩ := (concat_mem_domain_iff h x x').1 b
    refine ⟨by rintro t _ ⟨F, a, p, rfl⟩; exact (hMemIff18 F a p x c x' c').1 (t F a), fun t F a => ?_⟩
    obtain ⟨i, u⟩ := Function.ne_iff.1 (B.model.ne x c)
    obtain ⟨i', u'⟩ := Function.ne_iff.1 (B'.model.ne x' c')
    exact (hMemIff18 F a (i, i') x c x' c').2 u u' (t _ ⟨F, a, _, rfl⟩)
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F a => ?_, rfl⟩, Set.Subset.antisymm ?_ (PrimeFiltrationFamily.subset_arithmetic_saturation _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT a
      refine mem_growth_of_poly_eval (s := stateAt e θ θ') (fun p => ?_) P
      have u := growth_pullback_left h ch (B.holomorphic p.1)
      have v := growth_pullback_right h ch (B'.holomorphic p.2)
      exact EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((EntrywiseAnalyticAt.P.relMatrix E).mul_mem (x := fun z => θ (fun i => z (e (.inl i))) p.1)
        (y := fun z => θ' (fun i => z (e (.inr i))) p.2) u v) fun _ _ => rfl
    · rintro _ ⟨γ, g, z, ⟨b, t⟩, rfl⟩
      obtain ⟨α, a, β, a', rfl⟩ := (mem_congruence_product_iff h lv hMem γ).1 g
      obtain ⟨x, x', rfl⟩ := exists_concat_eq e z
      obtain ⟨c, c'⟩ := (concat_mem_domain_iff h x x').1 b
      have d := PrimeFiltrationFamily.arithmetic_action_mem_domain (((lv D M).1 α).1 a).1 c
      have d' := PrimeFiltrationFamily.arithmetic_action_mem_domain (((lv D' M).1 β).1 a').1 c'
      obtain ⟨s, -, hs⟩ := (B.sep x c _ d).2 ⟨α, a, rfl⟩
      obtain ⟨s', -, hs'⟩ := (B'.sep x' c' _ d').2 ⟨β, a', rfl⟩
      rw [action_pair_concat]
      refine ⟨(concat_mem_domain_iff h _ _).2 ⟨d, d'⟩, fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have : stateAt e θ θ' (hJT e (act2 α x) (act2 β x')) = (s * s') • stateAt e θ θ' (hJT e x x') := funext fun p => by
        rw [Pi.smul_apply, product_theta_concat_apply, product_theta_concat_apply, hs, hs']
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [this, TranscendenceData.toFiltration_smul2 hP]
      exact mul_eq_zero_of_right _ (t _ hF)

end PureShimura2.LinearGroup.isChartPlace
