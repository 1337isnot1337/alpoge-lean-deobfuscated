/- Reading edition
Proves elementary power bounds for bounded Galois duplication, closure under products,
transfer of embedding coordinates to products, denominator bounds under partner maps, and
minimality of the partner subspace at points.
-/

import P.PureShimura.B.BoxSubvarietyPartnerDimension
import P.PureShimura.M.ModularFormSeparatedOrbitCutOut

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (BoundedAlgebraicDegree)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {ι : Type} [Fintype ι] {u : Vec2 D.n ℝ → ι → ℂ} {k : ℕ}

theorem pow_succ_le_of_bounded_duplication {K d} {x : ι → ℂ} (h : HasBoundedDuplicationModel K d x) (e : ℕ) : (d + 2) ^ e ≤ (d + 1) ^ (2 * e) := by
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨w, c, -⟩ := b (RingEquiv.refl ℂ) fun _ _ => rfl
  have := (Finset.card_pos.2 ⟨w, c⟩).trans_le a
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) e
theorem boundedDuplication_tensor {K d} {x y : ι → ℂ} (h : HasBoundedDuplicationModel K d x) (h' : HasBoundedDuplicationModel K d y) : HasBoundedDuplicationModel K (d * d) fun p : ι × ι => x p.1 * y p.2 := by
  classical
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨R, a', b'⟩ := h'
  refine ⟨(Q ×ˢ R).image fun w p => w.1 p.1 * w.2 p.2, Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
    (Nat.mul_le_mul a a')), fun σ f => ?_⟩
  obtain ⟨_, c, s, s0, rfl⟩ := b σ f
  obtain ⟨_, c', t, t0, rfl⟩ := b' σ f
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product c c'), s * t, mul_ne_zero s0 t0, funext fun p => by
    simp [mul_mul_mul_comm]⟩
variable (v : Environment)
include v
omit [Fintype ι] in
theorem separatingFamily_product {E : Datum2} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : IsProductDatum e) {Δ} (g : IsProductSubgroup e Γ Γ Δ) (c : SeparatingFamily D Γ k u) :
    SeparatingFamily E Δ k (stateAt e u u) := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ hFinMod E from growth_pullback_left h v.ch (c.hFinMod p.1).1) (growth_pullback_right h v.ch (c.hFinMod p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := exists_concat_eq e z <;>
    obtain ⟨a, b⟩ := (concat_mem_domain_iff h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [action_pair_concat, product_theta_concat_apply, domainActionMatrix, pair_map_intCast, point_map_block_diag_concat h v.ch a b]
    exact (congrArg₂ _ ((c.hFinMod p.1).2 α i x a) ((c.hFinMod p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c.ne y b)
    exact mul_ne_zero p q ((product_theta_concat_apply u u (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := exists_concat_eq e z'
    obtain ⟨a', b'⟩ := (concat_mem_domain_iff h x' y').1 a'
    have o : ∀ i j, u x' i * u y' j = s * (u x i * u y j) := fun i j => by simpa only [product_theta_concat_apply, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (proportional_of_cross_products_eq (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c.sep y b y' b' (proportional_of_cross_products_eq (c.ne y b) (c.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u y i * o i₀ j - u y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (action_pair_concat _ _ _ _).symm⟩
theorem exists_bounded_denominator_of_duplication (hProd5 : GaloisEquivThetaRatios) (ms : PartnerRowSpanBound) (hDenom7 : BoundedDenominatorProperty) {S : Scheme2} (hcLe2 : torsionLevelFromThreeBounds S) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) (c : SeparatingFamily D Γ k u)
    (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ x ∈ D.X, ∀ φ, IsLieHomOn D.L D.L (D.partner x) φ → realMatrix φ *ᵥ x ∈ D.X → HasBoundedDuplicationModel s d (u x) →
      HasBoundedDuplicationModel s d (u (realMatrix φ *ᵥ x)) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 2) ^ e ∧ ∀ a, matrixCentralizer a ∈ D.partner x → ∃ b, (N : ℚ) • φ *ᵥ matrixCentralizer a = matrixCentralizer b := by
  obtain ⟨E, e, h⟩ := posDef_succ_smul_sub_of_form_le D D
  obtain ⟨Δ, g, b⟩ := exists_product_arithmetic_subgroup h v ar ar
  obtain ⟨m, ga⟩ := is_galois_of_algebraic_alg_closed v hProd5 b (separatingFamily_product v h g c) ms hcLe2 s
  obtain ⟨l, hDenom7⟩ := hDenom7 D D E e h
  obtain ⟨r, hr⟩ := HeightBoundedSubspaces.exists_eval_le_pow (((Polynomial.X * Polynomial.X + 2) ^ m + 2) ^ l)
  refine ⟨r, fun d x i φ p j q q' => ?_⟩
  have z := (concat_mem_domain_iff h _ _).2 ⟨i, j⟩
  obtain ⟨γ, o, t⟩ := ga (d * d) _ z ((funext (product_theta_concat_apply u u)).symm ▸ boundedDuplication_tensor q q')
  rw [partner_arithmeticAction v (mem_level_one_of_isAut v.lv (b.1 γ o)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (g γ).1 o
  have hPartnerLeMap : E.partner (hJT e x (realMatrix φ *ᵥ x)) ≤ (D.partner x).map ((concatLinear ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := partner_le_of_admissible ⟨z, by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, (L.admissible_minimal_subspace i).2.1 a w a' w', (congrArg (hJT e _) (p a w a' w')).trans (ad_concat_mulVec h _ _ _ _).symm⟩,
    L.mem_real_span_iff_rho_add_central.2 fun ψ => ⟨_, L.mem_real_span_iff_rho_add_central.1 (L.admissible_minimal_subspace i).2.2 ψ, (congrArg (hJT e _) (L.functional_comp_realMatrix_mulVec ψ φ x).symm).trans (linearMap_comp_append ψ).symm⟩⟩
  have hPairMulVec : ∀ a b, castMap2 (pair2 e α β) *ᵥ hJT e a b = hJT e (castMap2 α *ᵥ a) (castMap2 β *ᵥ b) := fun a b => by rw [castMap2, pair_map_intCast, block_diag_mulVec_concat]; rfl
  have hInvMulVecCancel : ∀ (γ : IntGL D.n) a, castMap2 γ⁻¹ *ᵥ castMap2 γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show castMap2 γ⁻¹ * castMap2 γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  have hVerticalMemImpZero : ∀ b, prob e 0 b ∈ (E.partner (hJT e x (realMatrix φ *ᵥ x))).map (castMap2 (pair2 e α β)).mulVecLin → b = 0 := fun b ⟨w, hWMemPartner, hMapWEqBlock⟩ => by
    obtain ⟨a, -, rfl⟩ := hPartnerLeMap hWMemPartner
    obtain ⟨hSdLe, y2⟩ := (concat_inj_iff _ _ _ _).1 ((hPairMulVec a (φ *ᵥ a)).symm.trans hMapWEqBlock)
    rw [← y2, ← hInvMulVecCancel α a, hSdLe, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, hNProperty⟩ := hDenom7 _ _ t fun b w _ => hVerticalMemImpZero b w
  refine ⟨N, n0, n1.trans (by simpa using hr d), fun a w => ?_⟩
  obtain ⟨y, hSdLe⟩ := mem_firstProjection_iff.1 (partner_le_of_admissible (admissible_firstProj h (L.admissible_minimal_subspace z)) w)
  obtain ⟨a', -, y2⟩ := hPartnerLeMap hSdLe
  obtain ⟨rfl, rfl⟩ : a' = matrixCentralizer a ∧ φ *ᵥ a' = y := (concat_inj_iff _ _ _ _).1 y2
  obtain ⟨f, hFWitness⟩ := hNProperty (α.1 *ᵥ a) (castMap2 β *ᵥ φ *ᵥ matrixCentralizer a) ⟨_, hSdLe, (hPairMulVec _ _).trans (congrArg (hJT e · _) (PrimeFiltrationFamily.int_cast_mulVec_rat _ a).symm)⟩
    fun b w => by simp [hVerticalMemImpZero b w, bounded_generated_field_properties]
  exact ⟨β⁻¹.1 *ᵥ f, by rw [PrimeFiltrationFamily.int_cast_mulVec_rat, ← hFWitness, mulVec_smul]; exact congrArg _ (hInvMulVecCancel β _).symm⟩

theorem exists_separating_family_of_codes (formChar : HasFrameModularForms) (g : Γ ≤ D.level2 1) (c : SeparatingForms D.L D.y₀ Γ) : ∃ u : Vec2 D.n ℝ → Fin c.r → ℂ, SeparatingFamily D Γ c.k u ∧
    ∀ s d y, c.IsDefinedOverDegree s d y ↔ y ∈ D.X ∧ BoundedAlgebraicDegree (Subfield.closure (s : Set ℂ)) d (u y) := by
  obtain ⟨B, d1, d2, d3⟩ := formChar D
  refine ⟨fun y i => c.f i (B y), ⟨fun i => let ⟨a, b, t⟩ := (d3 Γ g _).1 _ (c.form i); ⟨mem_of_bounded_weight v.nu a t, b⟩,
    fun y m z => (c.ne y _ (d1 y m)).elim fun i w => w (congrFun z i), fun x m y m' ⟨s, _, e⟩ =>
      (c.sep x _ y _ (d1 x m) (d1 y m') fun i j => ?_).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩, fun s d y => and_congr_right fun m =>
    exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ⟨fun t i j => t _ (d1 y m) j i, fun t F f i j => ?_⟩⟩
  · rw [show c.f j (B y) = s * c.f j (B x) from congrFun e j, show c.f i (B y) = s * c.f i (B x) from congrFun e i]
    ring
  · obtain ⟨r, hRNeZero, e⟩ := d2 y F f
    rw [e Γ _ _ (c.form i), e Γ _ _ (c.form j), mul_div_mul_left _ _ (pow_ne_zero _ hRNeZero)]
    exact t j i
theorem arithmeticConclusion_of_inputs (hProd5 : GaloisEquivThetaRatios) (formChar : HasFrameModularForms) (cr : ExistsSeparatingModularForms) (S : Scheme2) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) : SpecialPointsAlgebraic D.L D.y₀ Γ := by
  have h := grading_rep v ar
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨r, k, u, c, b⟩ := cr D Γ ar
    obtain ⟨B, -, d2, d3⟩ := formChar D
    choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.hFinMod i).1.1 (c.hFinMod i).2 (b i)
    have q : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → NonzeroScalarProportional (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
      ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
    have n : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
      e ▸ smul_ne_zero s0 (c.ne y t.1)
    exact ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (n y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (orthogonal_trans (q x F t)
      (orthogonal_trans (proportional_of_cross_products_eq (n x F t) (n y G t') m) (orthogonal_symm (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩⟩
  · obtain ⟨u, a, b⟩ := exists_separating_family_of_codes v formChar h.g1 c
    obtain ⟨s, t⟩ := exists_finite_field_of_definition3 v hProd5 ar a S
    unfold dim chains2 Subvariety2
    rw [h.e]
    exact ⟨s, fun T i d J j => have m := Siegel4.FiniteIndexZilberPink.subset_of_closed3 ((h.snd v).1 T i).1 j
      (t J m (Nat.le_zero.1 ((h.height_le_dim_of_special v i j).trans_eq d))).imp fun d w => (b s d J).2 ⟨m, w⟩⟩
omit v in
theorem isLeast_partner_subspace {y} (m : y ∈ D.X) : IsLeast {U | IsRationalLieHull D.L U y} (D.partner y) := ⟨(L.admissible_minimal_subspace m).2, fun _ a => partner_le_of_admissible ⟨m, a⟩⟩

theorem all (fb : RelativeScaledBasisBound) (sc : FiniteOptimalCount) (periodRepBounds : PeriodRepresentationOfChartBounds) (hProd5 : GaloisEquivThetaRatios) (formChar : HasFrameModularForms) (hDenom7 : BoundedDenominatorProperty) (ms : PartnerRowSpanBound) (cr : ExistsSeparatingModularForms) (dg : BoundedDegreeAlgebraicRelations) (c2 : QuotientOptimalTransfer)
    (hAuxiliary7 : TranslateIntersectionComplexity) (zp : ZilberPink2) (hcLe2 : ∃ S, torsionLevelFromThreeBounds S) : MainStatements := fun n L J Γ m ar => by
  obtain ⟨S, hcLe2⟩ := hcLe2
  have h := grading_rep v (D := ⟨n, L, J, m⟩) ar
  refine ⟨(properties_of_model v zp h).1, (properties_of_model v zp h).2, specialisation_dense_of_log v zp h, uniform_of_inputs v zp fb sc periodRepBounds hProd5 formChar dg c2 hAuxiliary7 S h.ar, arithmeticConclusion_of_inputs v hProd5 formChar cr S h.ar,
    fun c s => ?_, fun c s => ?_⟩ <;> obtain ⟨u, a, b⟩ := exists_separating_family_of_codes v formChar h.g1 c
  · obtain ⟨e, t⟩ := is_galois_of_algebraic_alg_closed v hProd5 h.ar a ms hcLe2 s
    refine ⟨2 * e, fun d y w => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    have q := boundedDuplication_of_supportDegree (a.ne y i) j
    obtain ⟨γ, g, o⟩ := t d y i q
    have z := arithmeticAction_mem_of_terms v.lv (h.g1 g) i
    obtain ⟨⟨l1, hLocalSecondCond⟩, hLocalConclusion⟩ := h.exists_local_minimal_denominator v z
    refine ⟨γ, g, _, isLeast_partner_subspace z, HeightBoundedSubspaces.mono o (pow_succ_le_of_bounded_duplication q e), (congrFun (congrFun (specialSets_eq_orbitSet (D := ⟨n, L, J, m⟩)) _) _).symm ▸
      ⟨⟨l1, (congrArg (· ∈ _) (arithmetic_action_inv_apply2 γ y)).mp (h.inv2 ((h.snd v).1 _ l1).1 (inv_mem g) hLocalSecondCond)⟩, fun T w =>
        hLocalConclusion ⟨w.1, h.inv2 ((h.snd v).1 T w.1).1 g w.2⟩⟩⟩
  · obtain ⟨e, t⟩ := exists_bounded_denominator_of_duplication v hProd5 ms hDenom7 hcLe2 h.ar a s
    refine ⟨2 * e, fun d y U φ l p w w' => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    obtain ⟨i', j'⟩ := (b s d _).1 w'
    obtain rfl := l.unique (isLeast_partner_subspace i)
    exact (t d y i φ p i' (boundedDuplication_of_supportDegree (a.ne y i) j) (boundedDuplication_of_supportDegree (a.ne _ i') j')).imp fun N o =>
      ⟨o.1, o.2.1.trans (pow_succ_le_of_bounded_duplication (boundedDuplication_of_supportDegree (a.ne y i) j) e), o.2.2⟩

end PureShimura2.FiniteCoords
