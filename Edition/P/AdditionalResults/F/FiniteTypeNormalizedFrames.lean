/- Reading edition
Establishes a valuation comparison for normalized points, constructs generic
representations over finitely generated fields, and derives bounded data from frame and
trace estimates.
-/

import P.AdditionalResults.M.ModPReductionHypothesisStatements
import P.AdditionalResults.J.JacobianBoundsUnderFieldEmbeddings
import P.AdditionalResults.N.NormalizedPointsAndGenericRelations
import P.AdditionalResults.H.HomogeneousSpansAndFieldGenerators
import P.AdditionalResults.T.TraceBoundsAndIteratedOperators
import P.AdditionalResults.P.PlacesValuationsAndZeroDensity
set_option autoImplicit false

namespace DerivationHeights.Frame2.N.K
open MvPolynomial IntermediateField Set Function Submodule BoundContext Filter
noncomputable section
variable {Ω R σ : Type} [Field Ω] [Field R] [Algebra Ω R]
section
variable [Fintype σ] {x : σ → R} {O : ValuationSubring R}
theorem valuation_le_iff_div_mem3 (O : ValuationSubring R) {a b : R} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]
theorem valuation_le_maxValuation2 (i : σ) : O.valuation (x i) ≤ maxValuation2 O x := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem maxValuation_le {c} (h : ∀ i, O.valuation (x i) ≤ c) : maxValuation2 O x ≤ c := Finset.sup_le fun i _ => h i
theorem val_le_of_label_map (o : Over Ω O) {n : ℕ} {g : R} (h : g ∈ span Ω (range x) ^ n) : O.valuation g ≤ maxValuation2 O x ^ n := by
  have c := fun r => (O.valuation_le_one_iff _).2 (o r)
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact (c r).trans_eq (pow_zero _).symm
  | add _ _ _ _ _ u v => exact O.valuation.map_add_le u v
  | mem_mul a m _ _ _ u =>
    rw [map_mul, pow_succ']
    refine mul_le_mul' ?_ u
    induction m using span_induction with
    | mem a m => obtain ⟨i, rfl⟩ := m; exact valuation_le_maxValuation2 i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ u v => exact O.valuation.map_add_le u v
    | smul r _ _ u => rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le (c r) u
theorem _root_.DerivationHeights.Frame2.N.HomogeneousPresentation.maxValuation_le_maxValuation_aeval {I : Ideal (MvPolynomial σ Ω)} {κ : ℕ} {ℓ : Fin (κ + 1) → MvPolynomial σ Ω} (h : HomogeneousPresentation I ℓ) (n : IsNormalizedPoint I ℓ x) (o : Over Ω O) :
    maxValuation2 O x ≤ maxValuation2 O fun a => aeval x (ℓ a) := by
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (aeval x (ℓ a))) Finset.univ_nonempty
  have z : aeval x (ℓ a) ≠ 0 := fun z => by simpa [z, n.2] using m 0 (Finset.mem_univ _)
  let := ((algebraMap Ω R).codRestrict O o).toAlgebra
  have : IsScalarTower Ω O R := .of_algebraMap_eq fun _ => rfl
  refine maxValuation_le fun j => le_trans ((valuation_le_iff_div_mem3 O z).2 ?_) (valuation_le_maxValuation2 (x := fun a => aeval x (ℓ a)) a)
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.int O (h.smul n.1 (aeval x (ℓ a))⁻¹) (fun b =>
    ⟨⟨_, (valuation_le_iff_div_mem3 O z).1 (m b (Finset.mem_univ b))⟩, by rw [h.ratio_scalar_descends]; exact div_eq_inv_mul _ _⟩) j)
  rw [div_eq_inv_mul]
  exact (congrArg (· ∈ O) e).mp c.2
end
theorem isAlgebraic_over_adjoin_range (w : σ → R) (i : σ) : IsAlgebraic (Algebra.adjoin Ω (range w)) (w i) :=
  isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin Ω (range w))
theorem range_uncurry_const2 {α β : Type} (w : α → β) : range (uncurry fun _ : Fin 1 => w) = range w :=
  Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨p.2, e⟩, fun ⟨p, e⟩ => ⟨(0, p), e⟩⟩
class boundedStrip (K : Type) [Field K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
def ValuationLowerBound3 : Prop := ∀ (E L σ : Type) [Field E] [boundedStrip E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), Frame2 (k := ℚ) Z D₀ → DualTranscendenceBasis ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, LogJacobianApprox ℚ O u → logJacobianDet2 D u ≠ 0 ∧ ∃ u' i D', Frame2 (k := ℚ) u' D' ∧ Frame2.IsUniformizingCoord (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (base_scale_input D' Z * u' i) * logJacobianDet2 D u)
theorem valuationLowerBound_holds : ValuationLowerBound3 := by
  intro E L σ _ hFlatRep _ _ _ _ _ ψ Z D₀ n D y hYTrans cr hy
  let _ := ψ.toAlgebra
  have := hYTrans.fin
  have hZBasis : IsTranscendenceBasis ℚ Z := hYTrans.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, hcNe7, hj⟩ := LogJacobianComparison.isAlgebraic_and_exists_det_eq_algebraMap hZBasis hYTrans.dual cr.tb cr.dual hy
  refine ⟨j, hcNe7, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have hTb := LogJacobianComparison.isTranscendenceBasis_of_valuation cr.tb u0 ht hw
  obtain ⟨u', hUSpec, h1, h2, pr⟩ := LogJacobianComparison.representativeOrZero hZBasis e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (frameExistence_holds E σ u' hFlatRep.fg hUSpec).1
  refine ⟨LogJacobianComparison.ne_zero_of_logJacobian_ne_zero2 hTb cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (LogJacobianComparison.valuation_det_le_of_transcendenceBasis hTb hk u0 ht hw (fun N K h c hc => ?_) e hUSpec hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.pairModel_property (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

theorem hFlatRep [boundedStrip Ω] [Finite σ] {w : σ → R} (t : adjoin Ω (range w) = ⊤) : boundedStrip R :=
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap Ω R).injective
  { fg := by
      have := fg_top_iff.1 (boundedStrip.fg (K := Ω))
      have := fg_top_iff.1 (t ▸ IntermediateField.fg_adjoin_of_finite (F := Ω) (finite_range w))
      exact fg_top_iff.2 (.comp ℚ Ω R) }
variable [boundedStrip Ω] (Φ : S.StructuralData ℚ Ω)
structure BoundedRepresentation (ℓ : Fin (Φ.κ + 1) → FinSuccPolynomial Φ.M Ω) (x : Fin (Φ.M + 1) → R) : Prop where
  unipotentCriterion_holds : HomogeneousPresentation Φ.I ℓ
  rat : ∀ a, ∃ c : Fin (Φ.M + 1) → ℚ, ℓ a = ∑ i, C (c i : Ω) * X i
  spanCondition2 : IsNormalizedPoint Φ.I ℓ x
  ind : AlgebraicIndependent Ω (auxCoord2 ℓ x)
  top : adjoin Ω (range x) = ⊤
  ker : ∀ (P : FinSuccPolynomial Φ.M Ω) d, P.IsHomogeneous d → aeval x P = 0 → P ∈ Φ.I
theorem exists_bounded_representation : ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (ℓ : _) (x : _ → R), BoundedRepresentation Φ ℓ x := by
  have : Φ.I.IsPrime := by
    have := Φ.interp Ω
    rwa [show MvPolynomial.map (algebraMap Ω Ω) = RingHom.id _ from RingHom.ext fun P => MvPolynomial.map_id P, Ideal.map_id] at this
  obtain ⟨K, _, _, ξ, k, t, d⟩ := cone2 Φ.I
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Ω K).injective
  rw [Φ.dim] at d
  obtain ⟨c, -, i⟩ := exists_linear_normalization (k := ℚ) (K := Ω) ξ (Φ.κ + 1) (by rw [translateWitt, t, topEquiv.trdeg_eq, d]) 1 one_ne_zero
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (Φ.κ + 1) → FinSuccPolynomial Φ.M Ω, ∀ a, ℓ a = ∑ i, C (c (a, i) : Ω) * X i := ⟨_, fun _ => rfl⟩
  rw [show (fun a => ∑ i, c (a, i) • ξ i) = fun a => aeval ξ (ℓ a) from _root_.funext fun a => by simp [hℓ, Rat.smul_def]] at i
  have h : HomogeneousPresentation Φ.I ℓ := ⟨Φ.hom, Φ.interp, fun a => hℓ a ▸ IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun j =>
    (exists_monic_relation2 (i j)).imp fun p q => ⟨q.1, (k _).1 ((Polynomial.hom_eval₂ p _ (aeval (R := Ω) ξ).toRingHom _).trans (by
      rw [← q.2, show (aeval (R := Ω) ξ).toRingHom.comp (aeval ℓ).toRingHom = (aeval fun a => aeval ξ (ℓ a)).toRingHom from
        ringHom_ext (fun c => by simp) fun i => by simp]
      exact congrArg (p.eval₂ _) (aeval_X ξ j)))⟩⟩
  have := isAlgebraic_of_generators2 _ t fun j => (i j).isAlgebraic
  have z : aeval ξ (ℓ 0) ≠ 0 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω (fun a => aeval ξ (ℓ a))
    (by simp [d])).1.linearIndependent.ne_zero 0
  have n : IsNormalizedPoint Φ.I ℓ ((aeval ξ (ℓ 0))⁻¹ • ξ) := ⟨h.smul (fun P p => (k P).2 p) _, by rw [h.ratio_scalar_descends, inv_mul_cancel₀ z]⟩
  have e := smul_inv_smul₀ z ξ
  generalize (aeval ξ (ℓ 0))⁻¹ • ξ = ζ at n e
  generalize aeval ξ (ℓ 0) = u at e
  subst e
  obtain ⟨v, v0, v1⟩ : ∃ v : Fin (Φ.κ + 1) → K, v 0 = u ∧ v ∘ Fin.succ = auxCoord2 ℓ ζ :=
    ⟨Fin.cons u (auxCoord2 ℓ ζ), Fin.cons_zero _ _, _root_.funext (Fin.cons_succ _ _)⟩
  have := isAlgebraic_of_generators2 (Algebra.adjoin Ω (range v)) t fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← v0]
    exact (isAlgebraic_over_adjoin_range v 0).mul (h.boundedBy_dual (Algebra.adjoin Ω (range v)) n
      (fun k => ⟨⟨_, Algebra.subset_adjoin (mem_range_self k.succ)⟩, congrFun v1 k⟩) j).isAlgebraic
  have a := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω v (by simp [d])).1.comp _ (Fin.succ_injective _)
  rw [v1] at a
  obtain ⟨x, hx, s⟩ := exists_generating_lift Ω ζ
  generalize adjoin Ω (range ζ) = E at x hx s
  subst hx
  exact ⟨E, _, _, ℓ, x, h, fun a => ⟨_, hℓ a⟩, (normalized_comp_injective_iff E.val.injective).1 n, .of_comp E.val (by rwa [← coord_function_comp]), s,
    fun P d p q => (k P).1 (by rw [aeval_smul_of_isHomogeneous25 p, aeval_mem_of_total_degree_le, q, map_zero, mul_zero])⟩
variable {Φ} {ℓ : Fin (Φ.κ + 1) → FinSuccPolynomial Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem zeroSet_map (z : InZeroSet Φ.I x) : InZeroSet Φ.I (map_mem2 Φ.F x) := fun P p => (aeval_bind₁ x Φ.F P).symm.trans (z _ (Φ.maps P p))
theorem map_coord_mem_span_pow (x : Fin (Φ.M + 1) → R) (j) : map_mem2 Φ.F x j ∈ span Ω (range x) ^ Φ.δ := mem_span_pow_iff.2 ⟨_, Φ.mapFilt j, rfl⟩
variable (g : BoundedRepresentation Φ ℓ x)
include g
theorem BoundedRepresentation.one2 : 1 ≤ span Ω (range x) := one_le.2 (g.spanCondition2.2 ▸ pow_one (span Ω (range x)) ▸ mem_span_pow_iff.2 ⟨_, g.unipotentCriterion_holds.one 0, rfl⟩)
theorem BoundedRepresentation.vertexProduct : IsTranscendenceBasis Ω (auxCoord2 ℓ x) := g.ind.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_of_generators2 _ g.top fun j =>
  (g.unipotentCriterion_holds.boundedBy_dual _ g.spanCondition2 (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, rfl⟩) j).isAlgebraic)
theorem BoundedRepresentation.hom {L : Type} [Field L] [Algebra Ω L] {w : _ → L} (n : IsNormalizedPoint Φ.I ℓ w) (i : AlgebraicIndependent Ω (auxCoord2 ℓ w)) :
    ∃ ψ : R →ₐ[Ω] L, ψ ∘ x = w :=
  (exists_algHom_of_same_relations3 g.top fun _ => ⟨g.unipotentCriterion_holds.algebraic_relation_transfer g.spanCondition2 g.ind n, g.unipotentCriterion_holds.algebraic_relation_transfer n i g.spanCondition2⟩).imp fun _ => _root_.funext
theorem BoundedRepresentation.reg2 (c : R) : IsAlgebraic Ω c → c ∈ (⊥ : IntermediateField Ω R) := g.unipotentCriterion_holds.reg2 (z := fun _ : Fin 1 => x)
  ⟨fun _ => g.spanCondition2, g.ind.comp Prod.snd Prod.snd_injective⟩ (by rw [range_uncurry_const2, g.top])
theorem BoundedRepresentation.squareInterp : ∃ (φ : R →ₐ[Ω] R) (c : R), c ≠ 0 ∧ (fun i => c * φ (x i)) = map_mem2 Φ.F x := by
  have v : ∀ O, Over Ω O → ∀ u ∈ span Ω (range x), O.valuation u ≤ maxValuation2 O (map_mem2 Φ.F x) := fun O o u m =>
    (val_le_of_label_map o (le_self_pow g.one2 (by have := Φ.two; omega) m)).trans_eq (Φ.right_base_of_compatible_forms R O x (fun _ => o _) (fun _ => o _) g.spanCondition2.1).symm
  obtain ⟨j, z⟩ : ∃ j, map_mem2 Φ.F x j ≠ 0 := by_contra fun c => by
    simpa using (v ⊤ (fun _ => trivial) 1 (one_le.1 g.one2)).trans (maxValuation_le (c := 0) fun i => by rw [not_not.1 (not_exists.1 c i), map_zero])
  have a : ∀ u ∈ span Ω (range x), IsAlgebraic (adjoin Ω (range ((map_mem2 Φ.F x j)⁻¹ • map_mem2 Φ.F x))) (u / map_mem2 Φ.F x j) := fun u m =>
    (isIntegral_of_mem_valuationSubrings3 (Ω := adjoin Ω (range ((map_mem2 Φ.F x j)⁻¹ • map_mem2 Φ.F x))) fun O o =>
      (valuation_le_iff_div_mem3 O z).1 ((v O (fun c => o (algebraMap Ω _ c)) u m).trans (maxValuation_le fun i => (valuation_le_iff_div_mem3 O z).2 (by
      rw [div_eq_inv_mul]; exact o ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩)))).isAlgebraic
  have := isAlgebraic_of_generators2 _ g.top fun i => (div_div_div_cancel_right₀ z (x i) 1).trans (div_one _) ▸ (div_eq_mul_inv (x i / _) _).symm ▸
    (a _ (subset_span ⟨i, rfl⟩)).mul (a 1 (one_le.1 g.one2)).inv
  have d := trdeg_add_eq Ω (adjoin Ω (range ((map_mem2 Φ.F x j)⁻¹ • map_mem2 Φ.F x))) (A := R)
  rw [trdeg_eq_zero (A := R), add_zero, ← g.vertexProduct.cardinalMk_eq_trdeg, Cardinal.mk_fin] at d
  obtain ⟨c, w, e, p, -⟩ := g.unipotentCriterion_holds.indicator2 Φ.pos (x := fun _ : Fin 1 => (map_mem2 Φ.F x j)⁻¹ • map_mem2 Φ.F x)
    (fun _ => ⟨⟨g.unipotentCriterion_holds.smul (zeroSet_map g.spanCondition2.1) _, j, inv_mul_cancel₀ z⟩, d⟩) (by rw [range_uncurry_const2, d, one_mul])
  obtain ⟨ψ, q⟩ := g.hom (p.1 0) (p.one2 0)
  refine ⟨(IntermediateField.val _).comp ψ, map_mem2 Φ.F x j * c 0, mul_ne_zero z fun t => (e 0).1 (Subtype.ext t), _root_.funext fun i => ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq₀ z, AlgHom.comp_apply, show ψ (x i) = _ from congrFun q i]
  exact (congrFun (e 0).2 i).symm
theorem BoundedRepresentation.sd (fx : FrameExistence4) (nu : SpanPowerContainment) (hRegularity7 : traceDegreeBoundOfValuation) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [boundedStrip R] {Y : Type} [Field Y] [boundedStrip Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = auxCoord2 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : FrameSetup2 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.withinBounds ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x := by
  obtain ⟨φ, u, u0, e⟩ := g.squareInterp
  obtain ⟨_, D, d, m, m1⟩ := right_independent_of_basis_change Y g.top (g.unipotentCriterion_holds.boundedBy_dual Y g.spanCondition2 fun k => ⟨y k, congrFun hy k⟩) g.one2
  have hYIndep : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have hBasis := N.vertexProduct ht (hYIndep.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_of_generators2 _ ty (isAlgebraic_over_adjoin_range y)))
  have hCompBasis : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.vertexProduct ht g.vertexProduct using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at hCompBasis
  have hPhiZBasis : IsTranscendenceBasis ℚ (φ ∘ z) := (hCompBasis.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    hCompBasis.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z boundedStrip.fg hCompBasis).1
  obtain ⟨⟨E', f'⟩, hcNe7⟩ := fx R _ _ boundedStrip.fg hPhiZBasis
  replace hcNe7 := hcNe7 z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.spanCondition2.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.unipotentCriterion_holds.maxValuation_le_maxValuation_aeval g.spanCondition2 o))
    fun a => mem_span_pow_iff.2 ⟨_, g.unipotentCriterion_holds.one a, rfl⟩).and (nu Ω R _ _ x (map_mem2 Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.right_base_of_compatible_forms R O x (fun _ => o _) (fun _ => o _) g.spanCondition2.1).ge) (map_coord_mem_span_pow x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => traceAlong (φ : R →+* R) (a / base_scale_input E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change traceAlong _ (s • a / _) = s • traceAlong _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← trace_along_map_mul]
    exact congrArg (fun w => traceAlong (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t boundedStrip.fg ht).1, (fx Y _ _ boundedStrip.fg hBasis).1, E, f, hcNe7, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ map_coord_mem_span_pow x i), c2⟩, rfl, rfl, rfl⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (hRegularity7 Ω Y R _ y a j hYIndep ty fun O o => (val_le_of_label_map o s).trans
      (pow_le_pow_left' ((g.unipotentCriterion_holds.maxValuation_le_maxValuation_aeval g.spanCondition2 o).trans (maxValuation_le (Fin.cases (by rw [g.spanCondition2.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact valuation_le_maxValuation2 k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @trace_one_ne_zero2 R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self hcNe7]
    exact LinearMap.congr_fun s _
end
end DerivationHeights.Frame2.N.K
