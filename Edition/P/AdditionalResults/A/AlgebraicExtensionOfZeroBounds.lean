/- Reading edition
Combines perturbation of regular fibres with an implicit graph construction to extend
tower zero bounds to algebraic function extensions under the stated nondegeneracy
conditions.
-/

import Mathlib
import P.AdditionalResults.F.FunctionChainDegreeAndZeroBounds

set_option autoImplicit false

namespace GrowthBounds.RegularZeroBounds

open EffectiveZilberPink.K EffectiveZilberPink.K.ChartCalculus EffectiveZilberPink.K.AckermannDomination EffectiveZilberPink.K.AdjointBasics EffectiveZilberPink.K.FrameStability EffectiveZilberPink.K.StripCoordinates Set Module Function Filter Topology
open PfaffianCounting (hasGraphSizeBound W pull Condition)

section
variable {X V Λ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Λ]

theorem frequently_regular_fibres_dense_open (hd : finrank ℝ X = finrank ℝ V) {Φ : X → V} (h : ContDiff ℝ 1 Φ) {D : Set X} (hDOpen : IsOpen D)
    (hDense6 : Dense D) (Z : Finset X) {y : V} (hDataZ : ∀ x ∈ Z, x ∈ weightedSimplex univ Φ ∧ Φ x = y) {O : Set X} (hOOpen : IsOpen O)
    (hO : ∀ x ∈ Z, x ∈ O) : ∃ᶠ v in 𝓝 y, v ∈ valuesWithManyRegularPreimages (O ∩ D) Φ Z.card := by
  classical
  induction Z using Finset.induction_on generalizing O with
  | empty => exact Frequently.of_forall fun v => ⟨∅, le_rfl, by simp⟩
  | insert x Z hx ih =>
    obtain ⟨A, B, hOpenA, hOpenB, hA, hB, hDisjoint⟩ := SeparatedNhds.of_singleton_finset hx
    have m := hDataZ x (Finset.mem_insert_self x Z)
    have e : valuesWithManyRegularPreimages (O ∩ A) Φ 1 ∈ 𝓝 y := (isOpen_regular_multiplicity_set hd (hOOpen.inter hOpenA) h.contDiffOn).mem_nhds ⟨{x}, le_rfl, fun z hz =>
      Finset.mem_singleton.1 hz ▸ ⟨⟨⟨hO x (Finset.mem_insert_self x Z), hA rfl⟩, m.1.2⟩, m.2⟩⟩
    refine frequently_iff.2 fun {T} hT => ?_
    obtain ⟨v, ⟨v1, Y, hYSpec, y2⟩, v2⟩ := frequently_iff.1 (ih (fun z hz => hDataZ z (Finset.mem_insert_of_mem hz)) (hOOpen.inter hOpenB)
      fun z hz => ⟨hO z (Finset.mem_insert_of_mem hz), hB hz⟩) (inter_mem (interior_mem_nhds.2 hT) e)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 hYSpec
    obtain ⟨w, ⟨hWidthBound, hGeodesicDist, Y', hTernary, hScaleLe⟩, hAddBound⟩ := hDense6.inter_open_nonempty _ ((local_diffeomorph_on_regular_locus hd (hOOpen.inter hOpenA) h.contDiffOn).1.inter
      (((isOpen_interior (s := T)).inter (isOpen_regular_multiplicity_set (N := Z.card) hd ((hOOpen.inter hOpenB).inter hDOpen) h.contDiffOn)).preimage h.continuous))
      ⟨z, (y2 z hz).1, by rw [mem_preimage, (y2 z hz).2]; exact ⟨v1, v2⟩⟩
    refine ⟨Φ w, interior_subset hGeodesicDist, insert w Y', ?_, Finset.forall_mem_insert _ _ _ |>.2
      ⟨⟨⟨⟨hWidthBound.1.1, hAddBound⟩, hWidthBound.2⟩, rfl⟩, fun u hu => ⟨⟨⟨(hScaleLe u hu).1.1.1.1, (hScaleLe u hu).1.1.2⟩, (hScaleLe u hu).1.2⟩, (hScaleLe u hu).2⟩⟩⟩
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem fun hw =>
      disjoint_left.1 hDisjoint hWidthBound.1.2 (hScaleLe w hw).1.1.1.2]
    exact Nat.succ_le_succ hTernary

theorem regular_graph_card_le_of_implicit {C : LocalAlgebraicChart X} {d B N : ℕ} (hC : IsCOneChart C) (hU : C.U = univ) (hB : UniformQuantitativeBounds (C.ext Λ) d B)
    (hd : finrank ℝ X = finrank ℝ V) {r : X → Λ} (hr : Differentiable ℝ r) {p : X × Λ → Λ} (pp : IsPolyMap (C.ext Λ) d p)
    (p0 : ∀ x, p (x, r x) = 0) {F : X × Λ → V} (hFExt : IsPolyMap (C.ext Λ) d F) {D : Set X} {y : V}
    (hD : ∀ x ∈ D, ∀ τ, HasDerivAt (fun t : ℝ => p (x, r x + t • τ)) 0 0 → τ = 0)
    (hy : y ∈ valuesWithManyRegularPreimages D (fun x => F (x, r x)) N) : N ≤ B := by
  classical
  obtain ⟨Z, hZSpec, hZMem⟩ := hy
  have m : ∀ q, q ∈ (C.ext Λ).U := fun q => ⟨hU ▸ trivial, trivial⟩
  refine (hZSpec.trans (Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ e => congrArg Prod.fst e).ge).trans
    (hB _ (fun q => (F q - y, p q)) (poly_map_prod (fun l => .congr (fun q _ => (map_sub l _ _).trans (sub_eq_add_neg _ _))
      (.add (hFExt l) (.mono d.zero_le (.const (-l y))))) pp) _ fun q hq => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  have hFDeriv := (differentiable_at_of_poly_map adjoint_pairs_proof (smooth_ext hC) hFExt (m (x, r x))).hasFDerivAt
  have dp := (differentiable_at_of_poly_map adjoint_pairs_proof (smooth_ext hC) pp (m (x, r x))).hasFDerivAt
  have hGraphDeriv := (hasFDerivAt_id x).prodMk (hr x).hasFDerivAt
  refine ⟨m _, Prod.ext (sub_eq_zero.2 (hZMem x hx).2) (p0 x), bijective_of_injective_finrank_eq (by simp [hd]) ?_⟩
  rw [((hFDeriv.sub_const y).prodMk dp).fderiv, injective_iff_map_eq_zero]
  intro ζ e
  have e1 : fderiv ℝ p (x, r x) (ζ.1, fderiv ℝ r x ζ.1) = 0 := DFunLike.congr_fun ((dp.comp x hGraphDeriv).unique
    ((hasFDerivAt_const 0 x).congr_of_eventuallyEq (Eventually.of_forall p0))) ζ.1
  have e2 := sub_eq_zero.1 (hD x (hZMem x hx).1.1 (ζ.2 - fderiv ℝ r x ζ.1) ((dp.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 x).prodMk (((hasDerivAt_id 0).smul_const _).const_add (r x))) (by simp)).congr_deriv (by
      rw [show ((0 : X), (1 : ℝ) • (ζ.2 - fderiv ℝ r x ζ.1)) = ζ - (ζ.1, fderiv ℝ r x ζ.1) from Prod.ext (by simp) (by simp),
        map_sub, e1, sub_zero]
      exact congrArg Prod.snd e)))
  have hZetaZero : ζ.1 = 0 := (injective_iff_map_eq_zero _).1 (hZMem x hx).1.2 _ (by
    rw [HasFDerivAt.fderiv (f := fun x => F (x, r x)) (hFDeriv.comp x hGraphDeriv)]
    exact (congrArg (fderiv ℝ F (x, r x)) (show (ζ.1, fderiv ℝ r x ζ.1) = ζ from Prod.ext rfl e2.symm)).trans
      (congrArg Prod.fst e))
  exact Prod.ext hZetaZero (e2.trans (by rw [hZetaZero, map_zero]; rfl))

omit [FiniteDimensional ℝ Λ] in
theorem exists_graph_lift_regular_zeros {I κ ν : Type} [Fintype I] [Fintype κ] {n S : ℕ} {L L' : List (hasGraphSizeBound I)} {φ : ν → ComplexFunction I} (hE : Ext L φ L')
    (hL : ∀ f ∈ L, Condition f) (hφ : ∀ a, IsSmoothComplexFunction (φ a)) (e : Fin n × I ↪ κ) (r : (κ → ℝ) → Λ)
    (hr : ∀ i a, ∃ l : Λ →L[ℝ] ℂ, ∀ x, φ a (x ∘ fun j => e (i, j)) = l (r x)) {H : κ → hasGraphSizeBound κ} {P : Finset (κ → ℝ)}
    (hH : ∀ i, H i ∈ W (wittAdditionPullback e L') ^ S) (hP : ∀ p ∈ P, (∀ i, H i p = 0) ∧ PfaffianCounting.weightedSimplex H p) :
    ∃ F : (κ → ℝ) × Λ → κ → ℝ, IsPolyMap ((listFrame (wittAdditionPullback e L)).ext Λ) S F ∧ ContDiff ℝ 1 (fun x => F (x, r x)) ∧
      ∀ x ∈ P, x ∈ weightedSimplex univ (fun x => F (x, r x)) ∧ F (x, r x) = 0 := by
  have scaleChain := smooth_chart_of_smooth_generators (smooth_block_pullback e (L := L') fun f hf k => by
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    exacts [hL f u k, Complex.reCLM.contDiff.comp (hφ a k), Complex.imCLM.contDiff.comp (hφ a k)])
  have hSmooth := fun i => chart_fn_of_mem_span_pow S _ (hH i)
  obtain ⟨F, f1, f2⟩ := poly_map_pullback_exists (C := (listFrame (wittAdditionPullback e L)).ext Λ) (fun x => (x, r x)) 1 (by
    rintro _ (⟨i, rfl⟩ | u)
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩), fun _ _ => rfl⟩
    obtain ⟨i, f, hf, rfl⟩ := mem_block_pullback_iff.1 u
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inr (mem_block_pullback_iff.2 ⟨i, f, u, rfl⟩), rfl⟩), fun _ _ => rfl⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.reCLM.comp l, rfl⟩), fun x _ => congrArg Complex.re (h x)⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.imCLM.comp l, rfl⟩), fun x _ => congrArg Complex.im (h x)⟩)
    (degree_bound_of_coord_bounds (F := fun x i => H i x) hSmooth)
  refine ⟨F, one_mul S ▸ f1, ?_⟩
  simp only [← f2 _ trivial]
  exact ⟨contDiffOn_univ.1 (cont_diff_on_of_poly_map scaleChain (degree_bound_of_coord_bounds hSmooth)), fun x hx =>
    ⟨⟨trivial, (weighted_simplex_iff_injective_fderiv scaleChain hSmooth x).1 (hP x hx).2⟩, funext (hP x hx).1⟩⟩
end

theorem algebraic_extension_zero_bound : AlgebraicExtensionZeroBound := by
  intro I _ _ L L' c b ν _ φ q hb h hL hν hφ hq h0 hD hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := pow_four_le_two_pow (hb.trans h1)
  have s : S * S * 2 + S + S ≤ S ^ 4 := by
    nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  have scaleChain := smooth_chart_of_smooth_generators (smooth_block_pullback e hL)
  have hContDiff : ∀ w : Fin n × ν, ContDiff ℝ 1 fun x : κ → ℝ => φ w.2 (x ∘ fun j => e (w.1, j)) := fun w =>
    (hφ w.2 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  obtain ⟨F, f1, f2, hFBound⟩ := exists_graph_lift_regular_zeros hE hL hφ e (fun x (w : Fin n × ν) => φ w.2 (x ∘ fun j => e (w.1, j)))
    (fun i a => ⟨.proj (i, a), fun _ => rfl⟩) hH hP
  let D : Fin n × ν → Set (κ → ℝ) := fun w => (fun x => x ∘ fun j => e (w.1, j)) ⁻¹'
    {x | ∑ k ∈ Finset.range b, (k + 1) * q w.2 (k + 1) x * φ w.2 x ^ k ≠ 0}
  have hDOpen : ∀ w, IsOpen (D w) := fun w => isOpen_ne_fun (continuous_finset_sum _ fun k _ => (continuous_const.mul
    (contDiffOn_univ.1 (cont_diff_on_of_poly_map scaleChain (complex_degree_block_pullback e w.1 (hq w.2 (k + 1))))).continuous).mul ((hContDiff w).continuous.pow k))
    continuous_const
  obtain ⟨y, hy⟩ := (frequently_regular_fibres_dense_open rfl f2 (isOpen_iInter_of_finite hDOpen) (dense_iInter_of_isOpen hDOpen fun w => (hD w.2).preimage
    ((ContinuousLinearMap.pi fun j => (.proj (e (w.1, j)) : (κ → ℝ) →L[ℝ] ℝ)).isOpenMap
      (Injective.surjective_comp_right (e.injective.comp (Prod.mk_right_injective w.1))))) P hFBound isOpen_univ
    fun _ _ => trivial).exists
  have mul := (adjoint_pairs_proof _ ((listFrame (wittAdditionPullback e L)).ext (Fin n × ν → ℂ))).2.2.2.2.2.2
  have hPowMem : ∀ w k, IsPolyMap ((listFrame (wittAdditionPullback e L)).ext (Fin n × ν → ℂ)) k fun p => p.2 w ^ k := fun w k => by
    induction k with
    | zero => exact fun l => .congr (fun _ _ => congrArg l (pow_zero _)) (.const (l 1))
    | succ k ih => simpa only [pow_succ] using mul k 1 _ (fun p => p.2 w) ih fun l => .gen (Or.inr ⟨l.comp (.proj w), rfl⟩)
  refine (regular_graph_card_le_of_implicit scaleChain rfl (chart_zero_bound_of_tower_bound h hL e h1 h3 (2 ^ S) _ ?_) rfl (differentiable_pi.2 fun w => (hContDiff w).differentiable one_ne_zero)
    (p := fun p w => ∑ k ∈ Finset.range (b + 1), q w.2 k (p.1 ∘ fun j => e (w.1, j)) * p.2 w ^ k) (fun l => ?_)
    (fun x => funext fun w => h0 _ _) (poly_map_mono_degree f1 (by omega)) (fun x hx τ u => funext fun w => ?_) hy).trans ?_
  · have := Nat.mul_le_mul h3 (hν.trans h1)
    simp only [finrank_pi_fintype, Complex.finrank_real_complex, finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    omega
  · refine .congr (fun p _ => ?_) (chart_fn_finset_sum Finset.univ fun w => chart_fn_finset_sum Finset.univ fun k : Fin (b + 1) =>
      (mul b k _ _ (fun l => chart_fn_ext_fst (complex_degree_block_pullback e w.1 (hq w.2 k) l)) (hPowMem w k) (l.comp (.single ℝ (fun _ => ℂ) w))).mono (by omega))
    rw [← ContinuousLinearMap.sum_comp_single (L := l)]
    exact Finset.sum_congr rfl fun w _ => (congrArg _ (Finset.sum_range _)).trans (map_sum _ _ _)
  · have v := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (b + 1)) => ((((hasDerivAt_id (0 : ℝ)).smul_const (τ w)).const_add
      (φ w.2 (x ∘ fun j => e (w.1, j)))).fun_pow k).const_mul (q w.2 k (x ∘ fun j => e (w.1, j)))).unique
        (hasDerivAt_pi.1 u w)
    refine (mul_eq_zero.1 (Eq.trans ?_ v)).resolve_left (mem_iInter.1 hx.2 w)
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp [mul_assoc, mul_left_comm]
  · exact (slot_degree_mono le_rfl (max_le le_rfl (by omega))).trans (slot_degree_comp c 1 S).le

end GrowthBounds.RegularZeroBounds
