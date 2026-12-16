/- Reading edition
Introduces a seven-parameter record for curve interpolation, proves weight index and fiber
finiteness bounds, definability and countability of the interpolation condition, and
assembles these inputs into the curve interpolation statement.
-/

import P.Vojta.D.DefinablePlaneModelsWithCountableFibers
import P.SurfaceInequalities.F.FinalFrameExistenceAssembly

noncomputable section

namespace ArithmeticCore.Vojta

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers PlaneModelFibers
open BogomolovMiyaokaYauTheory.HasDefinableGraph (distortionFactor)
open scoped Classical

namespace CurveInterpolation

structure InterpolationParams where
  (g n n₀ n₁ N s M : ℕ)

instance : HasSize InterpolationParams := ⟨fun π => π.g + π.n + π.n₀ + π.n₁ + π.N + π.s + π.M⟩

theorem components2 {P : Type} [HasSize P] {ρ : P → InterpolationParams} (h : ShiftChainCondition ρ) : (ShiftChainCondition fun π => (ρ π).g) ∧ (ShiftChainCondition fun π => (ρ π).n) ∧
    (ShiftChainCondition fun π => (ρ π).n₀) ∧ (ShiftChainCondition fun π => (ρ π).n₁) ∧ (ShiftChainCondition fun π => (ρ π).N) ∧ (ShiftChainCondition fun π => (ρ π).s) ∧
    ShiftChainCondition fun π => (ρ π).M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.of_sz_le fun π => by simp only [sz, id]; omega

theorem weight_index_le {n₀ n₁ : ℕ} (w : auxiliaryWeights n₀ n₁) : w.1 ≤ 2 * n₀ + n₁ + 2 := by
  have := w.2
  simp only [auxiliaryWeights, Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem threePointWeights_fewOptimal {P : Type} [HasSize P] (n₀ n₁ : P → ℕ) : IsAdmissible8 fun π => auxiliaryWeights (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (ShiftChainCondition.const 5).of_le2 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Finset.card_le_five⟩

theorem weight_index_bounded {P : Type} [HasSize P] {n₀ n₁ : P → ℕ} (h₀ : ShiftChainCondition n₀) (h₁ : ShiftChainCondition n₁)
    (w : ∀ π, auxiliaryWeights (n₀ π) (n₁ π)) : ShiftChainCondition fun π => (w π).1 :=
  ShiftChainCondition.of_le2 (g := fun π => 2 * n₀ π + n₁ π + 2) (by fun_prop) fun π => weight_index_le (w π)

theorem pointedCurveIndex_fewOptimal {P : Type} [HasSize P] {g n₀ n₁ : P → ℕ} (hg : ShiftChainCondition g) (h₀ : ShiftChainCondition n₀) (h₁ : ShiftChainCondition n₁) :
    IsAdmissible8 fun π => PointedCurveExistence (g π) (n₀ π) (n₁ π) := by
  refine (threePointWeights_fewOptimal n₀ n₁).sigma2 (.fin ?_)
  have := weight_index_bounded (P := Σ π, auxiliaryWeights (n₀ π) (n₁ π)) (h₀.comp (.sigma2 .id')) (h₁.comp (.sigma2 .id')) fun p => p.2
  exact ((ShiftChainCondition.const 2).mul this).sub2.mul (hg.comp (.sigma2 .id')).sub2

abbrev CoordIndex (π : InterpolationParams) : Type := Box π.n ⊕ Fin π.s ⊕ Fin π.M ⊕ PointedCurveExistence π.g π.n₀ π.n₁ × Fin π.M

def MatchesPlaceEvaluations (π : InterpolationParams) {k K : Type} [Field k] [Field K] [Algebra k K] (y : CoordIndex π → k) (X : Frame k K)
    (f : PointedCurveExistence π.g π.n₀ π.n₁ → K) : Prop := IsSmallOrPlaceValue π.N X (fun i => y (.inr (.inl i))) ∧ ∃ Q,
  EnumeratesPlacesWithValues X (fun i => y (.inr (.inl i))) π.N (fun j => y (.inr (.inr (.inl j)))) Q ∧
    ∀ t, y (.inr (.inr (.inr t))) = (Q t.2).val (f t.1)

def HoldsAbove (π : InterpolationParams) (y : CoordIndex π → ℂ) (C : PlaneCurveField) : Prop := ∃ X e,
  IsNormalizedFrameData π.g π.n₀ π.n₁ π.N π.N C.z X (fun i => y (.inr (.inl i))) e ∧ MatchesPlaceEvaluations π y X fun j => e j.1 j.2

theorem holdsAbove_definable (gadget : EffectiveFormInputs) (wl : CurveDefinabilityRules) (Γ : GaussianRayAgreement) (ρ : Γ.P → InterpolationParams) (y : ∀ π, Γ.X π → CoordIndex (ρ π) → ℂ) (C)
    (h : ShiftChainCondition ρ) (hy : IsDefinableFamily Γ (fun π => CoordIndex (ρ π)) y) (hC : UniformlyFilteredDefinable Γ C) :
    UniformlyDefinable Γ fun π x => HoldsAbove (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, h₀, h₁, hN, hs, hM⟩ := components2 h
  refine wl.definable_exists_frame_family (R := fun π x X f => MatchesPlaceEvaluations (ρ π) (y π x) X f) hC hs (sub2 hy fun _ i => .inr (.inl i)) hg h₀ h₁ hN
    fun Γ' τ X e hX he _ => ?_
  have p : BasePointFreePencilTrick Γ' (τ.pullback5 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.components2, sub2 (hy.pull τ) fun _ i => .inr (.inl i)⟩
  refine gadget.defs.and (wl.exact p (hN.comp τ.components2)) (gadget.pl.ex p.cur (.fin (hM.comp τ.components2)) fun Γ'' υ Q hQ => ?_)
  have t := τ.components2.comp υ.components2
  have hy' := (hy.pull τ).pull υ
  exact gadget.defs.and (definable_place_enumeration gadget wl (pull p υ) (hN.comp t) (hM.comp t) (sub2 hy' fun _ j => .inr (.inr (.inl j))) hQ)
    (definable_place_value_table gadget (p.cur.pull υ) (pointedCurveIndex_fewOptimal (hg.comp t) (h₀.comp t) (h₁.comp t)) (.fin (hM.comp t))
      (sub2 hy' fun _ j => .inr (.inr (.inr j))) hQ (he.pull υ))

theorem holdsAbove_countable_fibers (hFiniteCover4 : DirectionalRigidity) (π : InterpolationParams) (C : PlaneCurveField) : HasUniformBoxBound .inl fun y => HoldsAbove π y C := fun c => by
  obtain ⟨r1, r2⟩ := hFiniteCover4 ℂ C.K C.z π.g π.n₀ π.n₁ π.N π.s
  refine (r1.biUnion fun X _ => (r2 X).1.biUnion fun b _ => ((r2 X).2 b).biUnion fun f _ =>
    (countable_tuples_with_range (progressionPlaces X b π.N) π.M).image fun Q => (Sum.elim c (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
      fun t => (Q t.2).val (f t.1))) : CoordIndex π → ℂ)).mono ?_
  rintro y ⟨⟨X, e, h1, h2, Q, h3, h4⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  refine Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion h2 (Set.mem_biUnion ⟨e, h1, rfl⟩ ⟨Q, h3.1, ?_⟩))
  funext v
  rcases v with t | t | t | t
  exacts [rfl, rfl, (h3.2 t).symm, (h4 t).symm]

def hLip2 (π : InterpolationParams) (τ : ValuedPoint (CoordIndex π)) : ℝ := ⨆ w : auxiliaryWeights π.n₀ π.n₁,
  distortionFactor τ.v (Matrix.of fun i j => τ.φ (.inr (.inr (.inr (⟨w, i⟩, j)))))
    (wt τ.v (fun i => τ.φ (.inr (.inl i))) (fun j => τ.φ (.inr (.inr (.inl j)))) w)

theorem weightedHeightRatio_ratio_form (gadget : EffectiveFormInputs) (mm : matrixHeightRatioRules) (ratioRule : weightRatioRule) : IsRatioOfValuationSuprema CoordIndex hLip2 := by
  refine (gadget.mon.many (threePointWeights_fewOptimal InterpolationParams.n₀ InterpolationParams.n₁) fun P _ ρ h w => ?_).1
  obtain ⟨hg, -, h₀, h₁, -, hs, hM⟩ := components2 h
  have hw := weight_index_bounded h₀ h₁ w
  exact (mm P (fun π => CoordIndex (ρ π)) (fun π => Fin (ρ π).M) (fun π => dim (ρ π).g (w π)) _ _
    (((ShiftChainCondition.const 2).mul hw).sub2.mul hg.sub2) (.fin hM) (fun P' _ υ _ j => gadget.alg.atom _) fun P' _ υ t j =>
      ratioRule P' (fun π => CoordIndex (ρ (υ π))) _ _ (fun π => w (υ π)) (fun _ i => .inr (.inl i)) (fun _ i => .inr (.inr (.inl i)))
        j (hs.comp t) (hw.comp t)).2.1

theorem localCondition_of_mul_distortionFactor_le_one (hBox12 : HasDefinableGraph.BoxEstimates) (hInputs4 : PointBounds2) {K : Type} [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]
    {X : Frame Qbar K} {s L w M r : ℕ} {b : Fin s → Qbar} {Q : Fin M → Place5 Qbar K} {f : Fin r → K} (hb : GoodReductionData X b)
    (hw : 0 < w) (hL : IsEvaluationBound X s w L) (hQ : Set.range Q = progressionPlaces X b L) (hf : IsSectionBasis X w f) {v : AbsoluteValue Qbar ℝ}
    (hWitness : IsNonarchimedean v) (hu : v (L.factorial : Qbar) = 1) {m : ℝ} (hm : 0 < m)
    (h : m * distortionFactor v (evaluationMatrix3 Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ 1) : LocalCondition2 v X b w f (-Real.log m) := by
  refine ⟨hf.2, fun c => ?_⟩
  obtain ⟨p1, -, p2⟩ := hInputs4 Qbar K X s b hb L w M Q r f hw hL hQ (IsSectionBasis.mem_of_inputs hf)
  have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) w j := by
    obtain ⟨c, h, h'⟩ := (p2 v).1 j
    exact h' ▸ v.pos h
  have le : distortionFactor v (evaluationMatrix3 Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ Real.exp (-Real.log m) := by
    rwa [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
  obtain ⟨d1, d2⟩ := (hBox12.coeff_bounds Qbar (Fin M) _ v _ _ hWitness fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    (((hBox12.augmentedJacobian4 Qbar (Fin M) _ (evaluationMatrix3 Q f)).2 v _ fun j => (pos j).le).2.2.2.2 (p1 hf.1) pos) c
  rw [(p2 v).2 hWitness hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end CurveInterpolation

open CurveInterpolation in
theorem curve_interpolation_of_inputs : curveInterpolationStatement := by
  intro ⟨k, _, evalData, hp, hBox12, sp⟩ gadget wl hFiniteCover4 ⟨c, hBallBound, hPullBound⟩ en li mm ratioRule
  have re := consequence_of_power_relation k.saturated_of_lift_base evalData.exists_order_set_card_eq_finrank
  have hInputs4 := point_bounds_of_integral_inputs k.saturated_of_lift_base evalData.init3 re (weighted_norm_lower_bound_holds k.saturated_of_lift_base evalData re)
    (valued_estimate_of_regular k.saturated_of_lift_base evalData evalData.growth6 (coeff_valuation_estimate_holds evalData.poly) re)
  have hLiftSpec := independent_sections_of_frame_transfer sp (linear_conditions_avoided_triples hBox12.augmentedJacobian4 (second_input_of_power_relation k.saturated_of_lift_base evalData.exists_order_set_card_eq_finrank re) (germ_uniqueness_generic_roots k.saturated_of_lift_base evalData evalData.growth6 re))
    (eventually_normalized_frame_data sp)
  obtain ⟨-, pairMap, -, -, -, hPairProp, -⟩ := components2 (P := InterpolationParams) .id'
  obtain ⟨d, hdSpec⟩ := uniform_box_bound_of_plane_model_fibers gadget wl (V := CoordIndex) pairMap (fun _ => .inl) (fun _ t => t) HoldsAbove (holdsAbove_definable gadget wl) (holdsAbove_countable_fibers hFiniteCover4)
  obtain ⟨c₁, t₁, h₁⟩ := gadget.height InterpolationParams CoordIndex _ _ _ (few_optimal_box pairMap) d hdSpec (fun π => Fin π.s)
    (fun π τ i => τ.φ (.inr (.inl i))) ⟨.fin hPairProp, gadget.alg.atom _⟩
  obtain ⟨c₂, t₂, h₂⟩ := gadget.clear InterpolationParams CoordIndex _ _ _ (few_optimal_box pairMap) d hdSpec _ (weightedHeightRatio_ratio_form gadget mm ratioRule)
  obtain ⟨B, hBCond, hBAux, hB⟩ := (t₁.nat_cast_real.real_add t₂.abs2).bound
  refine ⟨fun p => c p.2, fun p => B (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 + c p.2 + c p.2 +
    c p.2 * c p.2 * (c p.2 + 1) * c p.2), by fun_prop, by fun_prop, fun g n n₀ n₁ hg h₀ h₁' =>
      ⟨_, _, rfl, rfl, Nat.cast_nonneg _, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  obtain ⟨X, s, b, e, hex, hf⟩ := hPullBound K C.z C.G g n n₀ n₁ _ C.coeff_bounds2 hK hg h₀ h₁' le_rfl
  simp only
  set N := c (n, n₀, n₁)
  obtain ⟨M, hM, Q, hQ⟩ := en Qbar K X s b hf.branch N
  obtain ⟨σ, C', j, X', hCPrime, hz, hx, hl, hσ, hm, he⟩ := li K C.z X C.coeff_bounds2.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j X.x := .of_forall fun _ => hx
  let π : InterpolationParams := ⟨g, n, n₀, n₁, N, s, M⟩
  let y : CoordIndex π → Qbar := Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
    fun t => (Q t.2).val (e t.1.1 t.1.2)))
  obtain ⟨_, e1, e2, hTailEst⟩ := ((eventually_normalized_frame_data sp _ _ _ _ _ _ _ _ hl X (fun _ => X') _ hX hσ g n₀ n₁ N N C.z s b e hf).and
    ((eventually_range_points_eq sp hl hσ (X := fun _ => X') hX hQ).and (eventually_eval_coordinate_map hσ (X := fun _ => X') hX Q))).exists
  have hR : ∃ C₁ : PlaneCurveField, C₁.HasBoundedRelation3 (2 * n) ∧ ImportedModel (fun t => (σ ∘ y) (.inl t)) C₁.z ∧ HoldsAbove π (σ ∘ y) C₁ :=
    ⟨C', (hm n _ (imported_model_of_bounded_plane_presentation C.coeff_bounds2)).2, (hm n _ (imported_model_of_bounded_plane_presentation C.coeff_bounds2)).1, X', fun w i => j (e w i), hz ▸ e1, he N s b hex,
      fun i => hCPrime (Q i), ⟨e2, fun i => (congrFun hTailEst i).symm⟩,
        fun t => (hσ.val (Q t.2) (e t.1.1 t.1.2)).exists.choose_spec.symm⟩
  obtain ⟨r1, r2⟩ := hLiftSpec n F K C g n₀ n₁ N N X s b e hf fun i => (hex i).imp_left fun ⟨m, _, h⟩ => ⟨m, h⟩
  obtain ⟨u1, huSpec⟩ := coeff_height_nonneg_le hp C (box (n := n))
  have hc := hf.card
  have hA : (c₁ π : ℝ) + |c₂ π| ≤ B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (hBAux ?_)))
    have : s * s * (N + 1) * indexWeight X ≤ N * N * (N + 1) * N := by gcongr <;> omega
    show g + n + n₀ + n₁ + N + s + M ≤ _
    omega
  have le (A : ℝ) (hC : A ≤ c₁ π + |c₂ π|) : A * (ht (y ∘ .inl) + 1) ≤
      B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) * (C.H + 1) :=
    mul_le_mul (hC.trans hA) (add_le_add_left huSpec 1) (add_nonneg u1 zero_le_one) (Nat.cast_nonneg _)
  obtain ⟨m, m1, hmCond, hmSpec⟩ := h₂ π σ y hR F fun t => C.rat _
  refine ⟨N, X, s, b, e, hf, hf.branch, hc, hf.ne, r1, r2,
    (h₁ π σ y .trivial hR).1.trans (le _ (le_add_of_nonneg_right (abs_nonneg _))), m, m1,
    hmCond.trans (mul_le_mul_of_nonneg_left (le _ ((le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      (Nat.cast_nonneg _)), fun v hWitness hu w hw => ?_⟩
  have hw' := mem_weights_bounds h₀ h₁' hw
  refine localCondition_of_mul_distortionFactor_le_one hBox12 hInputs4 hf.branch (by omega) (hf.vanishing_weights.1.mono hw'.2) hQ (hf.basis w hw).1 hWitness hu
    (v.pos (Nat.cast_ne_zero.2 m1)) (le_trans (mul_le_mul_of_nonneg_left ?_ (v.nonneg _)) (hmSpec v hWitness))
  exact le_ciSup (f := fun w : auxiliaryWeights n₀ n₁ => distortionFactor v (evaluationMatrix3 Q (e w)) (wt v b (fun j => (Q j).val X.x) w))
    (Set.finite_range _).bddAbove ⟨w, hw⟩

end ArithmeticCore.Vojta
