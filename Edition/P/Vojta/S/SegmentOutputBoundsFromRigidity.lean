/- Reading edition
Defines when coordinates admit a curve model of controlled degree, derives level-four
rigidity for three height components, and combines these with weighted lower bounds to
prove a uniform segment output bound.
-/

import P.Vojta.D.DualFrameCoordinateDefinability

noncomputable section

namespace ArithmeticCore.Vojta

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers PlaneModelFibers BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities
open BogomolovMiyaokaYauTheory.HasDefinableGraph (valuationToAbsoluteValue)
open scoped Classical

namespace SegmentOutputBound2

def hasCurveModel (π : DualCoordinateParameters) (y : CoordIndex π → ℂ) : Prop :=
  ∃ C : PlaneCurveField, C.HasBoundedRelation3 (2 * π.n) ∧ ImportedModel (fun t => y (.inl (.inl t))) C.z ∧ HoldsAbove π y C

theorem exists_level_four_rigidity_for_rows (interpTreeBounds : HasDefinableGraph.BoxEstimates) {g s M : ℕ} (z : FrameEvaluationMatrices Qbar g s M) : (∃ Z V, HasNormalizedPlaceSum Z (fun v => z.hSecondRow v) V) ∧
    (∃ Z V, HasNormalizedPlaceSum Z (fun v => z.logGap v) V) ∧ ∃ Z V, HasNormalizedPlaceSum Z (fun v => z.parameterExtension v) V := by
  obtain ⟨t₁, t₂, t₃⟩ := z.logDefects_definable interpTreeBounds (offdiag_height_bound_of_box_estimates interpTreeBounds (log_ratio_definability_holds interpTreeBounds))
  have h {f} (hf : HasDefinableGraph.IsLogRatioDefinable ⊤ f) := (eventually_exists_level_rigidity interpTreeBounds (U := pure ()) (φ := fun _ => RingHom.id Qbar) (a := Empty.elim)
    (EventuallyRingHom2.of_ringHom _ (B := fun _ => Qbar) fun _ => RingHom.id Qbar)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) hf).exists.choose_spec
  exact ⟨h t₁, h t₂, h t₃⟩

theorem le (hDirections : AuxiliaryHypotheses) (gadget : EffectiveFormInputs) (wl : CurveDefinabilityRules) (hRigid2 : DirectionalRigidity) (tt : frameGramLogRatioRule) (pointBounds5 : PointBounds2) (n₁ n₂ n₃ : ℕ → ℤ)
    (t₁ : ShiftChainCondition fun g => (n₁ g : ℝ)) (t₂ : ShiftChainCondition fun g => (n₂ g : ℝ)) (t₃ : ShiftChainCondition fun g => (n₃ g : ℝ))
    (h : ∀ (L : Subfield ℂ) (t : ℂ), FunctionFieldBase L t → ∀ (g s M N : ℕ) (C : PlaneCurveField) (D : FrameEvaluationData ℂ C.K g s M), D.IsWellFormed N →
      IsAdmissiblePlaceFunction (fun β : NormalizedPlace L t => D.evaluationMatrices.parameterExtension (valuationToAbsoluteValue β.1)) → 0 ≤ n₁ g * mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.hSecondRow (valuationToAbsoluteValue β.1)) +
        n₂ g * mean2 (fun β : NormalizedPlace L t => D.evaluationMatrices.logGap (valuationToAbsoluteValue β.1)) + n₃ g * mean2 fun β : NormalizedPlace L t => D.evaluationMatrices.parameterExtension (valuationToAbsoluteValue β.1)) :
    ∃ C : DualCoordinateParameters → ℝ, ShiftChainCondition C ∧ ∀ π, 0 < π.ε → ∀ (σ : Qbar →+* ℂ) (y : CoordIndex π → Qbar), hasCurveModel π (σ ∘ y) →
      ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, HasNormalizedPlaceSum Z₁ (fun v => ((coordinateSelectors π).map y).hSecondRow v) V₁ →
        HasNormalizedPlaceSum Z₂ (fun v => ((coordinateSelectors π).map y).logGap v) V₂ → HasNormalizedPlaceSum Z₃ (fun v => ((coordinateSelectors π).map y).parameterExtension v) V₃ →
          -(π.ε * ht (y ∘ .inl) + C π) ≤ n₁ π.g * V₁ + n₂ π.g * V₂ + n₃ π.g * V₃ := by
  obtain ⟨k, -, valBounds, hp, interpTreeBounds, -⟩ := hDirections
  obtain ⟨tg, ofFunction, -, paramSBounded, paramMBounded, hWitness2⟩ := components2 (P := DualCoordinateParameters) .id'
  obtain ⟨d, hDimWitness⟩ := uniform_box_bound_of_plane_model_fibers gadget wl (V := CoordIndex) ofFunction (fun _ => .inl) (fun _ => .inl) HoldsAbove (tower_submodules_holds_above gadget wl) (uniform_box_bound_holds_above pointBounds5 hRigid2)
  obtain ⟨u₁, hMidFactor, u₃⟩ := tt DualCoordinateParameters CoordIndex _ _ _ coordinateSelectors tg paramSBounded paramMBounded
  have hDefinable10 {f} (hf : IsLogRatioDefinable CoordIndex f) {n : ℕ → ℤ} (t : ShiftChainCondition fun g => (n g : ℝ)) : IsLogRatioDefinable CoordIndex fun π τ => n π.g * f π τ :=
    gadget.trop.smul (fun _ => 1) hf (t.comp tg) (.const 1) fun π => ⟨one_ne_zero, n π.g, by simp⟩
  obtain ⟨C, hTransferC, hC⟩ := gadget.transfer DualCoordinateParameters CoordIndex _ _ _ ((few_optimal_box ofFunction).sum2 (.fin paramSBounded)) d hDimWitness _ DualCoordinateParameters.ε
    (gadget.trop.add (gadget.trop.add (hDefinable10 u₁ t₁) (hDefinable10 hMidFactor t₂)) (hDefinable10 u₃ t₃)) hWitness2
  refine ⟨C, hTransferC, fun π hε σ y hy Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, hDataZ⟩ := exists_ext_supporting_finset hp (Finset.univ.image y ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := product_formula_axioms_holds valBounds.init3 hp E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => hDataZ x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => hDataZ x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => hDataZ x (by simp [hx])
  have h1 := (hC π hε (fun L t hB x ⟨C, _, _, X, e, hf, Q, hQ⟩ => by
    obtain ⟨D, ok, e, -⟩ := hQ.exists_compatible_data hf
    obtain ⟨h₁, h₂, h₃⟩ := D.evaluationMatrices.logDefects_definable interpTreeBounds (offdiag_height_bound_of_box_estimates interpTreeBounds (log_ratio_definability_holds interpTreeBounds))
    have tr := interpTreeBounds.trop ℂ ⊤
    have m := (k.degreeSub.mean L ℂ t hB).linear2
    have hDefinable9 := (interpTreeBounds.area_mean_value_inequalities2 ℂ L ℂ t hB (RingHom.id ℂ)).1 ⊤
    have e1 := m.add _ _ (hDefinable9 _ (tr.add _ _ (tr.int _ (n₁ π.g) h₁) (tr.int _ (n₂ π.g) h₂))) (hDefinable9 _ (tr.int _ (n₃ π.g) h₃))
    have e2 := m.add _ _ (hDefinable9 _ (tr.int _ (n₁ π.g) h₁)) (hDefinable9 _ (tr.int _ (n₂ π.g) h₂))
    simp only [e]
    exact (h L t hB _ _ _ _ C D ok (hDefinable9 _ h₃)).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _
      (m.smul (n₁ π.g) _ (hDefinable9 _ h₁)) (m.smul (n₂ π.g) _ (hDefinable9 _ h₂)))) (m.smul (n₃ π.g) _ (hDefinable9 _ h₃)))).symm) σ y hy E T
    fun c => hDataZ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ (n₁ π.g) b₁).1 (s2 _ (n₂ π.g) b₂).1
  rw [(s1 _ _ d1 (s2 _ (n₃ π.g) b₃).1).2.1, d2, (s2 _ (n₁ π.g) b₁).2, (s2 _ (n₂ π.g) b₂).2, (s2 _ (n₃ π.g) b₃).2,
    c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

theorem exists_uniform_epsilon_height_bound (hDirections : AuxiliaryHypotheses) (gadget : EffectiveFormInputs) (boxData2 : BranchNormAgreement) (frameSlope : ActiveKeysBounded.FrameSlopeInequality) (wronskian8 : ActiveKeysBounded.WronskianCondition) (activeIndex : ActiveKeysBounded.ApproximateDeterminantBound) (wl : CurveDefinabilityRules)
    (hRigid2 : DirectionalRigidity) (en : placeEnumerationBound) (li : Lift) (tt : frameGramLogRatioRule) : ∃ B : ℕ → ℕ, ShiftChainCondition B ∧ ∀ (g n N s : ℕ) (A₀ ε : ℝ), 0 < ε →
      ∀ c : UniformBoundInstance g n N s A₀, JointGridVolumeBound g (33 * N ^ 2) c.X c.b
        (ε * ht c.a + B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹)) := by
  have ⟨k, no, valBounds, hp, interpTreeBounds, sp⟩ := hDirections
  have re := consequence_of_power_relation k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank
  have pointBounds5 := point_bounds_of_integral_inputs k.saturated_of_lift_base valBounds.init3 re (weighted_norm_lower_bound_holds k.saturated_of_lift_base valBounds re)
    (valued_estimate_of_regular k.saturated_of_lift_base valBounds valBounds.growth6 (coeff_valuation_estimate_holds valBounds.poly) re)
  have hPrimeStep := product_formula_axioms_holds valBounds.init3 hp
  have hDecode := branch_estimate_of_jet_index k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank interpTreeBounds.augmentedJacobian4
  obtain ⟨C₁, t₁, h₁⟩ := le hDirections gadget wl hRigid2 tt pointBounds5 (fun g => 4 - 5 * g) (fun g => g) (fun _ => 0)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (.const _) fun L t hB g s M N C D ok hDefinable9 =>
      (weighted_first_moment_nonneg k boxData2 interpTreeBounds sp re pointBounds5 activeIndex hB ok no (volume_axioms_of_box_and_points k.degreeSub boxData2 interpTreeBounds pointBounds5) frameSlope hDefinable9).1
  obtain ⟨C₂, t₂, h₂⟩ := le hDirections gadget wl hRigid2 tt pointBounds5 (fun g => -(2 * g + 1)) (fun g => 2 * g + 1) (fun g => 1 - g)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (by push_cast; fun_prop) fun L t hB g s M N C D ok hDefinable9 =>
      (weighted_first_moment_nonneg k boxData2 interpTreeBounds sp re pointBounds5 activeIndex hB ok no (volume_axioms_of_box_and_points k.degreeSub boxData2 interpTreeBounds pointBounds5) frameSlope hDefinable9).2
  obtain ⟨B, hBoundPos2, hBoundMid, hB⟩ := (t₁.real_max t₂).bound
  refine ⟨B, hBoundPos2, fun g n N s A₀ ε hε c => ?_⟩
  have hf := c.fixed
  have hCardApply := vanishing_weights hf.card
  obtain ⟨M, hM, Q, hQ⟩ := en Qbar c.K c.X s c.b hf.branch (33 * N ^ 2)
  obtain ⟨⟨_, b₁⟩, hw⟩ := exists_section_bases_of_genus_ge_two sp c.X hf.genus2 hf.low.1
  have nm := matched_generated_of_point_bounds interpTreeBounds.augmentedJacobian4 pointBounds5
  obtain ⟨σ₁, A₁, f₁, d₁⟩ := exists_dual hf.branch one_pos (hCardApply.mono (by omega)) hQ nm b₁
  obtain ⟨σ₂, A₂, f₂, d₂⟩ := exists_dual hf.branch two_pos (hCardApply.mono (by omega)) hQ nm (hw 2 le_rfl).choose_spec
  obtain ⟨σ₃, A₃, f₃, d₃⟩ := exists_dual hf.branch (by omega) (hCardApply.mono (by omega)) hQ nm (hw 7 (by omega)).choose_spec
  obtain ⟨σ₄, A₄, f₄, hBranchFour⟩ := exists_dual hf.branch (by omega) (hCardApply.mono (by omega)) hQ nm (hw 17 (by omega)).choose_spec
  let π : DualCoordinateParameters := ⟨g, n, N, s, M, ε, σ₁, σ₂, σ₃, σ₄⟩
  let y : CoordIndex π → Qbar :=
    Sum.elim c.a (Sum.elim (fun j => (Q j).val c.X.x) (Sum.elim (Sum.elim A₁ A₂) (Sum.elim A₃ A₄)))
  obtain ⟨σ, C', j, X', hLiftData, hz, hx, hl, hσ, hm, -⟩ := li c.K c.C.z c.X c.C.coeff_bounds2.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j c.X.x := .of_forall fun _ => hx
  obtain ⟨_, e1, e2, hCombined⟩ := ((eventually_normalized_frame_data sp _ _ _ _ _ _ _ _ hl c.X (fun _ => X') _ hX hσ g 2 2 N N c.C.z s c.b c.e hf).and
    ((eventually_range_points_eq sp hl hσ (X := fun _ => X') hX hQ).and (eventually_eval_coordinate_map hσ (X := fun _ => X') hX Q))).exists
  have hg : 2 ≤ genus2 Qbar c.K := hf.low.1.trans_eq hf.genus2.symm
  have hR : hasCurveModel π (σ ∘ y) := ⟨C', (hm n _ (imported_model_of_bounded_plane_presentation c.C.coeff_bounds2)).2, (hm n _ (imported_model_of_bounded_plane_presentation c.C.coeff_bounds2)).1, X',
    fun w i => j (c.e w i), hz ▸ e1, fun i => hLiftData (Q i), ⟨e2, fun i => (congrFun hCombined i).symm⟩,
    ⟨_, d₁.lift one_pos sp hx hl hσ hg⟩, ⟨_, d₂.lift two_pos sp hx hl hσ hg⟩, ⟨_, d₃.lift (by omega) sp hx hl hσ hg⟩,
    _, hBranchFour.lift (by omega) sp hx hl hσ hg⟩
  obtain ⟨D, ok, e, hDecomp⟩ := HasDualPlaceData.exists_compatible_data (π := π) (y := y) hf ⟨⟨hQ, fun _ => rfl⟩, ⟨_, d₁⟩, ⟨_, d₂⟩, ⟨_, d₃⟩, _, hBranchFour⟩
  obtain ⟨⟨Z₁, V₁, a₁⟩, ⟨Z₂, V₂, a₂⟩, Z₃, V₃, a₃⟩ := exists_level_four_rigidity_for_rows interpTreeBounds ((coordinateSelectors π).map y)
  have c1 : -(ε * ht c.a + C₁ π) ≤ (4 - 5 * g : ℤ) * V₁ + (g : ℤ) * V₂ + (0 : ℤ) * V₃ :=
    h₁ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  have c2 : -(ε * ht c.a + C₂ π) ≤ (-(2 * g + 1) : ℤ) * V₁ + (2 * g + 1 : ℤ) * V₂ + (1 - g : ℤ) * V₃ :=
    h₂ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  push_cast at c1 c2
  have hA : max (C₁ π) (C₂ π) ≤ B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (hBoundMid ?_)))
    have hc := hf.card
    have : s * s * (33 * N ^ 2 + 1) * indexWeight c.X ≤ N * N * (33 * N ^ 2 + 1) * N := by gcongr <;> omega
    show g + n + N + s + M + sz ε⁻¹ ≤ _
    omega
  rw [e] at a₁ a₂ a₃
  rw [← hDecomp, show c.b = D.b from congrArg FrameEvaluationMatrices.b e]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T hDataZ => ?_⟩,
    ⟨_, _, Z₂, ok.secondForm.1, ok.secondForm.2, fun E _ _ _ T hDataZ => ?_⟩, by linarith [le_max_left (C₁ π) (C₂ π)],
    by linarith [le_max_right (C₁ π) (C₂ π)], fun E _ _ _ T S y hDataZ hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (hDecode Qbar _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.vanishing_weights.mono (by omega)) ok.progressionPlaces (IsSectionBasis.mem_of_inputs ok.one) v))) (a₁ E T hDataZ).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (hDecode Qbar _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.vanishing_weights.mono (by omega)) ok.progressionPlaces (IsSectionBasis.mem_of_inputs ok.secondForm) v))) (a₂ E T hDataZ).2
  · exact (Finset.sum_le_sum fun v hVMem => box_bound_le_step_defect k.saturated_of_lift_base re pointBounds5 interpTreeBounds.augmentedJacobian4 hDecode sp wronskian8 ok _ ((hPrimeStep E T).1 v) (hy v hVMem)).trans
      ((sum_finite_places_le_layout_total T (a₃ E T hDataZ).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T hDataZ).2)

end SegmentOutputBound2

theorem segment_output_bound : finalAssemblyStatement := by
  intro hDirections gadget boxData2 frameSlope wronskian8 activeIndex wl hRigid2 en li tt ⟨c, c₀, hSizeData, t₀, hS⟩
  obtain ⟨B, hBoundPos2, hB⟩ := SegmentOutputBound2.exists_uniform_epsilon_height_bound hDirections gadget boxData2 frameSlope wronskian8 activeIndex wl hRigid2 en li tt
  have hp := hDirections.place
  have hMeasInv : ShiftChainCondition fun p : ℕ × ℕ × RealWithInverse => p.2.2.val⁻¹ := .bounded_val_inv (by fun_prop)
  refine ⟨fun p => c (p.1, p.2, 2, 2), fun p => c₀ (p.1, p.2, 2, 2), fun p => p.2.2.val + B (p.1 + p.2.1 +
    c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) * c (p.1, p.2.1, 2, 2) *
      (33 * c (p.1, p.2.1, 2, 2) ^ 2 + 1) * c (p.1, p.2.1, 2, 2) + sz (((((p.2.1 + 1) * (p.2.1 + 1) +
        c (p.1, p.2.1, 2, 2) : ℕ) : ℝ) * (c₀ (p.1, p.2.1, 2, 2) + 1) + 1) * p.2.2.val⁻¹)), by fun_prop, by fun_prop,
    ShiftChainCondition.real_add (by fun_prop) (hBoundPos2.comp (ShiftChainCondition.add (by fun_prop) (ShiftChainCondition.real_mul (by fun_prop) hMeasInv).size)).nat_cast_real,
    fun g n hg => ?_⟩
  obtain ⟨N, A₀, hN, h₀, hA, hS⟩ := hS g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, hN, h₀, fun ε hε => ⟨_, rfl, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  simp only [← hN, ← h₀]
  obtain ⟨L, X, s, b, e, hf, hDefinable10⟩ := hS F K C hK
  set κ : ℝ := (((n + 1) * (n + 1) + N : ℕ) : ℝ) * (A₀ + 1) with hκ
  have hKappaNonneg : 0 ≤ κ := by positivity
  let z : UniformBoundInstance g n N s A₀ := ⟨F, K, C, X, b, e, hf.top, hDefinable10.height⟩
  have h1 := hB g n N s A₀ (ε / (κ + 1)) (by positivity) z
  rw [inv_div, div_eq_mul_inv (κ + 1)] at h1
  have h3 : 0 ≤ C.H := height_nonneg25 hp _
  have h4 := height_tuple_le_card_mul hp (product_formula_axioms_holds hDirections.val.init3 hp) _ z.a ((A₀ + 1) * (C.H + 1)) (by
    rintro (t | t)
    · exact ((height_singleton_le hp (fun t => C.G.coeff (box t)) t).trans (coeff_height_nonneg_le hp C box).2).trans (by nlinarith)
    · exact ((height_singleton_le hp b t).trans hDefinable10.height).trans (by nlinarith))
  replace h4 : ht z.a ≤ κ * (C.H + 1) := by
    rw [hκ, mul_assoc]
    refine h4.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
    simpa using le_of_add_le_right hDefinable10.card
  have h5 : ε / (κ + 1) * ht z.a ≤ ε * (C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h1.mono (add_le_add_left h5 _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨hDefinable10.branch, ⟨hDefinable10.branch.inj, hDefinable10.ne, hDefinable10.stability_of_bounds⟩, hDefinable10.rat.1, hDefinable10.card⟩, hDefinable10.height, h1, h2,
    by linarith, fun E _ _ _ T S y hDataZ hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y hDataZ hy) (by linarith)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end ArithmeticCore.Vojta
