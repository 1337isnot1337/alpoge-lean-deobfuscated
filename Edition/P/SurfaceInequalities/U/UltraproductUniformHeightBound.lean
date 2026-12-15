/- Reading edition
Transfers well-formed data through ultraproducts, sums finite place contributions, and
combines moment inequalities to prove uniform segment bounds with ε times height plus a
constant.
-/

import P.SurfaceInequalities.D.DefinabilityAndBoxBoundComparison
import P.SurfaceInequalities.F.FinalFrameExistenceAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities

open Module ValuedFunctionFields HasDefinableGraph HasBoundedFibers CyclicGraphData Coordinates4 Filter IntermediateField NumberField
open scoped Classical

variable {g s M N : ℕ}

theorem FrameEvaluationData.push_wellFormed_eventually (sp : HasBoundedFibers.BoxEstimates) {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀]
    [Field F₀] [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀]
    [∀ i, IsCurveFunctionField k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hl : EventuallyGeneratingHom U φ Φ) {σ : ∀ i, Place5 k₀ F₀ → Place5 k (F i)}
    (hσ : PlaceSpecialization2 U φ Φ σ) {X : ∀ i, Frame k (F i)} {D : FrameEvaluationData k₀ F₀ g s M} (hX : ∀ᶠ i in U, (X i).x = Φ i D.X.x)
    (h : D.IsWellFormed N) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).IsWellFormed N ∧
      (D.push (X i) (φ i) (Φ i) (σ i)).evaluationMatrices = D.evaluationMatrices.map (φ i) := by
  have hSpecAt (w) := (sp.forms2 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ w).2 (h.genus2 ▸ h.two)
  filter_upwards [eventually_extension_map hσ D.Q D.f₁, eventually_extension_map hσ D.Q D.f₂, eventually_extension_map hσ D.Q D.p, eventually_extension_map hσ D.Q fun j => D.X.D (D.p j),
    eventually_extension_map hσ D.Q D.q, eventually_eval_coordinate_map hσ hX D.Q, hX,
    eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.p j),
    (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2, (sp.selection4 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ s D.b).1,
    eventually_range_points_eq sp hl hσ hX h.progressionPlaces, eventually_index_weight_eq sp hl hX, hSpecAt 1 (by omega) _ _ h.one, hSpecAt 2 (by omega) _ _ h.secondForm,
    hSpecAt 7 (by omega) _ _ h.p, hSpecAt 17 (by omega) _ _ h.q] with i h1 h2 h3 h4 h5 hScaledHeight4 h7 hLeadingSpace hDeltaThreshold hLogRatio3 hThresholdStep h12 h13 hVolumeAxioms hGeometricPointStep hSpecializationStep
  simp only [← h7, (X i).hD, mul_one] at hLeadingSpace
  refine ⟨⟨h.two, hDeltaThreshold.trans h.genus2, hLogRatio3.mpr h.branch, hThresholdStep, ?_, h13, hVolumeAxioms, hGeometricPointStep, hSpecializationStep⟩, ?_⟩
  · have := h.vanishing_weights
    simp only [IsEvaluationBound, ← h12] at this
    exact this
  · simp only [FrameEvaluationData.evaluationMatrices, FrameEvaluationData.push, FrameEvaluationMatrices.map, h1, h2, h3, h5, hScaledHeight4, hLeadingSpace, h4]

def HasNormalizedPlaceSum (Z : Finset Qbar) (y : AbsoluteValue Qbar ℝ → ℝ) (V : ℝ) : Prop := TangentFrame.ForallNumberField fun E _ _ _ =>
  ∀ T : Ext E, (∀ a ∈ Z, IsInBaseField E a) → HasFinitePlaceSupport T y ∧ T.total_layout_size_le y = finrank ℚ E * V

section Scheme2

variable (interpTreeBounds : HasDefinableGraph.BoxEstimates) {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {φ : I → K → Qbar} {κ : Type} [Finite κ] {a : κ → K} (hφ : EventuallyRingHom2 U (B := fun _ => Qbar) φ)
  (ha : Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K)
include interpTreeBounds hφ ha

theorem eventually_exists_level_rigidity {f : ValuedPoint K → ℝ} (hf : IsLogRatioDefinable ⊤ f) : ∀ᶠ i in U, ∃ Z V, HasNormalizedPlaceSum Z (fun v => f ⟨Qbar, φ i, v⟩) V := by
  obtain ⟨S, T, -, -, hS, hT, h⟩ := hf
  filter_upwards [interpTreeBounds.totals I U K φ κ a hφ ha S T hS hT _ h] with i hi
  exact ⟨(S ∪ T).image (φ i), _, fun E _ _ _ T' hDataZ => hi E T' fun c hc => hDataZ _ (Finset.mem_image_of_mem _ hc)⟩

theorem weighted_place_sum_lower_bound (ad : NormMeanDegreeAxioms) (hp : TangentFrame.PlaceProperties) (hFrame34 : ProductFormulaAxioms) {f₁ f₂ f₃ : ValuedPoint K → ℝ} (h₁ : IsLogRatioDefinable ⊤ f₁)
    (h₂ : IsLogRatioDefinable ⊤ f₂) (h₃ : IsLogRatioDefinable ⊤ f₃) (n₁ n₂ n₃ : ℤ)
    (h : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ i : K →+* Ω,
      0 ≤ n₁ * mean2 (fun b : NormalizedPlace L t => f₁ ⟨Ω, i, valuationToAbsoluteValue b.1⟩) + n₂ * mean2 (fun b : NormalizedPlace L t => f₂ ⟨Ω, i, valuationToAbsoluteValue b.1⟩) +
        n₃ * mean2 fun b : NormalizedPlace L t => f₃ ⟨Ω, i, valuationToAbsoluteValue b.1⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, HasNormalizedPlaceSum Z₁ (fun v => f₁ ⟨Qbar, φ i, v⟩) V₁ →
      HasNormalizedPlaceSum Z₂ (fun v => f₂ ⟨Qbar, φ i, v⟩) V₂ → HasNormalizedPlaceSum Z₃ (fun v => f₃ ⟨Qbar, φ i, v⟩) V₃ →
        -(ε * ht (fun t => φ i (a t)) + C) ≤ n₁ * V₁ + n₂ * V₂ + n₃ * V₃ := by
  have tr := interpTreeBounds.trop K ⊤
  obtain ⟨C, Z, -, hC⟩ := interpTreeBounds.transfer I U K φ κ a hφ ha ⊤ _
    (tr.add _ _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂)) (tr.int _ n₃ h₃)) (fun L Ω _ _ _ t hB i => by
      have m := (ad.mean L Ω t hB).linear2
      have hTensorTop := (interpTreeBounds.area_mean_value_inequalities2 K L Ω t hB i).1 ⊤
      have e1 := m.add _ _ (hTensorTop _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂))) (hTensorTop _ (tr.int _ n₃ h₃))
      have e2 := m.add _ _ (hTensorTop _ (tr.int _ n₁ h₁)) (hTensorTop _ (tr.int _ n₂ h₂))
      exact (h L Ω t hB i).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _ (m.smul n₁ _ (hTensorTop _ h₁))
        (m.smul n₂ _ (hTensorTop _ h₂)))) (m.smul n₃ _ (hTensorTop _ h₃)))).symm) ε hε
  refine ⟨C, hC.mono fun i hi Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, hDataZ⟩ := exists_ext_supporting_finset hp (Z.image (φ i) ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := hFrame34 E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => hDataZ x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => hDataZ x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => hDataZ x (by simp [hx])
  have h1 := (hi E T fun c hc => hDataZ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ n₁ b₁).1 (s2 _ n₂ b₂).1
  rw [(s1 _ _ d1 (s2 _ n₃ b₃).1).2.1, d2, (s2 _ n₁ b₁).2, (s2 _ n₂ b₂).2, (s2 _ n₃ b₃).2, c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

end Scheme2

theorem sum_finite_places_le_layout_total {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (T : Ext E)
    {y : AbsoluteValue Qbar ℝ → ℝ} (h : HasFinitePlaceSupport T y) (h0 : ∀ v, 0 ≤ y v) (S : Finset (FinitePlace E)) :
    ∑ v ∈ S, y (T.fin v) ≤ T.total_layout_size_le y := by
  rw [Ext.total_layout_size_le, finsum_eq_sum_of_support_subset (s := S ∪ h.toFinset) _ fun v hWitness =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset h).mpr hWitness))]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => h0 _).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)))

def JointGridVolumeBound (g N : ℕ) {K : Type} [Field K] [Algebra Qbar K] (X : Frame Qbar K) (b : Fin s → Qbar) (A : ℝ) : Prop :=
  ∃ (V₁ V₂ V₃ : ℝ) (Z : Finset Qbar), ExtendedGridPoint X b N 1 V₁ ∧ ExtendedGridPoint X b N 2 V₂ ∧ 4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + A ∧
    (g - 1) * V₃ ≤ (2 * g + 1) * (V₂ - V₁) + A ∧ TangentFrame.ForallNumberField fun E _ _ _ => ∀ (T : Ext E)
      (S : Finset (FinitePlace E)) (y : FinitePlace E → ℝ), (∀ a ∈ Z, IsInBaseField E a) →
        (∀ v ∈ S, HasUniformBoxBound g (T.fin v) X b N (y v)) → ∑ v ∈ S, y v ≤ finrank ℚ E * V₃

theorem JointGridVolumeBound.mono {K : Type} [Field K] [Algebra Qbar K] {X : Frame Qbar K} {b : Fin s → Qbar} {A A' : ℝ}
    (h : JointGridVolumeBound g N X b A) (hA : A ≤ A') : JointGridVolumeBound g N X b A' := by
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V₁, V₂, V₃, Z, h1, h2, by linarith, by linarith, h5⟩

structure UniformBoundInstance (g n N s : ℕ) (A₀ : ℝ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : Algebra F Qbar]
  [i₃ : Field K]
  [i₄ : Algebra Qbar K]
  [i₅ : IsCurveFunctionField Qbar K]
  C : GaloisEquivariantPlaneModel F K n
  X : Frame Qbar K
  b : Fin s → Qbar
  e : ∀ w, Fin (dim g w) → K
  fixed : IsNormalizedFrameData g 2 2 N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)

attribute [instance] UniformBoundInstance.i₁ UniformBoundInstance.i₂ UniformBoundInstance.i₃ UniformBoundInstance.i₄ UniformBoundInstance.i₅

variable {n : ℕ} {A₀ : ℝ}

def UniformBoundInstance.a (c : UniformBoundInstance g n N s A₀) : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s → Qbar :=
  Sum.elim (fun t => c.C.G.coeff (box t)) c.b

variable (k : GaloisBasis) (no : DimensionFormula2) (valBounds : Val.BoxEstimates) (hp : TangentFrame.PlaceProperties) (interpTreeBounds : HasDefinableGraph.BoxEstimates) (sp : HasBoundedFibers.BoxEstimates)
  (boxData2 : BranchNormAgreement) (frameSlope : FrameSlopeInequality) (wronskian8 : WronskianCondition) (activeIndex : ApproximateDeterminantBound)
include k no valBounds hp interpTreeBounds sp boxData2 frameSlope wronskian8 activeIndex

theorem eventually_exists_height_error_bound (U : Ultrafilter ℕ) (c : ℕ → UniformBoundInstance g n N s A₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, JointGridVolumeBound g (33 * N ^ 2) (c i).X (c i).b (ε * ht (c i).a + C) := by
  have re := consequence_of_power_relation k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank
  have hSaturated := point_bounds_of_integral_inputs k.saturated_of_lift_base valBounds.init3 re (weighted_norm_lower_bound_holds k.saturated_of_lift_base valBounds re)
    (valued_estimate_of_regular k.saturated_of_lift_base valBounds valBounds.growth6 (coeff_valuation_estimate_holds valBounds.poly) re)
  have hFrame34 := product_formula_axioms_holds valBounds.init3 hp
  have hDecode := branch_estimate_of_jet_index k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank interpTreeBounds.augmentedJacobian4
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.construct2 ℕ U Qbar (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n _ (fun t i => (c i).a t) (fun i => (c i).C.coeff_bounds2) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := exists_box_eq μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IsCurveFunctionField.isAlgClosed2 F₀
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (a₀ (.inr j))) = (c i).b ∧
      (fun t => φ i (a₀ t)) = (c i).a := hz.mono fun i h => ⟨funext h.1, funext fun j => h.2 _, funext h.2⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := upper_base_change_input_holds k.saturated_of_lift_base sp (linear_conditions_avoided_triples interpTreeBounds.augmentedJacobian4 (second_input_of_power_relation k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank re)
    (germ_uniqueness_generic_roots k.saturated_of_lift_base valBounds valBounds.growth6 re)) ℕ U k₀ F₀ Qbar _ φ Φ hl g 2 2 N N z₀ s (fun j => a₀ (.inr j))
    (fun i => (c i).X) (fun i => (c i).e) (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨σ, hσ⟩ := sp.slot_optional_label_card_le ℕ U k₀ F₀ Qbar _ φ Φ hl
  obtain ⟨M, Q, hQ⟩ := exists_finite_coeff_parametrisation k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank k₀ F₀ X₀ s _ hf.branch (33 * N ^ 2)
  obtain ⟨⟨f₁, h₁⟩, hw⟩ := exists_section_bases_of_genus_ge_two sp X₀ hf.genus2 hf.low.1
  obtain ⟨f₂, h₂⟩ := hw 2 le_rfl
  obtain ⟨p, h₇⟩ := hw 7 (by omega)
  obtain ⟨q, hqSpec6⟩ := hw 17 (by omega)
  let D : FrameEvaluationData k₀ F₀ g s M := ⟨X₀, fun j => a₀ (.inr j), Q, f₁, f₂, p, q⟩
  have hD : D.IsWellFormed (33 * N ^ 2) := ⟨hf.low.1, hf.genus2, hf.branch, hQ,
    le_trans (vanishing_weights_of_index_le hf.card 32).1 (by nlinarith [Nat.le_mul_self N]), h₁, h₂, h₇, hqSpec6⟩
  obtain ⟨t₁, t₂, t₃⟩ := D.evaluationMatrices.logDefects_definable interpTreeBounds (offdiag_height_bound_of_box_estimates interpTreeBounds (log_ratio_definability_holds interpTreeBounds))
  have base (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (hB : FunctionFieldBase L t) (i : k₀ →+* Ω) :
      ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : IsCurveFunctionField Ω F) (D' : FrameEvaluationData Ω F g s M), D'.IsWellFormed (33 * N ^ 2) ∧
        D'.evaluationMatrices = D.evaluationMatrices.map i := by
    have := hB.closed
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend k₀ F₀).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ k₀ F₀ Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.slot_optional_label_card_le _ _ k₀ F₀ Ω _ _ _ hl
    obtain ⟨x, h⟩ := (FrameEvaluationData.push_wellFormed_eventually sp hl hσ hX hD).exists
    exact ⟨F', _, _, inferInstance, _, h⟩
  obtain ⟨C₁, hC₁⟩ := weighted_place_sum_lower_bound interpTreeBounds hl.const halg k.degreeSub hp hFrame34 t₁ t₂ t₃ (4 - 5 * g) g 0 (fun L Ω _ _ _ t hB i => by
    obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
    have := weighted_first_moment_nonneg k boxData2 interpTreeBounds sp re hSaturated activeIndex hB h1 no (volume_axioms_of_box_and_points k.degreeSub boxData2 interpTreeBounds hSaturated) frameSlope
    rw [h2] at this
    exact (this ((interpTreeBounds.area_mean_value_inequalities2 k₀ L Ω t hB i).1 ⊤ _ t₃)).1) hε
  obtain ⟨C₂, hC₂⟩ := weighted_place_sum_lower_bound interpTreeBounds hl.const halg k.degreeSub hp hFrame34 t₁ t₂ t₃ (-(2 * g + 1)) (2 * g + 1) (1 - g)
    (fun L Ω _ _ _ t hB i => by
      obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
      have := weighted_first_moment_nonneg k boxData2 interpTreeBounds sp re hSaturated activeIndex hB h1 no (volume_axioms_of_box_and_points k.degreeSub boxData2 interpTreeBounds hSaturated) frameSlope
      rw [h2] at this
      exact (this ((interpTreeBounds.area_mean_value_inequalities2 k₀ L Ω t hB i).1 ⊤ _ t₃)).2) hε
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂, he, eventually_exists_level_rigidity interpTreeBounds hl.const halg t₁, eventually_exists_level_rigidity interpTreeBounds hl.const halg t₂, eventually_exists_level_rigidity interpTreeBounds hl.const halg t₃,
    FrameEvaluationData.push_wellFormed_eventually sp hl hσ (D := D) (hx.mono fun _ h => h.1) hD]
    with i c1 c2 h ⟨Z₁, V₁, a₁⟩ ⟨Z₂, V₂, a₂⟩ ⟨Z₃, V₃, a₃⟩ ⟨ok, e⟩
  replace c1 := c1 _ _ _ _ _ _ a₁ a₂ a₃
  replace c2 := c2 _ _ _ _ _ _ a₁ a₂ a₃
  rw [h.2.2] at c1 c2
  push_cast at c1 c2
  simp only [← e] at a₁ a₂ a₃
  rw [← h.2.1]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T hDataZ => ?_⟩,
    ⟨_, _, Z₂, ok.secondForm.1, ok.secondForm.2, fun E _ _ _ T hDataZ => ?_⟩, by linarith [le_max_left C₁ C₂],
    by linarith [le_max_right C₁ C₂], fun E _ _ _ T S y hDataZ hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (hDecode Qbar _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.vanishing_weights.mono (by omega)) ok.progressionPlaces (IsSectionBasis.mem_of_inputs ok.one) v))) (a₁ E T hDataZ).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (hDecode Qbar _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.vanishing_weights.mono (by omega)) ok.progressionPlaces (IsSectionBasis.mem_of_inputs ok.secondForm) v))) (a₂ E T hDataZ).2
  · exact (Finset.sum_le_sum fun v hWitness => box_bound_le_step_defect k.saturated_of_lift_base re hSaturated interpTreeBounds.augmentedJacobian4 hDecode sp wronskian8 ok _ ((hFrame34 E T).1 v) (hy v hWitness)).trans
      ((sum_finite_places_le_layout_total T (a₃ E T hDataZ).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T hDataZ).2)

theorem exists_uniform_joint_grid_volume_bound (hA : 0 ≤ A₀) {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    ∃ A : ℝ, ∀ c : UniformBoundInstance g n N s A₀, JointGridVolumeBound g (33 * N ^ 2) c.X c.b (ε * c.C.H + A) := by
  by_contra hc
  push Not at hc
  choose c hc using fun i : ℕ => hc (ε + i)
  set κ : ℝ := Fintype.card ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin s) * (A₀ + 1) with hκ
  have hKappaNonneg : 0 ≤ κ := by positivity
  obtain ⟨C, hC⟩ := eventually_exists_height_error_bound k no valBounds hp interpTreeBounds sp boxData2 frameSlope wronskian8 activeIndex (hyperfilter ℕ) c (ε := ε / (κ + 1)) (by positivity)
  obtain ⟨i, h1, h2⟩ := (hC.and (eventually_ge_hyperfilter C)).exists
  have h3 : 0 ≤ (c i).C.H := height_nonneg25 hp _
  have h4 := height_tuple_le_card_mul hp (product_formula_axioms_holds valBounds.init3 hp) _ (c i).a ((A₀ + 1) * ((c i).C.H + 1)) (by
    rintro (t | t)
    · exact ((height_singleton_le hp (fun t => (c i).C.G.coeff (box t)) t).trans (coeff_height_nonneg_le hp (c i).C box).2).trans (by nlinarith)
    · exact ((height_singleton_le hp (c i).b t).trans (c i).hb).trans (by nlinarith))
  rw [← mul_assoc, ← hκ] at h4
  have h5 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  exact hc i (h1.mono (by linarith))

theorem _root_.ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.movedEdges : Auxiliary5 := by
  intro g n hg
  have re := consequence_of_power_relation k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank
  have hImportedBound := linear_conditions_avoided_triples interpTreeBounds.augmentedJacobian4 (second_input_of_power_relation k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank re) (germ_uniqueness_generic_roots k.saturated_of_lift_base valBounds valBounds.growth6 re)
  obtain ⟨N, A₀, hA, hS⟩ := archimedean_from_scales hp interpTreeBounds sp (small_vector_dimension_reduction sp (exists_admissible_frame_of_generators k.saturated_of_lift_base k.compat11) hImportedBound) (eventually_normalized_frame_data sp)
    (independent_sections_of_frame_transfer sp hImportedBound (eventually_normalized_frame_data sp)) (main_theorem5 interpTreeBounds sp (point_bounds_of_integral_inputs k.saturated_of_lift_base valBounds.init3 re (weighted_norm_lower_bound_holds k.saturated_of_lift_base valBounds re)
      (valued_estimate_of_regular k.saturated_of_lift_base valBounds valBounds.growth6 (coeff_valuation_estimate_holds valBounds.poly) re)) (exists_finite_coeff_parametrisation k.saturated_of_lift_base valBounds.exists_order_set_card_eq_finrank)
      (offdiag_height_bound_of_box_estimates interpTreeBounds (log_ratio_definability_holds interpTreeBounds)) (eventually_normalized_frame_data sp)) g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, fun ε hε => ?_⟩
  choose A h using exists_uniform_joint_grid_volume_bound (g := g) (n := n) (N := N) k no valBounds hp interpTreeBounds sp boxData2 frameSlope wronskian8 activeIndex hA hε
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image A).bddAbove
  refine ⟨B, fun F K _ _ _ _ _ _ C hK => ?_⟩
  obtain ⟨L, X, s, b, e, hf, hSpec⟩ := hS F K C hK
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := (h s ⟨F, K, C, X, b, e, hf.top, hSpec.height⟩).mono
    (add_le_add_right (hB ⟨s, le_of_add_le_right hSpec.card, rfl⟩) _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨hSpec.branch, ⟨hSpec.branch.inj, hSpec.ne, hSpec.stability_of_bounds⟩, hSpec.rat.1, hSpec.card⟩, hSpec.height, h1, h2,
    by simpa [add_assoc] using h3, fun E _ _ _ T S y hDataZ hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y hDataZ hy) (by linarith)).trans ?_
  rw [mul_left_comm, add_assoc]
  exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities
