/- Reading edition
Combines a model criterion, restriction, smoothness and finite coefficient descent with
additional hypotheses to derive a conclusion for an intermediate field admitting a model.
-/

import P.Arithmetic.D.DescentAlongIndependentGenerators
import P.Arithmetic.G.GoodPlacesUnderComposedSpecialization

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height
open ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness

namespace ArithmeticCore.PluriformRegularity

theorem field_result_of_model_and_descent : HeightBoundReduction2 := by
  classical
  intro exists_auxiliary_map local_global_criteria_agree smooth hDeltaBound hSiegelChart exists_selection_bound L K _ _ _ _ _ X Δ n E Y hHomogeneous hgt
  have hVariety : IsSmoothModel X := hHomogeneous.2.1
  obtain ⟨hNeBot, p, -, hPair, -⟩ := id hgt
  obtain ⟨m, τ, f, htf⟩ := ((exists_auxiliary_map L K X Δ n hHomogeneous).2 E p hNeBot hPair).1 hgt
  have hEquations : Δ.HasIndependentRegularPowers m (fun a => (τ a : K)) fun i => (f i : K) := (local_global_criteria_agree L K X Δ n p m _ _ hHomogeneous).1 htf
  obtain ⟨r, t, hTSpec, G₀, hti, hT₀, hbound⟩ :=
    descend_of_finite_coefficients hDeltaBound L K X Δ p m E τ f (Finset.univ.image fun i => Y.x i / Y.x 0) hPair hEquations
  haveI hr : IsEmpty (Fin r) := ⟨fun i => hti.transcendental i (Algebra.IsAlgebraic.isAlgebraic (t i))⟩
  obtain ⟨G, g, hG, hGSpec, hbo⟩ := hSiegelChart L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X hVariety
  let coeffSet : Finset K := hTSpec ∪ G₀.image (fun a : E => (a : K)) ∪ Finset.univ.image (fun i => (Y.x i : K)) ∪
    Finset.univ.image (fun idx : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn idx.1 idx.2))
  obtain ⟨A₁, hA₁⟩ := hDeltaBound L K (Set.range X.x) coeffSet
  refine ⟨G, g, A₀ ∪ A₁, hG, hGSpec, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hbound d
  refine ⟨(Y.M + 1) * |C| * (1 + d), fun F _ _ _ hd hA S y Q hcp hmaps hInitial => ?_⟩
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAUnionRight := hA₁ F fun a ha => hA a (Finset.mem_union_right _ ha)
  have hMemAux : ∀ a ∈ coeffSet, a ∈ coordinateSubfield X F := fun a ha =>
    mem_closure_of_mem_adjoin2 ((hAUnionRight a ha).1 (by rw [X.coordinatesGenerateField]; trivial))
  obtain ⟨B, φ, hBPhi⟩ := hA₀ F (fun a ha => hA a (Finset.mem_union_left _ ha)) y hcp.1
  set s : RationalPoint2 K F := ⟨B, φ⟩ with hs
  have hInvariant : IsPlaceOverPoint X s.A s.φ y := hBPhi
  obtain ⟨T, hTCard, hCountBound⟩ := exists_selection_bound F S
  have hSelection : IsTIntegralWeightedPoint Δ T y := hCountBound L K X Δ y hcp
  set z := comp (trivialPlace F) s with hz
  have hSubsetA : ∀ a ∈ s.A, a ∈ z.A := fun a ha => mem_comp_iff.2 ⟨ha, Subring.mem_top _⟩
  have hValEq : ∀ a, z.val a = s.val a := fun a => by rw [hz, comp_val, trivial_place_val]
  have hPlace : ∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.toImported.IsGeometricallyGood z w := fun w hw =>
    finite_place_condition_of_composition L K X Δ F F s (trivialPlace F) y T w hInvariant hSelection (trivial_place_is_field_place F)
      (fun j l => hMemAux _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
      (fun c hc => ⟨Subring.mem_top c, by rw [trivial_place_val]; exact hw c hc⟩)
  have hBounded : ImportedLogarithmicSpecialAck.IsPlaceOn z hTSpec := fun a ha => by
    rcases hInvariant.1 a (hMemAux a (by simp [coeffSet, ha])) with h | ⟨h, h0⟩
    · exact Or.inl (hSubsetA a h)
    · exact Or.inr ⟨hSubsetA _ h, by rw [hValEq, val_eq_map_of_mem s h]; exact h0⟩
  obtain ⟨hZData, hMemCriterion, hRest⟩ := hbo F B φ y (algebraMap F L ∘ Q) hcp.1 hBPhi hmaps hInitial
  have hG0Mem : ∀ a ∈ G₀, (a : K) ∈ z.A := fun a ha => hSubsetA _ (hMemCriterion a ha (hMemAux _ (by simp [coeffSet, ha])))
  have hq : ∀ q : ℚ, (q : K) ∈ z.A := fun q => by
    have e : (q : K) = algebraMap L K (algebraMap F L (q : F)) := by rw [map_ratCast, map_ratCast]
    rw [e]
    exact hSubsetA _ (hInvariant.algebra_map_mem_and_val (q : F)).1
  have hQZeroNe : Q 0 ≠ 0 := fun h => hZData (by simp [h])
  have hValRatio : ∀ i, z.val ((Y.x i / Y.x 0 : E) : K) = Q i / Q 0 := fun i => by
    have e1 : ((Y.x i / Y.x 0 : E) : K) = (Y.x i : K) := by rw [Y.x_zero, div_one]
    obtain ⟨h, hQi⟩ := hRest i (hMemAux _ (by simp [coeffSet]))
    have e2 : Q i = Q 0 * s.val (Y.x i : K) :=
      (algebraMap F L).injective (by rw [map_mul, val_eq_map_of_mem s h]; exact hQi)
    rw [e1, hValEq, e2, mul_div_cancel_left₀ _ hQZeroNe]
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := log_abs_discr_nonneg50 F
  have hW : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun w _ => Real.log_nonneg (one_lt_abs_norm_maximal_ideal3 w).le
  have hSumNonneg : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hT : ∑ c ∈ T, logHeight₁ c ≤ d * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    rw [← hd]
    exact hTCard
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hHeightBound : ∀ i, logHeight₁ (Q i / Q 0) ≤ |C| * (1 + d) *
      (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := fun i => by
    have h1 := hC F z T hd hBounded hG0Mem hq hPlace (Y.x i / Y.x 0)
      (hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    rw [hValRatio] at h1
    have hBudgetNonneg : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c := by positivity
    have hBudgetLe : 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c ≤ (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := by
      nlinarith
    calc logHeight₁ (Q i / Q 0) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) := h1
      _ ≤ |C| * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hBudgetNonneg
      _ ≤ |C| * ((1 + d) * (1 + Real.log |(discr F : ℝ)| +
          ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))) :=
          mul_le_mul_of_nonneg_left hBudgetLe (abs_nonneg _)
      _ = _ := by ring
  have hQScale : Q = Q 0 • fun i => Q i / Q 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  calc logHeight Q = logHeight (fun i => Q i / Q 0) := by
        conv_lhs => rw [hQScale]
        exact logHeight_smul_eq_logHeight _ hQZeroNe
    _ ≤ ∑ i, logHeight₁ (Q i / Q 0) := ImportedLogarithmicSpecialAck.PartialSpecialization.log_height_le_sum_log_height_one3 _
    _ ≤ ∑ _i : Fin (Y.M + 1), |C| * (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) :=
        Finset.sum_le_sum fun i _ => hHeightBound i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end ArithmeticCore.PluriformRegularity
