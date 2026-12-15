/- Reading edition
Combines grading, scaling, patch morphism, minor and reduction statements to produce a
grading matching the scale and to conclude existence of atlas data.
-/

module
public import P.AbelianHeights.M.MinorRatioStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists

open MvPolynomial SlotRelation Matrix ArithmeticCore.VarietyChartAndMorphismExistence LogChartPatching

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {k : Type} [Field k] {ρ : F.GradedReduction2 k}

theorem exists_grading_matching_scale [CharZero K] [Fintype (ReducedMinorIndex ρ)] (h₁ : principalOpenLocalizes)
    (h₂ : gradedScalingAutomorphism) (h₃ : scalingMorphismExists) (h₄ : scalingMorphismWeights) (h₅ : gradingExists)
    (h₆ : MinorAndFieldScaling) (hg : 0 < g)
    (G : LocalPatch ρ (∏ a : ReducedMinorIndex ρ, a.patchDenominator) (FractionRing ρ.Red))
    (h0 : ∏ a : ReducedMinorIndex ρ, a.patchDenominator ≠ 0) : ∃ Γ : G.transportModel.dualNumberDatum.Grading3,
      (letI := G.algebra; gradingMatchesScale (𝒟 := G.dualNumberDatum) Γ) ∧
      (∀ f i, algebraMap R (adjoinInverse K _) (F.frame f i) ∈ Γ.baseDegree 1) ∧
        ∀ t, Nonempty (G.transportModel.GradedTorusAction Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : ReducedMinorIndex ρ, a.patchDenominator)) =
      2 ^ e * algebraMap R K (∏ a : ReducedMinorIndex ρ, a.patchDenominator) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.scaleDen a.1.1
      refine ⟨d + (F.rank2 + g * F.dimension3), ?_⟩
      rw [ReducedMinorIndex.patchDenominator, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.dualNumberDatum _ e he G.standard
  exact ⟨Γ, hΓ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.scaleFrame f i),
    localPatch_grading_compatible h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

theorem atlas_data_exists_of_components (h₁ : principalOpenLocalizes) (h₂ : localPatchesExist) (h₃ : patchMorphismExists)
    (h₄ : formsCompatibleUnderMorphism) (h₅ : morphismMatrixDetOne) (h₆ : gradedScalingAutomorphism)
    (h₇ : scalingMorphismExists) (h₈ : scalingMorphismWeights) (h₉ : denominatorPowerInMinorIdeal) (h₁₀ : reductionIntegralityCriterion)
    (h₁₁ : compatibleFormsSplit) (h₁₂ : weierstrassIndependence) (h₁₃ : gradingExists) (hGradingInput : MinorAndFieldScaling)
    (c₁ : ModelDerivationExists) (c₂ : MinorRatioTransport) (c₃ : MinorRatioScaling) :
    VectorFiltrationSystem.atlasDataExists := by
  intro R K E Θ _ _ _ _ _ _ g hg F ι Λ k _ ρ ⟨i₀⟩ hSpec
  classical
  obtain ⟨E₀, hE0⟩ := exists_minor_ne_zero_of_den_ne_zero h₉ ρ.red i₀ (ρ.den_ne_zero3 i₀)
  let H : R := ∏ a : ReducedMinorIndex ρ, a.patchDenominator
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.red_patchDenominator_ne_zero
  have hHNe : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : ReducedMinorIndex ρ, a.patchDenominator ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), hE0⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : ReducedMinorIndex ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.patchDenominator) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.patchDenominator), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : ReducedMinorIndex ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.patchDenominator) (hunit _ a.red_patchDenominator_ne_zero),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.red_patchDenominator_ne_zero)).eq_iff]
  have hP := fun a : ReducedMinorIndex ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.patchDenominator _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.patchDenominator))
  have P := fun a => (hP a).some
  choose res hres using fun a => exists_restriction_of_dvd h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) hHNe
    (hdvd a)
  obtain ⟨Γ, hGammaAux12, hΓ, hs⟩ := exists_grading_matching_scale h₁ h₆ h₇ h₈ h₁₃ hGradingInput hg G hHNe
  have hDenDvdH : ∃ o, F.den o ∣ H := ⟨i₀, (dvd_mul_right _ _).trans (hdvd ⟨(i₀, E₀), hE0⟩)⟩
  have hDenDvd : ∀ a : ReducedMinorIndex ρ, ∃ o, F.den o ∣ a.patchDenominator := fun a => ⟨a.1.1, dvd_mul_right _ _⟩
  have hDenNe : ∀ a : ReducedMinorIndex ρ, a.patchDenominator ≠ 0 := fun a h => a.red_patchDenominator_ne_zero (by rw [h, map_zero])
  obtain ⟨cG, hcG⟩ := c₁ R K E Θ g F ι Λ k ρ H _ G hg hHNe hDenDvdH hSpec
  choose localData19 hGenCond using fun a => c₁ R K E Θ g F ι Λ k ρ a.patchDenominator _ (P a) hg (hDenNe a) (hDenDvd a) hSpec
  have hex : ∀ z : FractionRing ρ.Red, (∀ a, ∃ w, (res a).onBase2 w = z) →
      ∃ w, G.transportModel.coord w = z := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => by
    obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, hSurj⟩ := IsLocalization.Away.surj (ρ.red (ReducedMinorIndex.patchDenominator ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) hSurj
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  let 𝒜 : LiftingAtlas (F.toProductCompatibility2 ρ) := {
    Gen := FractionRing ρ.Red
    Index := ReducedMinorIndex ρ
    Loc := Loc
    gen := G.transportModel
    loc := fun a => (P a).transportModel
    res := res
    inj_map := IsFractionRing.injective ρ.Red _
    exists_lp_coordinate_of_cells := hex
    hJacobianUnit := fun f => hunit _ (ρ.jacobian_ne_zero f)
    split := fun a => (P a).split h₁₁
    dualNumberGrading := Γ
    grading := hΓ
    pick4 := fun t => (hs t).some }
  have hcov : AtlasDerivationData 𝒜 Λ := {
    gen := cG
    loc := localData19
    res := fun a e => by
      change (res a).matrix *ᵥ _ = _
      rw [hcG, hGenCond a]
      exact c₂ R K E g F ι k ρ _ _ _ _ (P a) G (res a) e
    pick4 := fun t e => by
      change ((hs t).some).matrix *ᵥ _ = _
      rw [hcG]
      exact c₃ R K E g F ι k ρ H G Γ hGammaAux12 hSpec.1 t (hs t).some e }
  refine ⟨𝒜, ⟨hcov⟩, ?_, ?_⟩
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : ReducedMinorIndex ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.patchDenominator)) := hx
    obtain ⟨y, hy⟩ := exists_lift_of_away_unit (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.patchDenominator) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := exists_minor_ne_zero_of_den_ne_zero h₉ (x.comp ρ.red) i hx
    let a : ReducedMinorIndex ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.patchDenominator)) := IsUnit.mk0 _ (by
      rw [ReducedMinorIndex.patchDenominator, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := exists_lift_of_away_unit (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).exists_independent_weierstrass_coords h₁₂ y⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists
