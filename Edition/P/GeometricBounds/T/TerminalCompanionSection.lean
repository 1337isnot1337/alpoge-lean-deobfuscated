/- Reading edition
Combines a fiber sum bound with a comparison hypothesis to produce a section with
controlled squared fiber sums and a large value at some point over a target compact set.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Filter Set Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

private theorem nonvanishing_near_cusp_of_growth2 {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {L : X → ℝ}
    (hL : U.IsDifferenceOfLogWeights L) : U.IsAdmissibleFunction L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem exists_weighted_fiber_bound_and_peak (additionLawsExistIff : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n}
    {L : X → ℝ} {K K' : Set (ComplexVec n)} {C₀ C₁ c : ℝ} (hU : U.IsConnectedFiniteCover) (hL : U.IsDifferenceOfLogWeights L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.IsCoveringOfDegree π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).boundedStepPoints (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).stableLead ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (hLocal60 : ∀ (X : Type) [TopologicalSpace X] (U' : BranchedDomain X n) (V : Submodule ℂ (X → ℂ)), U'.IsFiniteCover →
      U'.Δ = U.Δ → Module.Finite ℂ V → V ≠ ⊥ →
      (∀ f ∈ V, U'.IsRegularAlong f ∧ ((∀ x ∈ U'.Ω, U'.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
        (∀ ξ ∈ K, ∑ᶠ x ∈ U'.stableLead ξ, ‖f x‖ ^ 2 ≤ 1) ∧
        ∃ x ∈ U'.Ω, U'.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C₁ * U'.indexWeight * ‖f x‖ ^ 2)
    {X' : Type} [TopologicalSpace X'] {π : X' → X} {e : ℕ} (he : 0 < e) (hπ : U.IsCoveringOfDegree π e) (hc : 0 < c)
    (hdim : c * e ≤ dim ((U.pull π).boundedStepPoints (L ∘ π))) :
    ∃ f ∈ (U.pull π).boundedStepPoints (L ∘ π), (∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * Real.exp (L x)) ∧
      ∃ w, π w ∈ U.Ω ∧ U.p (π w) ∈ K' ∧ c ≤ C₁ * U.indexWeight * ‖f w‖ ^ 2 := by
  have hcov := additionLawsExistIff.cover n X X' U π e hU.1 hπ
  have hPullCover : (U.pull π).IsFiniteCover := hcov.1
  have hPullL : (U.pull π).IsAdmissibleFunction (L ∘ π) := hcov.2.2.2.2.2.1 L (nonvanishing_near_cusp_of_growth2 hL)
  have hfin := ((additionLawsExistIff.chartAux n X' (U.pull π) hPullCover).2 (L ∘ π) hPullL).2.1
  have hPullMass := (additionLawsExistIff.mass n X' (U.pull π) hPullCover).2.2.1 (L ∘ π)
  set V := Submodule.span ℂ ((U.pull π).boundedStepPoints (L ∘ π)) with hV
  have hmem : ∀ f ∈ V, f ∈ (U.pull π).boundedStepPoints (L ∘ π) := fun f hf => (Set.ext_iff.1 hPullMass f).1 hf
  have hVanishImpliesZero : ∀ f ∈ (U.pull π).boundedStepPoints (L ∘ π), (∀ x ∈ (U.pull π).Ω, (U.pull π).p x ∈ K → f x = 0) → f = 0 := by
    intro f hf hVanishOnK
    have h0 := hbound X' π e 0 hπ le_rfl f hf (fun ξ hξ => by
      refine le_of_eq (finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_)
      have hProjMemK : (U.pull π).p z ∈ K := (show (U.pull π).p z = ξ from hz.2) ▸ hξ
      simp [hVanishOnK z hz.1 hProjMemK])
    funext z
    by_cases hz : π z ∈ U.Ω
    · have h1 := h0 (π z) hz {z} (by simp)
      simpa using h1
    · exact hf.2.1 z hz
  have hV0 : V ≠ ⊥ := by
    intro hbot
    have h1 : (dim ((U.pull π).boundedStepPoints (L ∘ π)) : ℝ) = 0 := by
      simp [dim, ← hV, hbot]
    have h2 : 0 < c * e := mul_pos hc (Nat.cast_pos.2 he)
    linarith
  obtain ⟨f, hFMem, hK1, w, hw, hWSpec, hrank⟩ := hLocal60 X' (U.pull π) V hPullCover rfl hfin hV0
    fun f hf => ⟨(hmem f hf).1, hVanishImpliesZero f (hmem f hf)⟩
  have hfb := hmem f hFMem
  refine ⟨f, hfb, fun x hx A hA => by simpa using hbound X' π e 1 hπ zero_le_one f hfb hK1 x hx A hA,
    w, hw, hWSpec, ?_⟩
  have hPullWeight : ((U.pull π).indexWeight : ℝ) = e * U.indexWeight := by rw [hcov.2.1]; push_cast; ring
  have h1 : (e : ℝ) * c ≤ e * (C₁ * U.indexWeight * ‖f w‖ ^ 2) := by
    calc (e : ℝ) * c = c * e := by ring
      _ ≤ Module.finrank ℂ V := hdim
      _ ≤ C₁ * (U.pull π).indexWeight * ‖f w‖ ^ 2 := hrank
      _ = e * (C₁ * U.indexWeight * ‖f w‖ ^ 2) := by rw [hPullWeight]; ring
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 he)

theorem weighted_section_existence_of_inputs : WeightedSectionExistenceFromInputs := by
  intro additionLawsExistIff hIterRegular hJointNondeg hCompare hRank n d A X Z ambientData hZ5 algX U y π ι L c hU hy hinj hWeightPreserved hL hc hZeros
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := hJointNondeg n X U L hU hL
  obtain ⟨K', C₁, hK', hLocal60⟩ := hCompare n U.Δ K hK
  have hcover : ∀ j, U.IsCoveringOfDegree ((A.F j).proj y) (A.F j).deg := fun j => (hIterRegular d X y hy hinj).1 (A.F j) n U
  have hExistsSection : ∀ j, ∃ f : (A.F j).Over y → ℂ, f ∈ (U.pull ((A.F j).proj y)).boundedStepPoints (L ∘ (A.F j).proj y) ∧
      (∀ x ∈ U.Ω, ∀ B : Finset ((A.F j).Over y), (∀ z ∈ B, (A.F j).proj y z = x) →
        ∑ z ∈ B, ‖f z‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).boundedStepPoints (L ∘ (A.F j).proj y)) →
        ∃ w, (A.F j).proj y w ∈ U.Ω ∧ U.p ((A.F j).proj y w) ∈ K' ∧ c ≤ C₁ * U.indexWeight * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).boundedStepPoints (L ∘ (A.F j).proj y))
    · obtain ⟨f, hf, hb, hw⟩ :=
        exists_weighted_fiber_bound_and_peak additionLawsExistIff hU hL hbound hLocal60 (A.F j).deg_pos (hcover j) hc hj
      exact ⟨f, hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩
    · refine ⟨0, ⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun h => absurd h hj⟩
  choose f hfb hExpBound17 hExistsW using hExistsSection
  have hq : ∀ j (z : Z), y (π z) = (A.F j).q (A.r j (ι z)) := fun j z => by
    rw [(A.quotient j).2.2.1 (ι z)]; exact (hWeightPreserved.2.2.2 z).symm
  let φ : ∀ j, Z → (A.F j).Over y := fun j z => ⟨(π z, A.r j (ι z)), hq j z⟩
  let s : ℕ → Z → ℂ := fun j z => f j (φ j z)
  have hCoverOnOmega : IsPrincipalCoverOn A.G π U.Ω :=
    { covering := fun x _ => hWeightPreserved.1.covering x (mem_univ x)
      cont := hWeightPreserved.1.cont
      inv := hWeightPreserved.1.inv
      surj := fun x _ => hWeightPreserved.1.surj x (mem_univ x)
      trans := fun z z' _ h => hWeightPreserved.1.trans z z' (mem_univ _) h }
  have hPiCont : Continuous π := continuousOn_univ.1 (by simpa using hWeightPreserved.1.covering.continuousOn)
  have hLContOn : ContinuousOn L U.Ω :=
    ((additionLawsExistIff.hData27 n X U hU.1).2.2.2.2.2.2.2.2 L (nonvanishing_near_cusp_of_growth2 hL)).1
  have hSectionHolomorphic : ∀ j, (U.pull π).IsRegularAlong (s j) := by
    intro j O σ hσ
    have hφ : Continuous (φ j) := (hPiCont.prodMk ((A.quotient j).1.comp hWeightPreserved.2.1)).subtype_mk (hq j)
    have hComposedChart : (U.pull ((A.F j).proj y)).IsLocalSection O (φ j ∘ σ) :=
      ⟨hσ.1, hφ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    exact (hfb j).1 O (φ j ∘ σ) hComposedChart
  have hsum : ∀ B : Finset A.G, ∀ᶠ j in atTop, ∀ (k : A.G) z, π z ∈ U.Ω →
      ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (π z)) := by
    intro B
    have hEventuallySeparated : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → p.1 * p.2⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · exact (A.residual.2 _ (by rwa [Ne, mul_inv_eq_one])).mono fun _ h _ => h
    filter_upwards [(eventually_all_finset _).2 hEventuallySeparated] with j hj k z hz
    have hOrbitInjOn : Set.InjOn (fun g => φ j ((k * g) • z)) B := by
      intro g hg g' hg' heq
      by_contra hNonzero
      refine hj (g, g') (Finset.mk_mem_product hg hg') hNonzero ?_
      have h1 : A.r j (ι ((k * g) • z)) = A.r j (ι ((k * g') • z)) :=
        congrArg (fun w : (A.F j).Over y => w.1.2) heq
      simp only [hWeightPreserved.2.2.1] at h1
      have h2 : A.r j (((k * g) * (k * g')⁻¹) • ((k * g') • ι z)) = A.r j ((k * g') • ι z) := by
        rw [smul_smul, inv_mul_cancel_right]; exact h1
      have h3 := (A.quotient j).2.2.2 _ _ h2
      have h4 := (A.residual.1 j).1.conj_mem _ h3 k⁻¹
      have h5 : g * g'⁻¹ = k⁻¹ * ((k * g) * (k * g')⁻¹) * k⁻¹⁻¹ := by group
      rw [h5]; exact h4
    have hB : ∀ w ∈ B.image (fun g => φ j ((k * g) • z)), (A.F j).proj y w = π z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact hWeightPreserved.1.inv _ _
    calc ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 = ∑ w ∈ B.image (fun g => φ j ((k * g) • z)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) hOrbitInjOn).symm
      _ ≤ max C₀ 0 * Real.exp (L (π z)) := hExpBound17 j (π z) hz _ hB
  have hM : 0 < C₁ * U.indexWeight := by
    obtain ⟨j, hj⟩ := hZeros.exists
    obtain ⟨w, -, -, hw⟩ := hExistsW j hj
    by_contra hneg
    have : C₁ * U.indexWeight * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * U.indexWeight)) := Real.sqrt_pos.2 (div_pos hc hM)
  have hFrequentlyLarge : ∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K' ∧ Real.sqrt (c / (C₁ * U.indexWeight)) ≤ ‖s j z‖ := by
    refine hZeros.mono fun j hj => ?_
    obtain ⟨w, hProjMemOmega, hwK, hwc⟩ := hExistsW j hj
    obtain ⟨z₀, hz₀⟩ := hWeightPreserved.1.surj ((A.F j).proj y w) (mem_univ _)
    obtain ⟨e, he⟩ := (A.quotient j).2.1 w.1.2
    have hQuotientEq : A.q e = A.q (ι z₀) := by
      rw [← (A.quotient j).2.2.1 e, he, hWeightPreserved.2.2.2 z₀, hz₀]; exact w.2.symm
    obtain ⟨g, hg, -⟩ := A.principal.trans (ι z₀) e (by rw [hWeightPreserved.2.2.2 z₀]; exact hinj _) hQuotientEq
    have hφw : φ j (g • z₀) = w := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact (hWeightPreserved.1.inv g z₀).trans hz₀
      · change A.r j (ι (g • z₀)) = w.1.2
        rw [hWeightPreserved.2.2.1, hg, he]
    refine ⟨g • z₀, ?_, ?_, ?_⟩
    · rw [hWeightPreserved.1.inv]; rw [hz₀]; exact hProjMemOmega
    · rw [hWeightPreserved.1.inv]; rw [hz₀]; exact hwK
    · change Real.sqrt (c / (C₁ * U.indexWeight)) ≤ ‖f j (φ j (g • z₀))‖
      rw [hφw]
      have hle : c / (C₁ * U.indexWeight) ≤ ‖f j w‖ ^ 2 := by
        rw [div_le_iff₀ hM]; linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact hRank n X Z A.G U π L K' (max C₀ 0) (Real.sqrt (c / (C₁ * U.indexWeight))) s hU.1 hCoverOnOmega hLContOn hK' hc' hSectionHolomorphic
    hsum hFrequentlyLarge

end ArithmeticCore.MilnorWood2.Order
