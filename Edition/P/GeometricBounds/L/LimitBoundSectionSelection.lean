/- Reading edition
Produces a section of controlled growth whose fiberwise square sums obey an exponential
bound yet which is large at some point, establishing the limit bound stage.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Filter Set Topology ArithmeticCore.MilnorWood2.Order

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Hyperbolic2 (ComplexVec)

private theorem nonvanishing_near_cusp_of_admissible {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {L : X → ℝ}
    (hL : U.IsDifferenceOfLogWeights L) : U.IsAdmissibleFunction L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem exists_section_with_large_value (additionLawsExistIff : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n}
    {L : X → ℝ} {K K' : Set (ComplexVec n)} {C₀ C₁ c : ℝ} (hU : U.IsConnectedFiniteCover) (hL : U.IsDifferenceOfLogWeights L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.IsCoveringOfDegree π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).boundedStepPoints (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).stableLead ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (hPropagate : ∀ (X : Type) [TopologicalSpace X] (U' : BranchedDomain X n) (V : Submodule ℂ (X → ℂ)), U'.IsFiniteCover →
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
  have hPullL : (U.pull π).IsAdmissibleFunction (L ∘ π) := hcov.2.2.2.2.2.1 L (nonvanishing_near_cusp_of_admissible hL)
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
  obtain ⟨f, hFMem, hK1, w, hw, hWSpec, hrank⟩ := hPropagate X' (U.pull π) V hPullCover rfl hfin hV0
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

theorem limit_bound_step : LimitBoundStep := by
  intro additionLawsExistIff hJointNondeg hCompare hRank hPairNondeg X ambientData A i k V L c hV hL hc hZeros
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := hJointNondeg k (A.recursiveStep i) V L hV hL
  obtain ⟨K', C₁, hK', hPropagate⟩ := hCompare k V.Δ K hK
  have hcover : ∀ j (h : i ≤ j), V.IsCoveringOfDegree (A.exists_power_series_correction h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((hPairNondeg X A j).2.2.2.2.2 i h).2.2 k V
  have hrel : ∀ j, i ≤ j → 0 < (A.N j).relIndex (A.N i) ∧
      ((A.N j).relIndex (A.N i) : ℝ) ≤ (A.N j).index := by
    intro j h
    have hmul := Subgroup.relIndex_mul_index (A.anti h)
    have hj := (hPairNondeg X A j).1
    have hi := (hPairNondeg X A i).1
    refine ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega, ?_⟩
    rw [← hmul]; exact_mod_cast Nat.le_mul_of_pos_right _ hi
  have hExistsF : ∀ j, ∃ f : A.recursiveStep j → ℂ, (¬ i ≤ j → f = 0) ∧ ∀ h : i ≤ j,
      f ∈ (V.pull (A.exists_power_series_correction h)).boundedStepPoints (L ∘ A.exists_power_series_correction h) ∧
      (∀ x ∈ V.Ω, ∀ B : Finset (A.recursiveStep j), (∀ w ∈ B, A.exists_power_series_correction h w = x) →
        ∑ w ∈ B, ‖f w‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.N j).index ≤ dim ((V.pull (A.exists_power_series_correction h)).boundedStepPoints (L ∘ A.exists_power_series_correction h)) →
        ∃ w, A.exists_power_series_correction h w ∈ V.Ω ∧ V.p (A.exists_power_series_correction h w) ∈ K' ∧ c ≤ C₁ * V.indexWeight * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.exists_power_series_correction h)).boundedStepPoints (L ∘ A.exists_power_series_correction h))
    · obtain ⟨h, hdim⟩ := hj
      obtain ⟨he, hle⟩ := hrel j h
      obtain ⟨f, hf, hb, hw⟩ := exists_section_with_large_value additionLawsExistIff hV hL hbound hPropagate he (hcover j h) hc
        ((mul_le_mul_of_nonneg_left hle hc.le).trans hdim)
      exact ⟨f, fun hn => absurd h hn, fun _ => ⟨hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩⟩
    · refine ⟨0, fun _ => rfl, fun h => ⟨⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun hd => absurd ⟨h, hd⟩ hj⟩⟩
  choose f hfZero11 hf using hExistsF
  let s : ℕ → A.Z → ℂ := fun j z => f j (Quotient.mk'' z)
  have hPairProperty := (hPairNondeg X A i).2.2.2.1
  have hQuotProp : IsPrincipalCoverOn (A.N i) (Quotient.mk'' : A.Z → A.recursiveStep i) V.Ω :=
    { covering := fun x _ => hPairProperty.covering x (mem_univ x)
      cont := hPairProperty.cont
      inv := hPairProperty.inv
      surj := fun x _ => hPairProperty.surj x (mem_univ x)
      trans := fun z z' _ h => hPairProperty.trans z z' (mem_univ _) h }
  have hLCont : ContinuousOn L V.Ω :=
    ((additionLawsExistIff.hData27 k (A.recursiveStep i) V hV.1).2.2.2.2.2.2.2.2 L (nonvanishing_near_cusp_of_admissible hL)).1
  have hsPull : ∀ j, (V.pull (Quotient.mk'' : A.Z → A.recursiveStep i)).IsRegularAlong (s j) := by
    intro j O σ hσ
    by_cases hij : i ≤ j
    · have hQuotCont : Continuous (Quotient.mk'' : A.Z → A.recursiveStep j) := continuous_quotient_mk'
      have hPullComp : (V.pull (A.exists_power_series_correction hij)).IsLocalSection O ((Quotient.mk'' : A.Z → A.recursiveStep j) ∘ σ) :=
        ⟨hσ.1, hQuotCont.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact ((hf j hij).1).1 O _ hPullComp
    · have h0 : s j = 0 := funext fun z => by simp [s, hfZero11 j hij]
      rw [h0]; exact differentiableOn_const 0
  have hsum : ∀ B : Finset (A.N i), ∀ᶠ j in atTop, ∀ (a : A.N i) z, (Quotient.mk'' z : A.recursiveStep i) ∈ V.Ω →
      ∑ g ∈ B, ‖s j ((a * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (Quotient.mk'' z)) := by
    intro B
    have hEventuallyNotMem : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → (p.1 : A.G) * (p.2 : A.G)⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · refine (A.residual.2 _ ?_).mono fun _ h _ => h
        rw [Ne, mul_inv_eq_one]; exact fun h => hp (Subtype.ext h)
    filter_upwards [eventually_ge_atTop i, (eventually_all_finset _).2 hEventuallyNotMem] with j hij hj a z hz
    have hInjOn : Set.InjOn (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.recursiveStep j)) B := by
      intro g hg g' hg' heq
      by_contra hNonzero
      refine hj (g, g') (Finset.mk_mem_product hg hg') hNonzero ?_
      obtain ⟨m, hm⟩ := Quotient.exact heq
      have h1 : ((m : A.G) * ((a * g' : A.N i) : A.G)) • z = ((a * g : A.N i) : A.G) • z := by
        rw [mul_smul]; exact hm
      have h2 := (A.principal.trans z (((a * g : A.N i) : A.G) • z) (mem_univ _)
        (A.principal.inv _ z)).unique h1 rfl
      have h3 : (m : A.G) = (a : A.G) * ((g : A.G) * (g' : A.G)⁻¹) * (a : A.G)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq.2 h2, Subgroup.coe_mul, Subgroup.coe_mul]; group
      have h4 := (A.residual.1 j).1.conj_mem _ (h3 ▸ m.2) (a : A.G)⁻¹
      simpa [mul_assoc] using h4
    have hB : ∀ w ∈ B.image (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.recursiveStep j)),
        A.exists_power_series_correction hij w = Quotient.mk'' z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact hPairProperty.inv _ _
    calc ∑ g ∈ B, ‖s j ((a * g) • z)‖ ^ 2
          = ∑ w ∈ B.image (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.recursiveStep j)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) hInjOn).symm
      _ ≤ max C₀ 0 * Real.exp (L (Quotient.mk'' z)) := ((hf j hij).2.1) _ hz _ hB
  have hM : 0 < C₁ * V.indexWeight := by
    obtain ⟨j, h, hd⟩ := hZeros.exists
    obtain ⟨w, -, -, hw⟩ := (hf j h).2.2 hd
    by_contra hneg
    have : C₁ * V.indexWeight * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * V.indexWeight)) := Real.sqrt_pos.2 (div_pos hc hM)
  have hFrequently : ∃ᶠ j in atTop, ∃ z, (Quotient.mk'' z : A.recursiveStep i) ∈ V.Ω ∧ V.p (Quotient.mk'' z) ∈ K' ∧
      Real.sqrt (c / (C₁ * V.indexWeight)) ≤ ‖s j z‖ := by
    refine hZeros.mono fun j ⟨h, hd⟩ => ?_
    obtain ⟨w, hwOmega, hwK, hwc⟩ := (hf j h).2.2 hd
    obtain ⟨z, rfl⟩ := Quotient.mk''_surjective w
    refine ⟨z, hwOmega, hwK, ?_⟩
    have hle : c / (C₁ * V.indexWeight) ≤ ‖f j (Quotient.mk'' z)‖ ^ 2 := by
      rw [div_le_iff₀ hM]; linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact hRank k (A.recursiveStep i) A.Z (A.N i) V Quotient.mk'' L K' (max C₀ 0) (Real.sqrt (c / (C₁ * V.indexWeight))) s hV.1
    hQuotProp hLCont hK' hc' hsPull hsum hFrequently

end ArithmeticCore.MilnorWood2.OrderedLevels
