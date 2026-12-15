/- Reading edition
Establishes removable singularities from frequent boundedness, promotes frequent chart
agreement to eventual agreement, and proves simultaneous nonvanishing for finite products
under the stated hypotheses.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Set Filter Topology Metric

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Hyperbolic2 (ComplexVec normSq2)
open ArithmeticModel

private lemma analytic_extension_of_frequent_bound {g : ℂ → ℂ} (hg : MeromorphicAt g 0) {C : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ C) : ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ g =ᶠ[𝓝[≠] 0] g' := by
  rw [← hg.meromorphicOrderAt_nonneg_iff]
  by_contra h
  have ht := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 h)
  rw [← tendsto_norm_atTop_iff_cobounded] at ht
  obtain ⟨s, hs, hs'⟩ := (hb.and_eventually (ht.eventually (eventually_gt_atTop C))).exists
  exact absurd hs (not_le.2 hs')

private lemma analytic_extension_of_frequent_ball {n : ℕ} {ζ : ℂ → ComplexVec n}
    (hζ : ∀ i, MeromorphicAt (fun s => ζ s i) 0) {c : ComplexVec n} {r : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball c r) :
    ∃ ζ' : ℂ → ComplexVec n, AnalyticAt ℂ ζ' 0 ∧ ζ =ᶠ[𝓝[≠] 0] ζ' := by
  have hi : ∀ i, ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ (fun s => ζ s i) =ᶠ[𝓝[≠] 0] g' := fun i =>
    analytic_extension_of_frequent_bound (hζ i) (C := ‖c‖ + r) (hb.mono fun s hs => by
      have h1 : ‖ζ s i‖ ≤ ‖ζ s‖ := norm_le_pi_norm (ζ s) i
      have h2 : ‖ζ s‖ ≤ ‖c‖ + ‖ζ s - c‖ := by
        simpa using norm_add_le c (ζ s - c)
      have h3 : ‖ζ s - c‖ < r := by simpa [dist_eq_norm] using hs
      linarith)
  choose g' hg' hgEq5 using hi
  refine ⟨fun s i => g' i s, AnalyticAt.pi hg', ?_⟩
  exact ((Filter.eventually_all.2 hgEq5).mono fun s hs => funext hs)

private lemma eventually_eq_chart_of_frequently_eq (additionLawsExistIff : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] {V : BranchedDomain X n}
    (hV : V.IsFiniteCover) {O : Set (ComplexVec n)} {ι : ComplexVec n → X} (hι : V.IsLocalSection O ι) {σ : ℂ → X} {ζ : ℂ → ComplexVec n}
    (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s)
    (hf : ∃ᶠ s in 𝓝[≠] (0 : ℂ), σ s = ι (ζ s)) : σ =ᶠ[𝓝[≠] 0] ι ∘ ζ := by
  have : T2Space V.Ω := (additionLawsExistIff.mass n X V hV).1.1
  have hloc := (additionLawsExistIff.hAddition3 n X V hV).2.2.2.1 O ι hι
  obtain ⟨ε, hε, hD⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hσ)
  set D : Set ℂ := ball 0 ε \ {0} with hDDef
  have hOpenD : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hP : ∀ s ∈ D, ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s :=
    fun s hs => hD s hs.1 hs.2
  have hNhdsD : D ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin.2 ⟨ball 0 ε, isOpen_ball, mem_ball_self hε, fun x hx => ⟨hx.1, hx.2⟩⟩
  have hPreconn : IsPreconnected D := by
    have hImageEq : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 ε ×ˢ univ) = D := by
      ext s
      constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
        have hn : ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        refine ⟨by simp only [mem_ball, dist_zero_right]; rw [hn]; exact ht.2, fun h0 => ?_⟩
        have hZero : (t : ℂ) * Complex.exp (θ * Complex.I) = 0 := h0
        rw [hZero, norm_zero] at hn
        linarith [ht.1]
      · rintro ⟨hs, hs0⟩
        refine ⟨(‖s‖, Complex.arg s), ⟨⟨norm_pos_iff.2 hs0, by simpa using hs⟩, mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I s
    rw [← hImageEq]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn (by fun_prop))
  set u := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' = ι (ζ s')} with huEq
  set v := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' ≠ ι (ζ s')} with hvDef
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hOpenV : IsOpen v := isOpen_setOfPred_eventually_nhds
  have huv : Disjoint u v := Set.disjoint_left.2 fun s h1 h2 =>
    (h1.and h2).self_of_nhds.2 (h1.and h2).self_of_nhds.1
  have hEventually58 : ∀ s ∈ D, ∀ᶠ s' in 𝓝 s, s' ∈ D := fun s hs => hOpenD.mem_nhds hs
  have hTendsto : ∀ s ∈ D, Tendsto σ (𝓝 s) (𝓝[V.Ω] (σ s)) := fun s hs =>
    tendsto_nhdsWithin_iff.2 ⟨(hP s hs).1.tendsto, (hEventually58 s hs).mono fun s' h => (hP s' h).2.1⟩
  have hTendstoComp : ∀ s ∈ D, Tendsto (ι ∘ ζ) (𝓝 s) (𝓝[V.Ω] (ι (ζ s))) := fun s hs => by
    have hc : ContinuousAt ι (ζ s) := hι.2.1.continuousAt (hι.1.mem_nhds (hP s hs).2.2.2.1)
    refine tendsto_nhdsWithin_iff.2 ⟨(hc.comp (hP s hs).2.2.2.2).tendsto, (hEventually58 s hs).mono fun s' h => ?_⟩
    exact (hι.2.2 _ (hP s' h).2.2.2.1).1
  have hcover : D ⊆ u ∪ v := by
    intro s hs
    by_cases he : σ s = ι (ζ s)
    · left
      have ht := hTendsto s hs
      rw [he] at ht
      filter_upwards [ht.eventually (hloc (ζ s) (hP s hs).2.2.2.1), hEventually58 s hs] with s' h1 h2
      rw [← (hP s' h2).2.2.1]
      exact h1.symm
    · right
      have ha : σ s ∈ V.Ω := (hP s hs).2.1
      have hb : ι (ζ s) ∈ V.Ω := (hι.2.2 _ (hP s hs).2.2.2.1).1
      have hNonzero : (⟨σ s, ha⟩ : V.Ω) ≠ ⟨ι (ζ s), hb⟩ := fun h => he (congrArg Subtype.val h)
      have hd := disjoint_nhds_nhds.2 hNonzero
      rw [← Filter.disjoint_map Subtype.val_injective, map_nhds_subtype_val, map_nhds_subtype_val] at hd
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hd
      filter_upwards [hTendsto s hs hA, hTendstoComp s hs hB] with s' h1 h2 h
      exact Set.disjoint_left.1 hAB h1 (by rw [h]; exact h2)
  obtain ⟨s₀, hS0Mem, hsBase⟩ := (hf.and_eventually hNhdsD).exists
  have hS0U : s₀ ∈ u := by
    rcases hcover hsBase with h | h
    · exact h
    · exact absurd hS0Mem h.self_of_nhds
  have hsub := hPreconn.subset_left_of_subset_union hu hOpenV huv hcover ⟨s₀, hsBase, hS0U⟩
  filter_upwards [hNhdsD] with s hs using (hsub hs).self_of_nhds

private lemma regular_prod_nonzero_somewhere (additionLawsExistIff : BoxEstimates) {n N : ℕ} {X : Type} [TopologicalSpace X] {U : BranchedDomain X n}
    (hU : U.IsConnectedFiniteCover) {k : Fin N → X → ℂ} (hk : ∀ γ, U.IsRegularFunction (k γ)) (hNonzero : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0) :
    U.IsRegularFunction (fun x => ∏ γ, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ, k γ x ≠ 0 := by
  have hml := additionLawsExistIff.hData27 n X U hU.1
  have hLaws2 := additionLawsExistIff.hAddition3 n X U hU.1
  suffices h : ∀ s : Finset (Fin N), U.IsRegularFunction (fun x => ∏ γ ∈ s, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ ∈ s, k γ x ≠ 0 from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hU.2.nonempty
    refine ⟨?_, x, hx, by simp⟩
    have h1 := hml.1 1
    simp only [map_one] at h1
    simpa using h1
  | insert a s ha ih =>
    obtain ⟨hP, x₀, hx₀, hxProd⟩ := ih
    simp only [Finset.prod_insert ha]
    refine ⟨(hml.2.1 _ _ (hk a) hP).2, ?_⟩
    have hNotZero := (hLaws2.2.2.2.2.2.2.1 hU.2.isPreconnected (k a) (hk a).1 (hNonzero a)).1 hx₀
    have hPc := hLaws2.2.2.2.2.2.1 _ hP.1 x₀ hx₀
    rw [mem_closure_iff_nhdsWithin_neBot] at hNotZero
    have hEventually58 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | k a x ≠ 0}] x₀, x ∈ {x ∈ U.Ω | k a x ≠ 0} ∧ ∏ γ ∈ s, k γ x ≠ 0 :=
      Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_mono _ (fun x hx => hx.1) (hPc.eventually (eventually_ne_nhds hxProd)))
    obtain ⟨x, ⟨hxU, hxk⟩, hxP⟩ := hEventually58.exists
    exact ⟨x, hxU, mul_ne_zero hxk hxP⟩

theorem finite_family_chart_extension : AuxExportStep := by
  intro additionLawsExistIff hLaws n N X _ U T hU hT
  have hS : U.IsFiniteCover := hU.1
  have hch : ∀ γ, ∃ h, U.IsRegularFunction h ∧ (T γ).V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧
      ∀ i, ∃ f, U.IsRegularFunction f ∧ ∀ x ∈ (T γ).V.Ω, (T γ).V.p x i * h x = f x := fun γ => (hT.1 γ).1.2.2.1
  choose k hkSpec7 hRepr6 hkf using hch
  choose f hfm hfe using hkf
  have hExistsNe : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hT.1 γ).1.2.1
    rw [hRepr6 γ] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨hPairing, hNonzero⟩ := regular_prod_nonzero_somewhere additionLawsExistIff hU hkSpec7 hExistsNe
  refine ⟨fun x => ∏ γ, k γ x, hPairing, hNonzero, fun σ hσ hfr => ?_⟩
  have hMero := (hLaws n X U hS).1 σ hσ
  have hEventually58 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ γ, k γ (σ s) ≠ 0 := by
    rcases (hMero.1 _ hPairing).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨s, hs, hs'⟩ := (hfr.and_eventually h).exists
      exact absurd hs' hs
    · exact h
  have hEventually : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ γ, σ s ∈ (T γ).V.Ω := by
    filter_upwards [hEventually58, hσ.1] with s hs hs'
    refine ⟨hs'.1, hs'.2, fun γ => ?_⟩
    rw [hRepr6 γ]
    exact ⟨hs'.2, Finset.prod_ne_zero_iff.1 hs γ (Finset.mem_univ γ)⟩
  obtain ⟨γ, hFreq⟩ : ∃ γ, ∃ᶠ s in 𝓝[≠] (0 : ℂ),
      (T γ).V.p (σ s) ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p (σ s)) = σ s := by
    by_contra hno
    rw [not_exists] at hno
    have hEventually59 := Filter.eventually_all.2 fun γ => Filter.not_frequently.1 (hno γ)
    obtain ⟨s, hs, hs'⟩ := (hEventually.and hEventually59).exists
    obtain ⟨γ, hγ⟩ := hT.2 (σ s) hs.2.1 hs.2.2
    exact hs' γ hγ
  set W := (T γ).V with hCast2
  have hW : W.IsFiniteCover := (hT.1 γ).1.1
  have hr : 0 < (T γ).r := (hT.1 γ).2.1
  have hMeroCoord : ∀ i, MeromorphicAt (fun s => W.p (σ s) i) 0 := fun i => by
    refine ((hMero.1 _ (hfm γ i)).div (hMero.1 _ (hkSpec7 γ))).congr ?_
    filter_upwards [hEventually] with s hs
    have hkNeZero2 : k γ (σ s) ≠ 0 := by
      have := hs.2.2 γ
      rw [hRepr6 γ] at this
      exact this.2
    simp only [Pi.div_apply, Function.comp_apply]
    rw [← hfe γ i _ (hs.2.2 γ), mul_div_cancel_right₀ _ hkNeZero2]
  obtain ⟨ζ, hζ, hZetaSpec⟩ := analytic_extension_of_frequent_ball hMeroCoord (hFreq.mono fun s hs => hs.1)
  have hFreqBall : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (ζ s) = σ s :=
    (hFreq.and_eventually hZetaSpec).mono fun s hs => by rw [← hs.2]; exact hs.1
  have hZetaZero : ζ 0 ∈ closedBall (T γ).c (T γ).r :=
    isClosed_closedBall.mem_of_frequently_of_tendsto (hFreqBall.mono fun s hs => ball_subset_closedBall hs.1)
      (hζ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hZetaBall : ζ 0 ∈ ball (T γ).c (2 * (T γ).r) := closedBall_subset_ball (by linarith) hZetaZero
  have hEventBall : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (2 * (T γ).r) ∧ ContinuousAt ζ s :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hζ.continuousAt.eventually_mem (isOpen_ball.mem_nhds hZetaBall)).and
        (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt))
  have hEventually59 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ W.Ω ∧ W.p (σ s) = ζ s ∧ ζ s ∈ (T γ).regularLocus ∧
      ContinuousAt ζ s := by
    filter_upwards [hEventually, hZetaSpec, hEventBall] with s hs hPEq17 hsn
    refine ⟨hs.1, hs.2.2 γ, hPEq17, ⟨hsn.1, ?_⟩, hsn.2⟩
    rw [← hPEq17]
    exact hW.2.1 _ (hs.2.2 γ)
  refine ⟨γ, ζ, ⟨hζ, hZetaBall, hEventually59.mono fun s hs => hs.2.2.2.1⟩, hZetaZero, ?_⟩
  exact eventually_eq_chart_of_frequently_eq additionLawsExistIff hW (hT.1 γ).2.2 hEventually59 (hFreqBall.mono fun s hs => hs.2.symm)

end ArithmeticCore.MilnorWood2.OrderedLevels
