/- Reading edition
Shows a convex open set minus a countable discrete set is preconnected and constructs
global lifts through a principal covering of maps with trivial local monodromy around
punctures.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Set Filter Topology Metric
open scoped Convex

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open _root_.ArithmeticCore.MilnorWood2.Order

private theorem ray_param_eq_ratio {e d p : ℂ} {σ t u : ℝ} (hd : d ≠ 0) (hσ : σ ≠ 0)
    (hp : p = e + u * (d * (σ + t * Complex.I))) (hpe : p ≠ e) :
    t = σ * ((p - e) / d).im / ((p - e) / d).re := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hpe (by simpa using hp)
  have hw : (p - e) / d = ((u * σ : ℝ) : ℂ) + ((u * t : ℝ) : ℂ) * Complex.I := by
    rw [hp, div_eq_iff hd]
    push_cast
    ring
  rw [hw]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

private theorem isPreconnected_diff_countable {U C : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hC : C.Countable) : IsPreconnected (U \ C) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  by_cases hab : a = b
  · subst hab
    exact ⟨{a}, singleton_subset_iff.2 ha, rfl, rfl, isPreconnected_singleton⟩
  have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  let linePath : ℝ → ℂ := fun t => a + (b - a) * (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
  let slope : ℝ → ℂ → ℂ → ℝ := fun σ e p =>
    σ * ((p - e) / (b - a)).im / ((p - e) / (b - a)).re
  have hCountable : (slope (1 / 2) a '' C ∪ slope (-1 / 2) b '' C).Countable :=
    (hC.image _).union (hC.image _)
  have hopen : IsOpen {t : ℝ | linePath t ∈ U} := hU.preimage (by fun_prop)
  have hmid : linePath 0 ∈ U := by
    have : linePath 0 = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
      simp only [linePath, Complex.real_smul]
      push_cast
      ring
    rw [this]
    exact hconv ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t, htU, htNotMem⟩ := (hCountable.dense_compl ℝ).inter_open_nonempty _ hopen ⟨0, hmid⟩
  have hLineAvoid : ∀ (e : ℂ) (σ : ℝ), e ∈ U \ C → σ ≠ 0 → linePath t - e = (b - a) * (σ + t * Complex.I) →
      t ∉ slope σ e '' C → [e -[ℝ] linePath t] ⊆ U \ C := by
    intro e σ he hσ hdir hnot p hp
    refine ⟨hconv.segment_subset he.1 htU hp, fun hpMem => hnot ⟨p, hpMem, ?_⟩⟩
    rw [segment_eq_image'] at hp
    obtain ⟨u, -, rfl⟩ := hp
    refine (ray_param_eq_ratio hd hσ (u := u) ?_ fun hpe => he.2 (by rwa [hpe] at hpMem)).symm
    show e + u • (linePath t - e) = _
    rw [Complex.real_smul, hdir]
  have hnot : t ∉ slope (1 / 2) a '' C ∧ t ∉ slope (-1 / 2) b '' C := by
    simpa only [mem_compl_iff, mem_union, not_or] using htNotMem
  refine ⟨[a -[ℝ] linePath t] ∪ [b -[ℝ] linePath t], union_subset ?_ ?_, Or.inl (left_mem_segment ℝ _ _),
    Or.inr (left_mem_segment ℝ _ _), IsPreconnected.union (linePath t) (right_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
      (convex_segment _ _).isPreconnected⟩
  · exact hLineAvoid a _ ha (by norm_num) (by simp only [linePath]; ring) hnot.1
  · refine hLineAvoid b _ hb (by norm_num) ?_ hnot.2
    simp only [linePath]
    push_cast
    ring

private theorem countable_of_discrete {D : Set ℂ}
    (hD : ∀ h ∈ D, ∀ᶠ w in 𝓝[≠] h, w ∉ D) : D.Countable := by
  have : DiscreteTopology D := by
    rw [discreteTopology_subtype_iff]
    intro h hh
    rw [← disjoint_iff, disjoint_principal_right]
    exact hD h hh
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

section Lift

variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  {π : Z → X}

private theorem exists_deck_of_same_projection (hP : IsPrincipalCoverOn G π univ) {S : Set ℂ} (hS : IsPreconnected S)
    {τ₁ τ₂ : ℂ → Z} (h₁ : ContinuousOn τ₁ S) (h₂ : ContinuousOn τ₂ S)
    (he : ∀ p ∈ S, π (τ₁ p) = π (τ₂ p)) : ∃ g : G, ∀ p ∈ S, g • τ₁ p = τ₂ p := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, fun p hp => hp.elim⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ₁ p₀) (τ₂ p₀) (mem_univ _) (he p₀ hp₀).symm
  refine ⟨g, fun p hp => hcov.eqOn_of_comp_eqOn hS ((hP.cont g).comp_continuousOn h₁) h₂
    (fun q hq => ?_) hp₀ hg hp⟩
  simp [hP.inv, he q hq]

private theorem local_lift_near_point (hSumCongr : TrivialMonodromyPunctureLift) (hP : IsPrincipalCoverOn G π univ) {x : ℂ → X}
    {O W : Set ℂ} (hO : IsOpen O) (hdisc : ∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W)
    (hx : ContinuousOn x W) (hOutside6 : ∀ h ∈ O \ W, HasLocalMonodromyProperty G π (fun s => x (h + s)) (· = 1))
    {h : ℂ} (hh : h ∈ O) :
    ∃ ρ > (0 : ℝ), ball h ρ ⊆ O ∧ ball h ρ \ {h} ⊆ W ∧ ∃ τ : ℂ → Z,
      ContinuousOn τ (ball h ρ ∩ W) ∧ ∀ p ∈ ball h ρ ∩ W, π (τ p) = x p := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  obtain ⟨ε, hε, hBallSub⟩ := Metric.isOpen_iff.mp hO h hh
  obtain ⟨δ, hδ, hNhdsSub⟩ := Metric.mem_nhdsWithin_iff.mp (hdisc h hh)
  by_cases hhW : h ∈ W
  · have hball : ball h δ ⊆ W := fun p hp => by
      by_cases hph : p = h
      · exact hph ▸ hhW
      · exact hNhdsSub ⟨hp, hph⟩
    obtain ⟨e, he⟩ := hP.surj (x h) (mem_univ _)
    obtain ⟨Φ, hMemSource, hΦ⟩ := hcov.isLocalHomeomorph e
    have hxh : ContinuousAt x h := hx.continuousAt (mem_of_superset (ball_mem_nhds h hδ) hball)
    have hTargetMem : x h ∈ Φ.target := by rw [← he, hΦ]; exact Φ.map_source hMemSource
    obtain ⟨κ, hκ, hBallPre⟩ := Metric.mem_nhds_iff.mp (hxh.preimage_mem_nhds (Φ.open_target.mem_nhds hTargetMem))
    refine ⟨min ε (min δ κ), lt_min hε (lt_min hδ hκ),
      (ball_subset_ball (min_le_left _ _)).trans hBallSub, fun p hp => ?_, fun p => Φ.symm (x p), ?_, ?_⟩
    · exact hball (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp.1)
    · refine Φ.continuousOn_symm.comp (hx.mono inter_subset_right) fun p hp => ?_
      exact hBallPre (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp.1)
    · intro p hp
      rw [hΦ]
      exact Φ.right_inv (hBallPre (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp.1))
  · have hmaps : ∀ s ∈ ball (0 : ℂ) (min ε δ) \ {0}, h + s ∈ W := fun s hs => by
      refine hNhdsSub ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
        exact lt_of_lt_of_le hs.1 (min_le_right _ _)
      · simpa using hs.2
    obtain ⟨τ₀, hTauSmall2, hTauSpec13⟩ := hSumCongr X Z G π (fun s => x (h + s)) (min ε δ) hP
      (hx.comp (continuous_const.add continuous_id).continuousOn hmaps) (hOutside6 h ⟨hh, hhW⟩)
    have hsub : ∀ p ∈ ball h (min ε δ) ∩ W, p - h ∈ ball (0 : ℂ) (min ε δ) \ {0} := fun p hp => by
      refine ⟨by rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact hp.1, ?_⟩
      rw [mem_singleton_iff, sub_eq_zero]
      rintro rfl
      exact hhW hp.2
    refine ⟨min ε δ, lt_min hε hδ, (ball_subset_ball (min_le_left _ _)).trans hBallSub,
      fun p hp => hNhdsSub ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩, fun p => τ₀ (p - h), ?_, ?_⟩
    · exact hTauSmall2.comp (continuous_sub_right h).continuousOn hsub
    · intro p hp
      simpa using hTauSpec13 (p - h)

private theorem exists_continuous_lift_of_trivial_monodromy (hcc : LocalTransportCoverExistence) (hSumCongr : TrivialMonodromyPunctureLift) (hP : IsPrincipalCoverOn G π univ)
    {x : ℂ → X} {O W : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O) (hWSub4 : W ⊆ O)
    (hdisc : ∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) (hx : ContinuousOn x W)
    (hOutside6 : ∀ h ∈ O \ W, HasLocalMonodromyProperty G π (fun s => x (h + s)) (· = 1)) :
    ∃ T : ℂ → Z, ContinuousOn T W ∧ ∀ p ∈ W, π (T p) = x p := by
  classical
  rcases W.eq_empty_or_nonempty with hW | ⟨a₀, ha₀⟩
  · exact ⟨fun p => (hP.surj (x p) (mem_univ _)).choose, by simp [hW], by simp [hW]⟩
  have : Nonempty Z := ⟨(hP.surj (x a₀) (mem_univ _)).choose⟩
  choose! ρ hρ hRhoMembership hRestrictionAux3 τ hTauAux hAgree18 using fun h (hh : h ∈ O) =>
    local_lift_near_point hSumCongr hP hO hdisc hx hOutside6 hh
  have hconn : ∀ a ∈ O, ∀ b : ℂ, IsPreconnected (ball a (ρ a) ∩ ball b (ρ b) ∩ W) := by
    intro a ha b
    have hC : ((ball a (ρ a) ∩ ball b (ρ b)) \ W).Countable :=
      (countable_singleton a).mono fun p hp => by_contra fun hpa => hp.2 (hRestrictionAux3 a ha ⟨hp.1.1, hpa⟩)
    have := isPreconnected_diff_countable (isOpen_ball.inter isOpen_ball)
      ((convex_ball a (ρ a)).inter (convex_ball b (ρ b))) hC
    rwa [sdiff_sdiff_right_self] at this
  have hK : ∀ a ∈ O, ∀ b ∈ O, ∃ g : G, ∀ p ∈ ball a (ρ a) ∩ ball b (ρ b) ∩ W, g • τ a p = τ b p :=
    fun a ha b hb => exists_deck_of_same_projection hP (hconn a ha b)
      ((hTauAux a ha).mono fun p hp => ⟨hp.1.1, hp.2⟩) ((hTauAux b hb).mono fun p hp => ⟨hp.1.2, hp.2⟩)
      fun p hp => by rw [hAgree18 a ha p ⟨hp.1.1, hp.2⟩, hAgree18 b hb p ⟨hp.1.2, hp.2⟩]
  choose! K hKs using hK
  have huniq : ∀ (g g' : G) (e : Z), g • e = g' • e → g = g' := fun g g' e hSmulEq =>
    (hP.trans e (g' • e) (mem_univ _) (hP.inv _ _)).unique hSmulEq rfl
  have hmem : ∀ a ∈ O, ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ ball a (ρ a) → ∃ p ∈ V, p ∈ W :=
    fun a ha V hV hVNonempty hVAux => by
      obtain ⟨p, hpV, hpa⟩ := (dense_compl_singleton a).inter_open_nonempty V hV hVNonempty
      exact ⟨p, hpV, hRestrictionAux3 a ha ⟨hVAux hpV, hpa⟩⟩
  have hKProp : HasWeightedTransitions (fun a b : O => K a b) := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · obtain ⟨p, hp, hpW⟩ := hmem a a.2 _ isOpen_ball (nonempty_ball.2 (hρ a a.2)) subset_rfl
      exact huniq _ 1 (τ a p) (by rw [one_smul]; exact hKs a a.2 a a.2 p ⟨⟨hp, hp⟩, hpW⟩)
    · have h1 : ∀ᶠ b : O in 𝓝 a, (b : ℂ) ∈ ball (a : ℂ) (ρ a) :=
        continuous_subtype_val.continuousAt.eventually
          (isOpen_ball.mem_nhds (mem_ball_self (hρ a a.2)))
      filter_upwards [h1] with b hb
      have h2 : ∀ᶠ c : O in 𝓝 b, (c : ℂ) ∈ ball (a : ℂ) (ρ a) ∩ ball (b : ℂ) (ρ b) :=
        continuous_subtype_val.continuousAt.eventually
          ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hb, mem_ball_self (hρ b b.2)⟩)
      filter_upwards [h2] with c hc
      obtain ⟨p, hp, hpW⟩ := hmem a a.2 _ ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
        ⟨c, hc, mem_ball_self (hρ c c.2)⟩ fun q hq => hq.1.1
      have hKab := hKs a a.2 b b.2 p ⟨⟨hp.1.1, hp.1.2⟩, hpW⟩
      have hKbc := hKs b b.2 c c.2 p ⟨⟨hp.1.2, hp.2⟩, hpW⟩
      have hac2 := hKs a a.2 c c.2 p ⟨⟨hp.1.1, hp.2⟩, hpW⟩
      exact huniq _ _ (τ a p) (by rw [hac2, mul_smul, hKab, hKbc])
  obtain ⟨t, ht, hnhds⟩ := hcc O G G (fun a b : O => K a b) hKProp
  let := t
  have haOpen := hWSub4 ha₀
  have : SimplyConnectedSpace O := by
    have := hconv.contractibleSpace ⟨a₀, haOpen⟩
    infer_instance
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    ht.existsUnique_continuousMap_lifts (ContinuousMap.id O) ⟨a₀, haOpen⟩ (⟨a₀, haOpen⟩, 1) rfl
  have hFFst : ∀ b, (F b).1 = b := fun b => congrFun hF b
  have hs : ∀ a : O, ∀ᶠ b in 𝓝 a, (F b).2 = K a b * (F a).2 := by
    intro a
    have hFa : F a = (a, (F a).2) := Prod.ext (hFFst a) rfl
    have hcont := F.continuous.continuousAt (x := a)
    rw [ContinuousAt, hFa, hnhds] at hcont
    filter_upwards [hcont range_mem_map] with b hb
    obtain ⟨b', hb'⟩ := hb
    have h1 : b' = b := by simpa [hFFst] using congrArg Prod.fst hb'
    subst h1
    simpa [smul_eq_mul] using (congrArg Prod.snd hb').symm
  let T : ℂ → Z := fun p => if hp : p ∈ O then ((F ⟨p, hp⟩).2)⁻¹ • τ p p else τ p p
  have hloc : ∀ h (hh : h ∈ O), ∀ᶠ p in 𝓝 h, p ∈ W → T p = ((F ⟨h, hh⟩).2)⁻¹ • τ h p := by
    intro h hh
    have h1 := hs ⟨h, hh⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1, isOpen_ball.mem_nhds (mem_ball_self (hρ h hh))] with p hp hpb hpW
    have hWIntegral := hWSub4 hpW
    have e1 := hp ⟨p, hWIntegral⟩ rfl
    have e2 := hKs h hh p hWIntegral p ⟨⟨hpb, mem_ball_self (hρ p hWIntegral)⟩, hpW⟩
    simp only [T, hWIntegral, ↓reduceDIte]
    rw [e1, ← e2, mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨T, fun h hhW => ?_, fun p hp => ?_⟩
  · have hh := hWSub4 hhW
    have hTauCont : ContinuousWithinAt (τ h) W h :=
      (hTauAux h hh h ⟨mem_ball_self (hρ h hh), hhW⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds h (hρ h hh))) self_mem_nhdsWithin)
    have hc : ContinuousWithinAt (fun p => ((F ⟨h, hh⟩).2)⁻¹ • τ h p) W h :=
      (hP.cont _).continuousAt.comp_continuousWithinAt hTauCont
    refine hc.congr_of_eventuallyEq ?_ ((hloc h hh).self_of_nhds hhW)
    filter_upwards [nhdsWithin_le_nhds (hloc h hh), self_mem_nhdsWithin] with p hp hpW using hp hpW
  · simp [T, hWSub4 hp, hP.inv, hAgree18 p (hWSub4 hp) p ⟨mem_ball_self (hρ p (hWSub4 hp)), hp⟩]

end Lift

theorem punctured_plane_lift : PlaneLiftStep := by
  classical
  intro hcc hSumCongr X Z G _ _ _ _ π x O W hP hO hconv hWSub4 hdisc hx hOutside6
  refine ⟨?_, fun w z hz => ?_⟩
  · have hD : (O \ W).Countable := countable_of_discrete fun h hh =>
      (hdisc h hh.1).mono fun w hw hwMem => hwMem.2 hw
    have := isPreconnected_diff_countable hO hconv hD
    rwa [sdiff_sdiff_cancel_left hWSub4] at this
  obtain ⟨T, hTSpec, hTLift⟩ := exists_continuous_lift_of_trivial_monodromy hcc hSumCongr hP hO hconv hWSub4 hdisc hx hOutside6
  have pick : ∀ s, ∃ e, π e = x s := fun s => hP.surj (x s) (mem_univ _)
  obtain ⟨g, hg⟩ : ∃ g : G, w ∈ W → g • T w = z := by
    by_cases hw : w ∈ W
    · obtain ⟨g, hg, -⟩ := hP.trans (T w) z (mem_univ _) (by rw [hz, hTLift w hw])
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hw⟩
  refine ⟨fun s => if s ∈ W then g • T s else if s = w then z else (pick s).choose, ?_, ?_, ?_⟩
  · refine ((hP.cont g).comp_continuousOn hTSpec).congr fun s hs => ?_
    simp [hs]
  · by_cases hw : w ∈ W
    · simp [hw, hg hw]
    · simp [hw]
  · intro s
    by_cases hs : s ∈ W
    · simp [hs, hP.inv, hTLift s hs]
    · by_cases hsw : s = w
      · subst hsw; simp [hs, hz]
      · simp [hs, hsw, (pick s).choose_spec]

end ArithmeticCore.MilnorWood2.OrderedLevels
