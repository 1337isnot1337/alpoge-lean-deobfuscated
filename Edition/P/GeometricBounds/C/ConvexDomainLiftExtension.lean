/- Reading edition
Lifts maps on a convex domain minus a hypersurface through a principal covering by lifting
along complex lines through a base point, proving the convex lift stage.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Hyperbolic2 (ComplexVec)

variable {n : ℕ}

private lemma line_slice_open_convex {O : Set (ComplexVec n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (a v : ComplexVec n) : IsOpen {l : ℂ | a + l • v ∈ O} ∧ Convex ℝ {l : ℂ | a + l • v ∈ O} := by
  refine ⟨hO.preimage (by fun_prop), ?_⟩
  have hLinear : IsLinearMap ℝ fun l : ℂ => l • v :=
    ⟨fun l m => add_smul l m v, fun c l => smul_assoc c l v⟩
  exact (hc.translate_preimage_right a).is_linear_preimage hLinear

private lemma eventually_ne_zero_on_line {O : Set (ComplexVec n)} {h : ComplexVec n → ℂ} (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) {a v : ComplexVec n} (ha : a ∈ O) (ha0 : h a ≠ 0)
    {l : ℂ} (hl : a + l • v ∈ O) : ∀ᶠ w in 𝓝[≠] l, h (a + w • v) ≠ 0 := by
  obtain ⟨hOpen42, hLc⟩ := line_slice_open_convex hO hc a v
  set L := {l : ℂ | a + l • v ∈ O}
  have hd : DifferentiableOn ℂ (fun l : ℂ => h (a + l • v)) L :=
    hh.comp (by fun_prop) (fun l hl => hl)
  have han := hd.analyticOnNhd hOpen42
  rcases (han l hl).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hLc.isPreconnected hl h0
      (show (0 : ℂ) ∈ L by simpa [L] using ha)
    exact absurd (by simpa using this) ha0
  · exact h0

private lemma tendsto_add_punctured (l : ℂ) : Tendsto (fun s : ℂ => l + s) (𝓝[≠] 0) (𝓝[≠] l) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto' 0 l (add_zero l)).mono_left
      nhdsWithin_le_nhds
  · simpa using hs

private lemma line_lift_exists (hPL : ConvexDomainLiftExists) {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Group G] [MulAction G Z] {π : Z → X} {x : ComplexVec n → X} {O : Set (ComplexVec n)} {h : ComplexVec n → ℂ}
    (hπ : Order.IsPrincipalCoverOn G π univ) (hO : IsOpen O) (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O)
    (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (hLocalLift7 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      HasLocalMonodromyProperty G π (fun s => x (ζ + s • v)) (· = 1))
    {a : ComplexVec n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) (b : ComplexVec n) {z : Z} (hz : π z = x a) :
    IsPreconnected {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧
      ∃ τ : ℂ → Z, ContinuousOn τ {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧ τ 0 = z ∧
        (∀ s, π (τ s) = x (a + s • (b - a))) ∧ (b = a → τ 1 = z) := by
  obtain ⟨hOpen42, hLc⟩ := line_slice_open_convex hO hc a (b - a)
  have key := hPL X Z G π (fun l => x (a + l • (b - a))) {l : ℂ | a + l • (b - a) ∈ O}
    {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} hπ hOpen42 hLc (fun l hl => hl.1)
    (fun l hl => by
      filter_upwards [eventually_ne_zero_on_line hO hc hh ha.1 ha.2 hl,
        eventually_nhdsWithin_of_eventually_nhds (hOpen42.mem_nhds hl)] with w hw hWMem3
      exact ⟨hWMem3, hw⟩)
    (hx.comp (by fun_prop) (fun l hl => hl))
    (fun l hl => by
      have hEventually := (tendsto_add_punctured l).eventually
        (eventually_ne_zero_on_line hO hc hh ha.1 ha.2 (v := b - a) hl.1)
      have heq : ∀ s : ℂ, a + (l + s) • (b - a) = (a + l • (b - a)) + s • (b - a) := fun s => by
        rw [add_smul, add_assoc]
      simp only [heq] at hEventually ⊢
      exact hLocalLift7 _ hl.1 _ hEventually)
  refine ⟨key.1, ?_⟩
  by_cases hba : b = a
  · subst hba
    exact ⟨fun _ => z, continuousOn_const, rfl, fun s => by simpa using hz, fun _ => rfl⟩
  · obtain ⟨τ, hTauStart, hTauEq9, hTauLift⟩ := key.2 0 z (by simpa using hz)
    exact ⟨τ, hTauStart, hTauEq9, hTauLift, fun h' => absurd h' hba⟩

private lemma exists_global_lift (hPL : ConvexDomainLiftExists) (hLiftCont2 : CoveringLiftEndpointContinuity) {X Z G : Type} [TopologicalSpace X]
    [TopologicalSpace Z] [Group G] [MulAction G Z] {π : Z → X} {x : ComplexVec n → X}
    {O : Set (ComplexVec n)} {h : ComplexVec n → ℂ} (hπ : Order.IsPrincipalCoverOn G π univ) (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (hLocalLift7 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      HasLocalMonodromyProperty G π (fun s => x (ζ + s • v)) (· = 1))
    {a : ComplexVec n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) {z : Z} (hz : π z = x a) :
    ∃ τ : ComplexVec n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ a = z ∧ ∀ ξ, π (τ ξ) = x ξ := by
  classical
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hSo : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  choose liftPath hTauStart hTauEq9 hTauLift hTauZero using fun p : S => (line_lift_exists hPL hπ hO hc hh hx hLocalLift7 ha p hz).2
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2 hπ.covering
  have hCont : Continuous fun q : S × ℂ => a + q.2 • ((q.1 : ComplexVec n) - a) := by fun_prop
  have hcont : Continuous fun p : S => liftPath p 1 := by
    refine hLiftCont2 S X Z π {q : S × ℂ | a + q.2 • ((q.1 : ComplexVec n) - a) ∈ S} (fun q => liftPath q.1 q.2) hcov
      (hSo.preimage hCont) ?_ (fun p => ⟨by simpa using ha, by simp,
        (line_lift_exists hPL hπ hO hc hh hx hLocalLift7 ha p hz).1, hTauStart p⟩)
      (continuous_const.congr fun p => (hTauEq9 p).symm)
    exact (hx.comp hCont.continuousOn fun q hq => hq).congr fun q _ => hTauLift q.1 q.2
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨fun ξ => if hξ : ξ ∈ S then liftPath ⟨ξ, hξ⟩ 1 else (hsurj ξ).choose, ?_, ?_, fun ξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun p => ?_
    simp [p.2]
  · simp [ha, hTauZero ⟨a, ha⟩ rfl]
  · by_cases hξ : ξ ∈ S
    · simpa [hξ] using hTauLift ⟨ξ, hξ⟩ 1
    · simpa [hξ] using (hsurj ξ).choose_spec

theorem convex_lift_step : ConvexLiftStep := by
  intro hPL hLiftCont2 n X Z G _ _ _ _ π x O h hπ hO hc hh hx hLocalLift7
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨?_, fun ζ z hz => ?_⟩
  · rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · rw [hS]
      exact isPreconnected_empty
    · refine isPreconnected_of_forall a fun p hp => ⟨(fun l : ℂ => a + l • (p - a)) ''
        {l : ℂ | a + l • (p - a) ∈ S}, ?_, ⟨0, by simpa using ha, by simp⟩,
        ⟨1, by simpa using hp, by simp⟩, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        exact hl
      · exact (line_lift_exists hPL hπ hO hc hh hx hLocalLift7 ha p (hsurj a).choose_spec).1.image _
          (by fun_prop)
  by_cases hζ : ζ ∈ S
  · exact exists_global_lift hPL hLiftCont2 hπ hO hc hh hx hLocalLift7 hζ hz
  have hSection : ∃ τ₀ : ComplexVec n → Z, ContinuousOn τ₀ S ∧ ∀ ξ, π (τ₀ ξ) = x ξ := by
    rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · exact ⟨fun ξ => (hsurj ξ).choose, by rw [hS]; exact continuousOn_empty _,
        fun ξ => (hsurj ξ).choose_spec⟩
    · obtain ⟨τ, hTauStart, -, hTauLift⟩ := exists_global_lift hPL hLiftCont2 hπ hO hc hh hx hLocalLift7 ha (hsurj a).choose_spec
      exact ⟨τ, hTauStart, hTauLift⟩
  obtain ⟨τ₀, hTauStart, hTauLift⟩ := hSection
  refine ⟨Function.update τ₀ ζ z, hTauStart.congr fun ξ hξ => ?_, by simp, fun ξ => ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hζ hξ)]
  · by_cases hξ : ξ = ζ
    · subst hξ
      simpa using hz
    · rw [Function.update_of_ne hξ]
      exact hTauLift ξ

end ArithmeticCore.MilnorWood2.OrderedLevels
