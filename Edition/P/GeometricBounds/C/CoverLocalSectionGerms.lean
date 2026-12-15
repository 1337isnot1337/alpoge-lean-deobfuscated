/- Reading edition
Characterizes local sections of a cover, proves their continuity and projection
identities, and shows canonical sections agree locally with any continuous lift through a
domain point.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace meromorphic_germ_dvr_facts

open Hyperbolic2 (ComplexVec)
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} {C : MeasuredChart Y n}

lemma isLocalSection_iff {O : Set (ComplexVec n)} {σ : ComplexVec n → Y} : C.IsLocalSection O σ ↔
    IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ := Iff.rfl

lemma continuousAt_of_isLocalSection {O : Set (ComplexVec n)} {σ : ComplexVec n → Y} (h : C.IsLocalSection O σ) {ξ : ComplexVec n}
    (hξ : ξ ∈ O) : ContinuousAt σ ξ := by
  obtain ⟨h1, -, h3, -⟩ := isLocalSection_iff.1 h
  exact h3.continuousAt (h1.mem_nhds hξ)

lemma eventually_mem_and_proj_eq {O : Set (ComplexVec n)} {σ : ComplexVec n → Y} (h : C.IsLocalSection O σ) {ξ : ComplexVec n}
    (hξ : ξ ∈ O) : ∀ᶠ η in 𝓝 ξ, η ∈ O ∧ C.p (σ η) = η := by
  obtain ⟨h1, -, -, h4⟩ := isLocalSection_iff.1 h
  exact (show ∀ᶠ η in 𝓝 ξ, η ∈ O from h1.mem_nhds hξ).mono fun η hη => ⟨hη, h4 η hη⟩

lemma mem_domain_of_isLocalSection {O : Set (ComplexVec n)} {σ : ComplexVec n → Y} (h : C.IsLocalSection O σ) {ξ : ComplexVec n}
    (hξ : ξ ∈ O) : σ ξ ∈ C.domain4 := by
  obtain ⟨-, h2, -, h4⟩ := isLocalSection_iff.1 h
  show C.p (σ ξ) ∈ C.base
  rw [h4 ξ hξ]
  exact h2 hξ

lemma sec_eventuallyEq_of_local_lift (hC : C.Good) {y : Y} (hy : y ∈ C.domain4) {τ : ComplexVec n → Y} {ξ : ComplexVec n}
    (hc : ContinuousAt τ ξ) (h0 : τ ξ = y) (hp : ∀ᶠ η in 𝓝 ξ, C.p (τ η) = η) :
    C.sec y =ᶠ[𝓝 ξ] τ := by
  subst h0
  have h1 : ∀ᶠ η in 𝓝 ξ, C.sec (τ ξ) (C.p (τ η)) = τ η := hc.eventually (hC.sec _ hy).2
  filter_upwards [h1, hp] with η h1 hp
  rw [hp] at h1
  exact h1

lemma sec_eventuallyEq_section (hC : C.Good) {O : Set (ComplexVec n)} {σ : ComplexVec n → Y} (h : C.IsLocalSection O σ)
    {ξ : ComplexVec n} (hξ : ξ ∈ O) : C.sec (σ ξ) =ᶠ[𝓝 ξ] σ :=
  sec_eventuallyEq_of_local_lift hC (mem_domain_of_isLocalSection h hξ) (continuousAt_of_isLocalSection h hξ) rfl ((eventually_mem_and_proj_eq h hξ).mono fun _ h => h.2)

omit [MeasurableSpace Y] in
lemma eventually_ne_of_continuousAt [T2Space Y] {τ τ' : ComplexVec n → Y} {ξ : ComplexVec n} (hc : ContinuousAt τ ξ)
    (hc' : ContinuousAt τ' ξ) (hNonzero : τ ξ ≠ τ' ξ) : ∀ᶠ η in 𝓝 ξ, τ η ≠ τ' η := by
  obtain ⟨u, v, hu, hWitness, huv⟩ := t2_separation_nhds hNonzero
  filter_upwards [hc.eventually hu, hc'.eventually hWitness] with η h1 h2
  exact huv.ne_of_mem h1 h2

lemma sec_isLocalSection_and_apply (hC : C.Good) {x : Y} (hx : x ∈ C.domain4) :
    (∃ O, C.IsLocalSection O (C.sec x) ∧ C.p x ∈ O) ∧ C.sec x (C.p x) = x :=
  ⟨(hC.sec x hx).1, (hC.sec x hx).2.self_of_nhds⟩


lemma chart_properties_of_is_growth_function (point_bound_inputs : GaloisBasis) (hC : C.Good) : C.ChartProperties := by
  have := hC.t2
  have := hC.borel
  refine ⟨?restrict, fun x hx => (sec_isLocalSection_and_apply hC hx).2, ?cover5, fun O σ hO => ?hAddition3, ?unique,
    ?proper, ?smooth, ?pull, ?holomorphic_criterion, ?lift⟩
  case restrict =>
    intro B hB hBSub
    refine ⟨hC.t2, hC.second, hC.borel, hB, hC.cont, ?_, ?_, ?_⟩
    · intro x hx
      have hxd : x ∈ C.domain4 := hBSub hx
      obtain ⟨O, hO, hxMem23⟩ := (hC.sec x hxd).1
      obtain ⟨h1, -, h3, h4⟩ := isLocalSection_iff.1 hO
      exact ⟨⟨O ∩ B, isLocalSection_iff.2 ⟨h1.inter hB, inter_subset_right, h3.mono inter_subset_left,
        fun ξ hξ => h4 ξ hξ.1⟩, hxMem23, hx⟩, (hC.sec x hxd).2⟩
    · intro O hO hc hSub
      obtain ⟨d, σ, hs, hb⟩ := hC.split O hO hc (hSub.trans hBSub)
      refine ⟨d, σ, fun i => ?_, hb⟩
      obtain ⟨h1, -, h3, h4⟩ := isLocalSection_iff.1 (hs i)
      exact isLocalSection_iff.2 ⟨h1, hSub, h3, h4⟩
    · intro g hg
      have hm : MeasurableSet (C.p ⁻¹' B) := (hB.preimage hC.cont).measurableSet
      show ∫⁻ x, g x ∂(C.μ.restrict (C.p ⁻¹' B)) = ∫⁻ ξ in B, ∑' x : C.p ⁻¹' {ξ}, g x
      rw [← lintegral_indicator hm, hC.mass _ (hg.indicator hm)]
      have hFiberSum : ∀ ξ, ∑' x : C.p ⁻¹' {ξ}, (C.p ⁻¹' B).indicator g x =
          B.indicator (fun ξ => ∑' x : C.p ⁻¹' {ξ}, g x) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ B
        · rw [indicator_of_mem hξ]
          refine tsum_congr fun x => indicator_of_mem ?_ g
          show C.p x.1 ∈ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
        · rw [indicator_of_notMem hξ]
          refine (tsum_congr fun x => indicator_of_notMem ?_ g).trans tsum_zero
          show C.p x.1 ∉ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
      simp_rw [hFiberSum]
      rw [lintegral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
        inter_eq_left.2 hBSub]
  case cover5 =>
    intro x hx
    obtain ⟨O, hO, hxMem23⟩ := (sec_isLocalSection_and_apply hC hx).1
    filter_upwards [eventually_mem_and_proj_eq hO hxMem23] with ξ hξ
    exact ⟨mem_domain_of_isLocalSection hO hξ.1, hξ.2, sec_eventuallyEq_section hC hO hξ.1⟩
  case hAddition3 =>
    refine ⟨?_, fun ξ hξ => sec_eventuallyEq_section hC hO hξ⟩
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨hOo, -, -, h4⟩ := isLocalSection_iff.1 hO
    have hpc : Tendsto C.p (𝓝 (σ ξ)) (𝓝 ξ) := by
      have := hC.cont.tendsto (σ ξ)
      rwa [h4 ξ hξ] at this
    have h2 := hpc.eventually ((sec_eventuallyEq_section hC hO hξ).and (hOo.mem_nhds hξ : ∀ᶠ η in 𝓝 ξ, η ∈ O))
    filter_upwards [(hC.sec _ (mem_domain_of_isLocalSection hO hξ)).2, h2] with w h1 h2
    exact ⟨C.p w, h2.2, h2.1.symm.trans h1⟩
  case unique =>
    rintro O σ σ' hO hOOpen2 hpre ⟨hOpen, hGen, he⟩ ξ₁ hMemTarg
    by_contra hFirstNonzero
    have hopen : ∀ ξ ∈ O, σ ξ = σ' ξ → ∀ᶠ η in 𝓝 ξ, σ η = σ' η := by
      intro ξ hξ h
      have a := sec_eventuallyEq_section hC hO hξ
      have b := sec_eventuallyEq_of_local_lift hC (mem_domain_of_isLocalSection hO hξ) (continuousAt_of_isLocalSection hOOpen2 hξ) h.symm
        ((eventually_mem_and_proj_eq hOOpen2 hξ).mono fun _ h => h.2)
      exact a.symm.trans b
    obtain ⟨ζ, hZetaMem, hZetaMemNe, hZetaProp⟩ := hpre (interior {ξ | σ ξ = σ' ξ}) (interior {ξ | σ ξ ≠ σ' ξ})
      isOpen_interior isOpen_interior
      (fun ξ hξ => by
        by_cases h : σ ξ = σ' ξ
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen ξ hξ h))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 (eventually_ne_of_continuousAt (continuousAt_of_isLocalSection hO hξ)
            (continuousAt_of_isLocalSection hOOpen2 hξ) h)))
      ⟨hOpen, hGen, mem_interior_iff_mem_nhds.2 (hopen hOpen hGen he)⟩
      ⟨ξ₁, hMemTarg, mem_interior_iff_mem_nhds.2 (eventually_ne_of_continuousAt (continuousAt_of_isLocalSection hO hMemTarg) (continuousAt_of_isLocalSection hOOpen2 hMemTarg) hFirstNonzero)⟩
    have hu : ζ ∈ {ξ | σ ξ = σ' ξ} := interior_subset hZetaMemNe
    have hWitness : ζ ∈ {ξ | σ ξ ≠ σ' ξ} := interior_subset hZetaProp
    exact hWitness hu
  case proper =>
    intro K hK hKSub
    have hPreClosed : IsClosed (C.p ⁻¹' K) := hK.isClosed.preimage hC.cont
    have hε : ∀ ξ ∈ K, ∃ ε > 0, ball ξ ε ⊆ C.base := fun ξ hξ =>
      Metric.isOpen_iff.1 hC.isOpen ξ (hKSub hξ)
    choose! ε hε0 hEpsSq using hε
    have hLocalSplit : ∀ ξ, ∃ (d : ℕ) (σ : Fin d → ComplexVec n → Y), ξ ∈ K → C.IsFiberTrivialization (ball ξ (ε ξ)) σ := by
      intro ξ
      by_cases hξ : ξ ∈ K
      · obtain ⟨d, σ, h⟩ := hC.split _ isOpen_ball (convex_ball _ _) (hEpsSq ξ hξ)
        exact ⟨d, σ, fun _ => h⟩
      · exact ⟨0, Fin.elim0, fun h => absurd h hξ⟩
    choose d σ hσ using hLocalSplit
    obtain ⟨t, hTSub, hcov⟩ := hK.elim_nhds_subcover (fun ξ => ball ξ (ε ξ / 2))
      (fun ξ hξ => ball_mem_nhds ξ (half_pos (hε0 ξ hξ)))
    let S : ComplexVec n → Set Y := fun ξ =>
      ⋃ i : Fin (d ξ), Set.image (σ ξ i) (K ∩ closedBall ξ (ε ξ / 2))
    refine IsCompact.of_isClosed_subset (s := ⋃ ξ ∈ t, S ξ)
      (t.isCompact_biUnion fun ξ hξ => isCompact_iUnion fun i => ?_) hPreClosed ?_
    · have hBallSpec4 := hTSub ξ hξ
      refine (hK.inter_right isClosed_closedBall).image_of_continuousOn ?_
      obtain ⟨-, -, h3, -⟩ := isLocalSection_iff.1 ((hσ ξ hBallSpec4).1 i)
      exact h3.mono fun η hη => mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hη.2)
        (half_lt_self (hε0 ξ hBallSpec4)))
    · intro z hz
      obtain ⟨ξ, hXiMem, hZBall⟩ := mem_iUnion₂.1 (hcov hz)
      have hBallSpec4 := hTSub ξ hXiMem
      have hPZBall : C.p z ∈ ball ξ (ε ξ) :=
        mem_ball.2 (lt_trans (mem_ball.1 hZBall) (half_lt_self (hε0 ξ hBallSpec4)))
      obtain ⟨i, -, hi⟩ := ((hσ ξ hBallSpec4).2 (C.p z) hPZBall).surjOn
        (show z ∈ C.p ⁻¹' {C.p z} from rfl)
      exact mem_iUnion₂.2 ⟨ξ, hXiMem, mem_iUnion.2 ⟨i, ⟨C.p z, ⟨hz, mem_closedBall.2
        (le_of_lt (mem_ball.1 hZBall))⟩, hi⟩⟩⟩
  case smooth =>
    intro E _ _ f hf
    refine ⟨fun x hx => ?_, fun O σ hO ξ hξ => ?_⟩
    · have h1 : ContinuousAt ((f ∘ C.sec x) ∘ C.p) x :=
        (hf x hx).continuousAt.comp hC.cont.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(hC.sec x hx).2] with y hy
      simp only [Function.comp_apply, hy]
    · have h1 := hf _ (mem_domain_of_isLocalSection hO hξ)
      rw [(isLocalSection_iff.1 hO).2.2.2 ξ hξ] at h1
      exact (h1.congr_of_eventuallyEq ((sec_eventuallyEq_section hC hO hξ).fun_comp f).symm).contDiffWithinAt
  case pull =>
    intro E f x hx
    obtain ⟨O, hO, hxMem23⟩ := (sec_isLocalSection_and_apply hC hx).1
    filter_upwards [eventually_mem_and_proj_eq hO hxMem23] with ξ h
    show f (C.p (C.sec x ξ)) = f ξ
    rw [h.2]
  case holomorphic_criterion =>
    intro f hf
    have hat : ∀ O σ, C.IsLocalSection O σ → ∀ ξ ∈ O, DifferentiableAt ℂ (f ∘ σ) ξ := by
      intro O σ hO ξ hξ
      have h1 := hf _ (mem_domain_of_isLocalSection hO hξ)
      rw [(isLocalSection_iff.1 hO).2.2.2 ξ hξ] at h1
      exact h1.congr_of_eventuallyEq ((sec_eventuallyEq_section hC hO hξ).fun_comp f).symm
    have han : ∀ x ∈ C.domain4, AnalyticAt ℂ (f ∘ C.sec x) (C.p x) := by
      intro x hx
      obtain ⟨O, hO, hxMem23⟩ := (sec_isLocalSection_and_apply hC hx).1
      exact ((point_bound_inputs.holomorphic_criterion n O (isLocalSection_iff.1 hO).1).1 (f ∘ C.sec x)
        (fun ξ hξ => (hat O _ hO ξ hξ).differentiableWithinAt)).1 (C.p x) hxMem23
    exact ⟨fun x hx => (han x hx).contDiffAt.restrict_scalars ℝ, han,
      fun O σ hO ξ hξ => (hat O σ hO ξ hξ).differentiableWithinAt⟩
  case lift =>
    intro E _ _ O σ θ hO hθ hcs hSupp
    obtain ⟨hOo, hOpenImage, -, h4⟩ := isLocalSection_iff.1 hO
    have hLiftEq : ∀ x ∈ σ '' O, C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [h4 ξ hξ]
      filter_upwards [sec_eventuallyEq_section hC hO hξ, hOo.mem_nhds hξ] with η h1 h2
      show (σ '' O).indicator (θ ∘ C.p) (C.sec (σ ξ) η) = θ η
      rw [h1, indicator_of_mem (mem_image_of_mem σ h2)]
      show θ (C.p (σ η)) = θ η
      rw [h4 η h2]
    have hout : ∀ x ∈ C.domain4, x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0 := by
      intro x hx hxMem23
      obtain ⟨⟨O', hOOpen2, hSecLocal⟩, hRest⟩ := sec_isLocalSection_and_apply hC hx
      by_cases ht : C.p x ∈ tsupport θ
      · have hξ : C.p x ∈ O := hSupp ht
        have hNonzero : C.sec x (C.p x) ≠ σ (C.p x) := by
          rw [hRest]
          exact fun h => hxMem23 ⟨_, hξ, h.symm⟩
        filter_upwards [eventually_ne_of_continuousAt (continuousAt_of_isLocalSection hOOpen2 hSecLocal) (continuousAt_of_isLocalSection hO hξ) hNonzero, eventually_mem_and_proj_eq hOOpen2 hSecLocal]
          with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        refine indicator_of_notMem ?_ _
        rintro ⟨η', hEtaMem, he⟩
        have : η' = η := by rw [← h4 η' hEtaMem, he, h2.2]
        subst this
        exact h1 he.symm
      · have hNotSupp : ∀ᶠ η in 𝓝 (C.p x), η ∉ tsupport θ :=
          (isClosed_tsupport θ).isOpen_compl.mem_nhds ht
        filter_upwards [hNotSupp, eventually_mem_and_proj_eq hOOpen2 hSecLocal] with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        by_cases hm : C.sec x η ∈ σ '' O
        · rw [indicator_of_mem hm]
          show θ (C.p (C.sec x η)) = 0
          rw [h2.2]
          exact image_eq_zero_of_notMem_tsupport h1
        · exact indicator_of_notMem hm _
    refine ⟨fun x hx => ?_, ⟨hcs.isCompact, hSupp.trans hOpenImage, fun x hx ht => ?_⟩,
      fun x hx => ⟨hLiftEq x, hout x hx⟩⟩
    · by_cases hm : x ∈ σ '' O
      · exact hθ.contDiffAt.congr_of_eventuallyEq (hLiftEq x hm)
      · exact (contDiff_const (c := (0 : E))).contDiffAt.congr_of_eventuallyEq (hout x hx hm)
    · show (σ '' O).indicator (θ ∘ C.p) x = 0
      by_cases hm : x ∈ σ '' O
      · rw [indicator_of_mem hm]
        exact image_eq_zero_of_notMem_tsupport (f := θ) ht
      · exact indicator_of_notMem hm _

end meromorphic_germ_dvr_facts

theorem meromorphic_germ_dvr_facts : DeriveCoverGermFacts := by
  intro point_bound_inputs n Y _ _ C hC
  exact _root_.ArithmeticCore.MilnorWood2.TensorValuationExtension.meromorphic_germ_dvr_facts.chart_properties_of_is_growth_function point_bound_inputs hC

end ArithmeticCore.MilnorWood2.TensorValuationExtension
