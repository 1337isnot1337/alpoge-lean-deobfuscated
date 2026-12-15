/- Reading edition
Shows a weak solution of a ∂̄ equation agrees almost everywhere with a smooth solution
when a smooth one exists, using weak holomorphy regularity, and transfers this to germs on
a cover.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)


namespace regularity_step

open MeasureTheory Set Filter Topology
open Hyperbolic2 (ComplexVec wirtingerDbar restrictToVar isTestFunctionOn)
open scoped ContDiff

theorem smooth_rep_of_weak_dbar (hk : GaloisBasis) (hw : weylLemmaDbar) {n : ℕ} {B : Set (ComplexVec n)} {w g : ComplexVec n → ℂ}
    {v : ComplexVec n → ComplexVec n} (hB : IsOpen B) (hwk : HasWeakDbar B w v) (hg : ContDiffOn ℝ ∞ g B)
    (hgPderiv : ∀ ξ ∈ B, dbar g ξ = v ξ) :
    ∃ f : ComplexVec n → ℂ, ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, dbar f ξ = v ξ) ∧
      w =ᵐ[volume.restrict B] f := by
  have hBMeas : MeasurableSet B := hB.measurableSet
  have hgl : LocallyIntegrableOn g B volume := hg.continuousOn.locallyIntegrableOn hBMeas
  have hOrthogonal : ∀ θ, isTestFunctionOn B θ → ∀ j,
      ∫ y in B, (fun y => w y - g y) y * wirtingerDbar θ y (restrictToVar j) = 0 := by
    intro θ hθ j
    obtain ⟨-, -, -, hdt, -, hRestrictSpec⟩ := hk.second.parts n B g θ (restrictToVar j) hB hg hθ
    have hpg : ∫ y in B, g y * wirtingerDbar θ y (restrictToVar j) = -∫ y in B, wirtingerDbar g y (restrictToVar j) * θ y := hRestrictSpec
    have hw1 : ∫ y in B, w y * wirtingerDbar θ y (restrictToVar j) = -∫ y in B, v y j * θ y := hwk.2 θ hθ j
    have hK : IsCompact (tsupport fun z => wirtingerDbar θ z (restrictToVar j)) := hdt.2.1.isCompact
    have hdtSpec := hdt.2.2
    have hc : ContinuousOn (fun z => wirtingerDbar θ z (restrictToVar j)) (tsupport fun z => wirtingerDbar θ z (restrictToVar j)) :=
      hdt.1.continuous.continuousOn
    have hwIntegrable : IntegrableOn (fun y => w y * wirtingerDbar θ y (restrictToVar j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => wirtingerDbar θ z (restrictToVar j)) ?_ hBMeas ?_
      · exact ((hwk.1.mono_set hdtSpec).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have hgIntegrable : IntegrableOn (fun y => g y * wirtingerDbar θ y (restrictToVar j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => wirtingerDbar θ z (restrictToVar j)) ?_ hBMeas ?_
      · exact ((hgl.mono_set hdtSpec).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have e1 : ∫ y in B, (fun y => w y - g y) y * wirtingerDbar θ y (restrictToVar j) =
        (∫ y in B, w y * wirtingerDbar θ y (restrictToVar j)) - ∫ y in B, g y * wirtingerDbar θ y (restrictToVar j) := by
      have := integral_sub hwIntegrable hgIntegrable
      simp only [sub_mul] at this ⊢
      exact this
    have e2 : ∫ y in B, wirtingerDbar g y (restrictToVar j) * θ y = ∫ y in B, v y j * θ y :=
      setIntegral_congr_fun hBMeas fun ξ hξ => by
        show dbar g ξ j * θ ξ = v ξ j * θ ξ
        rw [hgPderiv ξ hξ]
    rw [e1, hw1, hpg, e2]
    ring
  obtain ⟨h, hh, hae⟩ := hw n B (fun y => w y - g y) hB (hwk.1.sub hgl) hOrthogonal
  have han := ((hk.holomorphic_criterion n B hB).1 h hh).1
  have hContDiffOn : ContDiffOn ℝ ∞ h B := (han.contDiffOn hB.uniqueDiffOn).restrict_scalars ℝ
  refine ⟨fun y => g y + h y, hg.add hContDiffOn, fun ξ hξ => ?_, ?_⟩
  · have dg : DifferentiableAt ℝ g ξ := (hg.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have hDiffAt : DifferentiableAt ℝ h ξ :=
      (hContDiffOn.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have h0 : dbar h ξ = 0 := (hk.first.holomorphic_criterion n h ξ hDiffAt).1 (han ξ hξ).differentiableAt
    funext j
    have := (hk.first.ring n g h ξ (restrictToVar j) dg hDiffAt).2.1
    show wirtingerDbar (fun z => g z + h z) ξ (restrictToVar j) = v ξ j
    rw [this, ← hgPderiv ξ hξ]
    show dbar g ξ j + dbar h ξ j = dbar g ξ j
    rw [h0]
    simp
  · filter_upwards [hae] with y hy
    show w y = g y + h y
    rw [← hy]
    ring

theorem exists_local_smooth_dbar_representative (hk : CoverAnalysisFoundations) (hw : weylLemmaDbar) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : MeasuredChart Y n) (hC : C.Good) (u : Y → ℂ) (v : Y → ComplexVec n)
    (hWitness : C.IsAdmissibleZeta v) (hu : ∀ O σ, C.IsLocalSection O σ → HasWeakDbar O (u ∘ σ) (v ∘ σ)) (x : Y)
    (hx : x ∈ C.domain4) :
    ∃ (B : Set (ComplexVec n)) (f : ComplexVec n → ℂ), C.IsLocalSection B (C.sec x) ∧ C.p x ∈ B ∧
      ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, dbar f ξ = v (C.sec x ξ)) ∧
      (u ∘ C.sec x) =ᵐ[volume.restrict B] f := by
  obtain ⟨⟨O, hO, hxMemO⟩, -⟩ := hC.sec x hx
  obtain ⟨g, hg⟩ := hWitness x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hg
  have hB : C.IsLocalSection (O ∩ U) (C.sec x) :=
    ⟨hO.1.inter hUo, inter_subset_left.trans hO.2.1, hO.2.2.1.mono inter_subset_left,
      fun ξ hξ => hO.2.2.2 ξ hξ.1⟩
  obtain ⟨f, hf1, hf2, hfProp⟩ := smooth_rep_of_weak_dbar hk.toGaloisBasis hw hB.1 (hu _ _ hB)
    (fun ξ hξ => (hU ξ hξ.2).1.contDiffWithinAt) (fun ξ hξ => (hU ξ hξ.2).2)
  exact ⟨O ∩ U, f, hB, ⟨hxMemO, hxU⟩, hf1, hf2, hfProp⟩

theorem regularity_step2 : RegularityStep := by
  intro hk hw n Y _ _ C u v hC hWitness hu
  have := hC.t2
  have := hC.second
  have := hC.borel
  have hG : C.ChartProperties := hk.germ n Y C hC
  have hM : C.CoverMeasureFacts := hk.mass n Y C hC
  choose! B f hB using exists_local_smooth_dbar_representative hk hw C hC u v hWitness hu
  set u' : Y → ℂ := fun y => f y (C.p y) with hu'
  have key : ∀ x ∈ C.domain4, ∀ ξ ∈ B x, u' (C.sec x ξ) = f x ξ := by
    intro x hx ξ hξ
    obtain ⟨hS, -, hfc, -, hae⟩ := hB x hx
    have hpy : C.p (C.sec x ξ) = ξ := hS.2.2.2 ξ hξ
    have hy : C.sec x ξ ∈ C.domain4 := by
      show C.p (C.sec x ξ) ∈ C.base
      rw [hpy]
      exact hS.2.1 hξ
    obtain ⟨hS', hyMem, hf, -, haeAux⟩ := hB _ hy
    rw [hpy] at hyMem
    obtain ⟨T, hT, hTOpen, hTEventually⟩ := eventually_nhds_iff.1 ((hG.hAddition3 _ _ hS).2 ξ hξ)
    have hInterOpen : IsOpen (T ∩ B x ∩ B (C.sec x ξ)) := (hTOpen.inter hS.1).inter hS'.1
    have hWx : T ∩ B x ∩ B (C.sec x ξ) ⊆ B x := inter_subset_left.trans inter_subset_right
    have h1 : f (C.sec x ξ) =ᵐ[volume.restrict (T ∩ B x ∩ B (C.sec x ξ))] f x := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (s := T ∩ B x ∩ B (C.sec x ξ)) inter_subset_right haeAux
      have a2 := ae_restrict_of_ae_restrict_of_subset hWx hae
      filter_upwards [a1, a2, ae_restrict_mem hInterOpen.measurableSet] with z h1 h2 hz
      rw [← h1, ← h2]
      simp only [Function.comp_apply]
      rw [hT z hz.1.1]
    have := Measure.eqOn_open_of_ae_eq h1 hInterOpen (hf.continuousOn.mono inter_subset_right)
      (hfc.continuousOn.mono hWx)
    show f (C.sec x ξ) (C.p (C.sec x ξ)) = f x ξ
    rw [hpy]
    exact this ⟨⟨hTEventually, hξ⟩, hyMem⟩
  have hloc : ∀ x ∈ C.domain4, u' ∘ C.sec x =ᶠ[𝓝 (C.p x)] f x := by
    intro x hx
    obtain ⟨hS, hxB, -⟩ := hB x hx
    filter_upwards [hS.1.mem_nhds hxB] with ξ hξ using key x hx ξ hξ
  refine ⟨u', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hS, hxB, hfc, -⟩ := hB x hx
    exact (hfc.contDiffAt (hS.1.mem_nhds hxB)).congr_of_eventuallyEq (hloc x hx)
  · obtain ⟨hS, hxB, -, hgr, -⟩ := hB x hx
    show dbar (u' ∘ C.sec x) (C.p x) = v x
    have e : dbar (u' ∘ C.sec x) (C.p x) = dbar (f x) (C.p x) := by
      funext j
      simp only [dbar, Hyperbolic2.wirtingerDbar, (hloc x hx).fderiv_eq (𝕜 := ℝ)]
    rw [e, hgr _ hxB, hG.secAtPoint x hx]
  · have hSo : ∀ x ∈ C.domain4, IsOpen (C.sec x '' B x) := fun x hx => (hG.hAddition3 _ _ (hB x hx).1).1
    obtain ⟨T, hTSubset, hTCountable, hTU⟩ :=
      TopologicalSpace.isOpen_biUnion_countable C.domain4 (fun x => C.sec x '' B x) hSo
    have hcov : C.domain4 ⊆ ⋃ x ∈ T, C.sec x '' B x := by
      rw [hTU]
      intro x hx
      exact mem_biUnion hx ⟨C.p x, (hB x hx).2.1, hG.secAtPoint x hx⟩
    have hmeas : MeasurableSet (⋃ x ∈ T, C.sec x '' B x) :=
      (isOpen_biUnion fun x hx => hSo x (hTSubset hx)).measurableSet
    have h1 : ∀ᵐ y ∂C.μ.restrict (⋃ x ∈ T, C.sec x '' B x), u' y = u y := by
      rw [ae_restrict_biUnion_iff (fun x => C.sec x '' B x) hTCountable]
      intro x hxT
      have hx := hTSubset hxT
      obtain ⟨hS, -, -, -, hae⟩ := hB x hx
      rw [(hM.ae_and_lintegral_on_section_image _ _ hS).1 (fun y => u' y = u y)]
      filter_upwards [hae, ae_restrict_mem hS.1.measurableSet] with ξ h1 h2
      rw [key x hx ξ h2]
      exact h1.symm
    filter_upwards [hM.aeMemDomain, (ae_restrict_iff' hmeas).1 h1] with y hy h
    exact h (hcov hy)

end regularity_step

theorem regularity_step : RegularityStep := by
  exact regularity_step.regularity_step2

end ArithmeticCore.MilnorWood2.TensorValuationExtension
