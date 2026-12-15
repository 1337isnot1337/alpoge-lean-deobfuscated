/- Reading edition
Transfers local sections of a finite polynomial cover into a subtype cover via a
truncating map and proves sections agreeing at one point agree nearby, assembling cover
structure.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace finite_cover_structure_assembly

open MeasureTheory Set Filter Topology Hyperbolic2
open scoped ENNReal

variable {n : ℕ} {X : Type} [TopologicalSpace X] (U : BranchedDomain X n)

open Classical in
def sectionToSubtype (z : U.Ω) (σ : ComplexVec n → X) (ξ : ComplexVec n) : U.Ω :=
  if h : σ ξ ∈ U.Ω then ⟨σ ξ, h⟩ else z

omit [TopologicalSpace X] in
theorem coe_towerImage_of_mem {z : U.Ω} {σ : ComplexVec n → X} {ξ : ComplexVec n} (h : σ ξ ∈ U.Ω) :
    (sectionToSubtype U z σ ξ : X) = σ ξ := by
  simp [sectionToSubtype, h]

theorem isLocalSection_towerImage [MeasurableSpace U.Ω] (hU : U.IsFiniteCover) (C : MeasuredChart U.Ω n)
    (hp : ∀ x, C.p x = U.p x) (hb : C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}) (z : U.Ω)
    {O : Set (ComplexVec n)} {σ : ComplexVec n → X} (h : U.IsLocalSection O σ) : C.IsLocalSection O (sectionToSubtype U z σ) := by
  obtain ⟨hO, hc, hσ⟩ := h
  refine ⟨hO, fun ξ hξ => ?_, ?_, fun ξ hξ => ?_⟩
  · rw [hb]
    have := hU.2.1 _ (hσ ξ hξ).1
    rwa [(hσ ξ hξ).2] at this
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr fun ξ hξ => coe_towerImage_of_mem U (hσ ξ hξ).1
  · rw [hp, coe_towerImage_of_mem U (hσ ξ hξ).1, (hσ ξ hξ).2]

theorem eventually_eq_of_sections_eq_at (hLocalInverse2 : ∀ O σ, U.IsLocalSection O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x)
    {O O' : Set (ComplexVec n)} {σ τ : ComplexVec n → X} (hσ : U.IsLocalSection O σ) (hτ : U.IsLocalSection O' τ)
    {ξ : ComplexVec n} (hξ : ξ ∈ O) (hXiMem13 : ξ ∈ O') (he : σ ξ = τ ξ) : σ =ᶠ[𝓝 ξ] τ := by
  have hO : O ∈ 𝓝 ξ := hσ.1.mem_nhds hξ
  have ht : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (τ ξ)) := by
    rw [← he, tendsto_nhdsWithin_iff]
    exact ⟨(hσ.2.1.continuousAt hO).tendsto,
      Filter.mem_of_superset hO fun η h => (hσ.2.2 η h).1⟩
  filter_upwards [ht.eventually (hLocalInverse2 O' τ hτ ξ hXiMem13), hO] with η h1 h2
  rw [(hσ.2.2 η h2).2] at h1
  exact h1.symm

end finite_cover_structure_assembly

open finite_cover_structure_assembly MeasureTheory Set Filter Topology Hyperbolic2 in
open scoped ENNReal in
open Classical in
theorem finite_cover_structure_assembly : DeriveMeasuredCoverModel := by
  intro hSetup5 directionBound hFoundation2 n X _ U _ _ hU
  obtain ⟨hpc, -, hsplit, hLocalInverse2, hMeasure, -, -, -⟩ := directionBound n X U hU
  obtain ⟨⟨hMAux, hFoundationB, -, hμ⟩, -⟩ := hFoundation2 n X U hU
  obtain ⟨μ, -, -, hMu⟩ := hμ
  have hbase : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  have hex : ∀ x : U.Ω, ∃ (O : Set (ComplexVec n)) (σ : ComplexVec n → X),
      U.IsLocalSection O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x
    have h0 : U.IsRegularAlong 0 := fun O σ _ => (differentiableOn_const (0 : ℂ)).congr fun _ _ => rfl
    obtain ⟨O, σ, hs, hO, hx, -⟩ := (hMeasure 0).1 h0 x x.2
    exact ⟨O, σ, hs, hO, hx⟩
  choose O σ hs hO hx using hex
  let C : MeasuredChart U.Ω n :=
    ⟨fun x => U.p x, fun x => sectionToSubtype U x (σ x), {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}, μ⟩
  have hChartLocal : ∀ (z : U.Ω) {O' : Set (ComplexVec n)} {τ : ComplexVec n → X}, U.IsLocalSection O' τ →
      C.IsLocalSection O' (sectionToSubtype U z τ) := fun z _ _ h => isLocalSection_towerImage U hU C (fun _ => rfl) rfl z h
  refine ⟨C, ⟨hMAux, hFoundationB, inferInstance, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, rfl, ?_, ?_⟩
  · exact isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  · exact continuousOn_iff_continuous_domRestrict.mp hpc
  · intro x _
    refine ⟨⟨O x, hChartLocal x (hs x), hO x⟩, ?_⟩
    have hT : Tendsto (fun y : U.Ω => (y : X)) (𝓝 x) (𝓝[U.Ω] (x : X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Filter.Eventually.of_forall fun y => y.2⟩
    have h1 := hLocalInverse2 _ _ (hs x) _ (hO x)
    rw [hx x] at h1
    filter_upwards [hT.eventually h1] with y hy
    apply Subtype.ext
    change ((sectionToSubtype U x (σ x) (U.p y) : U.Ω) : X) = y
    rw [coe_towerImage_of_mem U (by rw [hy]; exact y.2), hy]
  · intro O' hChart hc hsub
    rcases isEmpty_or_nonempty U.Ω with hE | hN
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun ξ _ =>
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun y _ => isEmptyElim y⟩⟩
    obtain ⟨z⟩ := hN
    obtain ⟨τ, hτ, hbij⟩ := hsplit O' hChart hc fun ξ h => hsub h
    refine ⟨U.indexWeight, fun i => sectionToSubtype U z (τ i), ⟨fun i => hChartLocal z (hτ i), fun ξ hξ => ?_⟩⟩
    have hb := hbij ξ hξ
    have hm : ∀ i, τ i ξ ∈ U.stableLead ξ := fun i => hb.mapsTo (mem_univ i)
    refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun y hy => ?_⟩
    · change U.p (sectionToSubtype U z (τ i) ξ : X) = ξ
      rw [coe_towerImage_of_mem U (hm i).1]
      exact (hm i).2
    · apply hb.injOn (mem_univ i) (mem_univ j)
      have := congrArg Subtype.val hij
      simp only at this
      rwa [coe_towerImage_of_mem U (hm i).1, coe_towerImage_of_mem U (hm j).1] at this
    · obtain ⟨i, -, hi⟩ := hb.surjOn (show (y : X) ∈ U.stableLead ξ from ⟨y.2, hy⟩)
      refine ⟨i, mem_univ i, Subtype.ext ?_⟩
      simp only at hi ⊢
      rw [coe_towerImage_of_mem U (hm i).1, hi]
  · intro g hg
    let g' : X → ℝ≥0∞ := fun y => if h : y ∈ U.Ω then g ⟨y, h⟩ else 0
    have hr : U.Ω.domRestrict g' = g := funext fun x => by simp [Set.domRestrict, g', x.2]
    obtain ⟨-, hm⟩ := hMu g' (by rw [hr]; exact hg)
    have hg' : ∀ x : U.Ω, g' x = g x := fun x => by simp [g', x.2]
    calc ∫⁻ x, g x ∂C.μ = ∫⁻ x, g' x ∂μ := lintegral_congr fun x => (hg' x).symm
      _ = ∫⁻ ξ, ∑' x : U.stableLead ξ, g' x := hm.symm
      _ = ∫⁻ ξ in C.base, ∑' x : U.stableLead ξ, g' x := by
        refine (setLIntegral_eq_of_support_subset fun ξ hξ => ?_).symm
        by_contra hn
        apply hξ
        have : IsEmpty (U.stableLead ξ) :=
          ⟨fun y => hn ((show U.p y = ξ from y.2.2) ▸ hbase y y.2.1)⟩
        exact tsum_empty
      _ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
        refine lintegral_congr fun ξ => ?_
        let e : (C.p ⁻¹' {ξ}) ≃ U.stableLead ξ :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact (e.tsum_eq fun y => g' y).symm.trans (tsum_congr fun x => hg' x.1)
  · intro f
    constructor
    · intro hf x _
      have hN : O x ∈ 𝓝 (U.p x) := (hs x).1.mem_nhds (hO x)
      refine ((hf _ _ (hs x)).differentiableAt hN).congr_of_eventuallyEq ?_
      filter_upwards [hN] with η hη
      change f (sectionToSubtype U x (σ x) η : X) = f (σ x η)
      rw [coe_towerImage_of_mem U ((hs x).2.2 η hη).1]
    · intro hf O' τ hτ ξ hξ
      let x : U.Ω := ⟨τ ξ, (hτ.2.2 ξ hξ).1⟩
      have hpx : U.p x = ξ := (hτ.2.2 ξ hξ).2
      have hd := hf x (hbase x x.2)
      have hXiMem : ξ ∈ O x := hpx ▸ hO x
      have he : τ ξ = σ x ξ := by
        have := hx x
        rw [hpx] at this
        exact this.symm
      have hg := eventually_eq_of_sections_eq_at U hLocalInverse2 hτ (hs x) hξ hXiMem he
      have hN : O x ∈ 𝓝 ξ := (hs x).1.mem_nhds hXiMem
      rw [show C.p x = ξ from hpx] at hd
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hg, hN] with η h1 h2
      change f (τ η) = f (sectionToSubtype U x (σ x) η : X)
      rw [coe_towerImage_of_mem U ((hs x).2.2 η h2).1, h1]
  · exact fun g hg => (hMu g hg).2

end ArithmeticCore.MilnorWood2.TensorValuationExtension
