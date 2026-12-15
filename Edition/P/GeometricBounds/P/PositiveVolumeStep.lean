/- Reading edition
Derives local ball sections, countable connected-component representatives, and positive
projection volume for regular coverings to prove the positive volume step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Core
open Hyperbolic2 (ComplexVec)

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

private lemma exists_local_ball_section (l : BoxEstimates) {V : BranchedDomain Y m} (hV : V.IsFiniteCover) {x : Y} (hx : x ∈ V.Ω) :
    ∃ (r : ℝ) (σ : ComplexVec m → Y), 0 < r ∧ V.IsLocalSection (ball (V.p x) r) σ ∧ σ (V.p x) = x := by
  obtain ⟨-, -, hsplit, -⟩ := l.hAddition3 m Y V hV
  have hopen : IsOpen {ξ : ComplexVec m | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (V.p x) (hV.2.1 x hx)
  obtain ⟨σ, hσ, hbij⟩ := hsplit (ball (V.p x) r) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  obtain ⟨i, -, hi⟩ := (hbij (V.p x) (mem_ball_self hr)).surjOn (show x ∈ V.stableLead (V.p x) from ⟨hx, rfl⟩)
  exact ⟨r, σ i, hr, hσ i, hi⟩

private lemma connectedComponentIn_mem_nhdsWithin (l : BoxEstimates) {V : BranchedDomain Y m} (hV : V.IsFiniteCover) {x : Y}
    (hx : x ∈ V.Ω) : connectedComponentIn V.Ω x ∈ 𝓝[V.Ω] x := by
  obtain ⟨hcont, -, -, hloc, -⟩ := l.hAddition3 m Y V hV
  obtain ⟨r, σ, hr, hσ, hSigmaImage⟩ := exists_local_ball_section l hV hx
  have hsub : σ '' ball (V.p x) r ⊆ connectedComponentIn V.Ω x := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨V.p x, mem_ball_self hr, hSigmaImage⟩ ?_
    · exact (convex_ball _ _).isPreconnected.image _ hσ.2.1
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact (hσ.2.2 ξ hξ).1
  have h₁ : ∀ᶠ y in 𝓝[V.Ω] x, σ (V.p y) = y := by
    have h := hloc _ σ hσ (V.p x) (mem_ball_self hr)
    rwa [hSigmaImage] at h
  have h₂ : ∀ᶠ y in 𝓝[V.Ω] x, V.p y ∈ ball (V.p x) r := (hcont x hx) (ball_mem_nhds _ hr)
  filter_upwards [h₁, h₂] with y hy hyb
  exact hsub ⟨V.p y, hyb, hy⟩

private lemma exists_countable_component_reps (l : BoxEstimates) {V : BranchedDomain Y m} (hV : V.IsFiniteCover) :
    ∃ T : Set Y, T.Countable ∧ T ⊆ V.Ω ∧
      ∀ y ∈ V.Ω, ∃ x ∈ T, connectedComponentIn V.Ω y = connectedComponentIn V.Ω x := by
  obtain ⟨⟨-, hMass, -⟩, -⟩ := l.mass m Y V hV
  let W : V.Ω → Set V.Ω := fun x => Subtype.val ⁻¹' connectedComponentIn V.Ω x
  have hW : ∀ x, IsOpen (W x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hxy : connectedComponentIn V.Ω x = connectedComponentIn V.Ω y := connectedComponentIn_eq hy
    show Subtype.val ⁻¹' connectedComponentIn V.Ω x ∈ 𝓝 y
    rw [hxy, preimage_coe_mem_nhds_subtype]
    exact connectedComponentIn_mem_nhdsWithin l hV y.2
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  refine ⟨Subtype.val '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro y hy
    have hmem : (⟨y, hy⟩ : V.Ω) ∈ ⋃ x ∈ S, W x := by
      rw [hSU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_connectedComponentIn hy⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hmem
    exact ⟨x, ⟨x, hx, rfl⟩, (connectedComponentIn_eq hyx).symm⟩

private lemma volume_image_ne_zero (l : BoxEstimates) {V : BranchedDomain Y m} (hV : V.IsFiniteCover) {x : Y} (hx : x ∈ V.Ω) :
    volume (V.p '' V.Ω) ≠ 0 := by
  obtain ⟨r, σ, hr, hσ, -⟩ := exists_local_ball_section l hV hx
  intro h
  refine (measure_ball_pos volume (V.p x) hr).ne' (measure_mono_null ?_ h)
  intro ξ hξ
  exact ⟨σ ξ, (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩

theorem positive_volume_step : PositiveVolumeStep := by
  intro l v us iso hAux n X _ A U hU hA
  obtain ⟨c, hc⟩ := us (n + 1) U.Δ
  have hPullProp : ∀ j, (U.pull (A.proj j)).IsFiniteCover := fun j =>
    (l.cover (n + 1) X (A.recursiveStep j) U (A.proj j) _ hU.1 ((v X A j).2.1 (n + 1) U)).1
  have hsep : ∀ j, (U.pull (A.proj j)).SeparatesFibers c := fun j => hc _ _ (hPullProp j) rfl
  refine ⟨c, fun μ => ?_⟩
  by_contra hNonzero
  push Not at hNonzero
  choose T hTCountable hTMem21 hT using fun j => exists_countable_component_reps l (hPullProp j)
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  apply volume_image_ne_zero l hU.1 hx₀
  refine measure_mono_null (t := ⋃ j, ⋃ z ∈ T j, (U.p ∘ A.proj j) ''
    {w ∈ ((U.pull (A.proj j)).comp z).Ω | ((U.pull (A.proj j)).comp z).CombinationSystem c w μ}) ?_
    (measure_iUnion_null fun j => (measure_biUnion_null_iff (hTCountable j)).2 fun z hz => hNonzero j z (hTMem21 j hz))
  rintro _ ⟨x, hx, rfl⟩
  have hFibreNonempty : (A.proj 0 ⁻¹' {x}).Nonempty := by
    rw [← Set.encard_ne_zero, ((v X A 0).2.1 (n + 1) U).2 x hx]
    exact_mod_cast (v X A 0).1.ne'
  obtain ⟨y₀, hy₀⟩ := hFibreNonempty
  obtain ⟨z₀, rfl⟩ := Quotient.mk''_surjective y₀
  have hπ : A.π z₀ = x := hy₀
  have hz₀ : A.π z₀ ∈ U.Ω := hπ ▸ hx
  obtain ⟨j, hfin⟩ := iso (n + 1) c μ X A U z₀ hU.1 hA hsep hz₀
  have hy : (Quotient.mk'' z₀ : A.recursiveStep j) ∈ (U.pull (A.proj j)).Ω := hz₀
  have hSepPull := (hAux n c μ (A.recursiveStep j) (U.pull (A.proj j)) (hPullProp j) (hsep j) _ hy hfin).2
  obtain ⟨z, hzMem, hcomp⟩ := hT j _ hy
  have hreg : (U.pull (A.proj j)).comp (Quotient.mk'' z₀) = (U.pull (A.proj j)).comp z := by
    unfold BranchedDomain.comp
    rw [hcomp]
  rw [hreg] at hSepPull
  refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, hzMem, Quotient.mk'' z₀, ⟨?_, hSepPull⟩, congrArg U.p hπ⟩⟩
  show _ ∈ connectedComponentIn _ z
  rw [← hcomp]
  exact mem_connectedComponentIn hy

end ArithmeticCore.MilnorWood2.Core
