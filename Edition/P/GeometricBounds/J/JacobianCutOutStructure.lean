/- Reading edition
Defines a pair of finite covers where one is a dense cut-out of the other with a
nonvanishing holomorphic Jacobian transforming masses, and proves pullback, inclusion and
dimension-preservation facts.
-/

import P.GeometricBounds.L.LocalInversesAndCutOutDomains
import P.GeometricBounds.L.LocalTrivializationsOfCoverings
import P.GeometricBounds.M.MassAsIntegralOverSections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CutOutTransfer
open Hyperbolic2 (ComplexVec normSq2)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ}

structure JacobianCutOut (Y Z : BranchedDomain X n) (J : X → ℂ) : Prop where
  left : Y.IsFiniteCover
  right : Z.IsFiniteCover
  existsDefiningFunction : ∃ h, Y.IsRegularAlong h ∧ Z.Ω = {x ∈ Y.Ω | h x ≠ 0}
  dense : Y.Ω ⊆ closure Z.Ω
  null : volume (Y.p '' (Y.Ω \ Z.Ω)) = 0
  holomorphic_iff : ∀ f, (withDomain Y Z).IsRegularAlong f ↔ Z.IsRegularAlong f
  jacobianHolomorphic : Z.IsRegularAlong J
  jacobian_ne_zero3 : ∀ x ∈ Z.Ω, J x ≠ 0
  changeOfVariables : ∀ g : X → ℝ≥0∞, ContinuousOn g Z.Ω → Z.mass2 g = Y.mass2 fun x => ‖J x‖ₑ ^ 2 * g x

theorem continuousOn_fiber_tsum {π : X' → X} {A : Set X} (hπ : IsCoveringMapOn π A)
    (hf : ∀ x ∈ A, (π ⁻¹' {x}).Finite) {g : X' → ℝ≥0∞} (hg : ContinuousOn g (π ⁻¹' A)) :
    ContinuousOn (fun x => ∑' z : π ⁻¹' {x}, g z) A := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, -⟩ := exists_local_sheets_of_coveringOn hπ hb
  have : Fintype (π ⁻¹' {b}) := (hf b hb).fintype
  have hc : ContinuousOn (fun y => ∑ i, g (σ i y)) (A ∩ O) := continuousOn_finsetSum _ fun i _ =>
    hg.comp ((hσ.continuousOn i).mono inter_subset_right) fun y hy => by
      rw [mem_preimage, hσ.proj_section i hy.2]
      exact hy.1
  rw [← continuousWithinAt_inter (hσ.isOpen.mem_nhds hbO)]
  exact hc.congr (fun y hy => tsum_eq_sum_of_bijOn (hσ.bijOn y hy.2) g) b ⟨hb, hbO⟩

theorem cutOut_of_leadingScaledAuto (sh : BranchedDomainBasicProperties) (co : CoverPullbackProperties) (ch : CoordinateChangeTransfer) (cm : JacobianMassFormula) {U V : BranchedDomain X n}
    {J : X → ℂ} {π : X' → X} (hU : U.IsConnectedFiniteCover) (h : U.IsLeadingScaledAuto V J) (hπ : U.IsCoveringOfDegree π d) :
    JacobianCutOut (U.pull π) (V.pull π) (J ∘ π) := by
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  obtain ⟨hπ', hd, hh, -⟩ := hc X' π d hπ
  obtain ⟨hU₁, -, hU₃, -, -, -, -, hUCoord, -⟩ := co n X X' U π d hU.1 hπ
  obtain ⟨hV₁, -, hV₃, -, -, -, -, hVCoord, -⟩ := co n X X' V π d hV.1 hπ'
  refine ⟨hU₁, hV₁, ?_, hd, ?_, hh, hV₃ J h.2.2.2.2.1.1, fun z hz => h.2.2.2.2.2.1 _ hz, fun g hg => ?_⟩
  · obtain ⟨u, hu, hUEq, -⟩ := h.2.2.1
    exact ⟨u ∘ π, hU₃ u hu.1, congrArg (preimage π) hUEq⟩
  · refine measure_mono_null ?_ (volume_image_autoDomain_compl_null sh hU h)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨π z, hz, rfl⟩
  · rw [hVCoord, hUCoord, cm n X U V J hU h _
      (continuousOn_fiber_tsum hπ'.1 (fun x hx => finite_of_encard_eq_coe (hπ'.2 x hx)) hg)]
    congr 1
    funext x
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Function.comp_apply, show π z = x from z.2]

namespace JacobianCutOut
variable {Y Z : BranchedDomain X n} {J f g : X → ℂ}

theorem omega_subset (h : JacobianCutOut Y Z J) : Z.Ω ⊆ Y.Ω := by
  obtain ⟨u, -, hu⟩ := h.existsDefiningFunction
  exact hu ▸ sep_subset _ _

theorem holomorphic_restrict (h : JacobianCutOut Y Z J) (hf : Y.IsRegularAlong f) : Z.IsRegularAlong f := (h.holomorphic_iff f).1 (holomorphic_cutOut h.omega_subset hf)

theorem eq_zero_of_zero_on_subdomain (sh : BranchedDomainBasicProperties) (h : JacobianCutOut Y Z J) (hf : Y.IsRegularAlong f) (h₀ : ∀ x ∉ Y.Ω, f x = 0)
    (hz : ∀ x ∈ Z.Ω, f x = 0) : f = 0 := by
  funext x
  by_cases hx : x ∈ Y.Ω
  · have hc : ContinuousWithinAt f Z.Ω x := ((sh n X Y h.left).2.2.2.2.2.1 f hf x hx).mono h.omega_subset
    have hm := hc.mem_closure (h.dense hx) (t := {0}) hz
    simpa using hm
  · exact h₀ x hx

end JacobianCutOut

theorem dim_image_mul_eq {X : Type} {A B : Set (X → ℂ)} (u : X → ℂ) (hA : (Submodule.span ℂ A : Set (X → ℂ)) = A)
    (hB : (fun g => g * u) '' A = B) (hi : ∀ g ∈ A, g * u = 0 → g = 0) : dim B = dim A := by
  have hm : Submodule.span ℂ B = LinearMap.range ((LinearMap.mulRight ℂ u).domRestrict (Submodule.span ℂ A)) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← hB]
    rfl
  rw [dim, hm]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun g hg => Subtype.ext (hi g.1 ?_ hg))
  exact hA.subset g.2

end ArithmeticCore.MilnorWood2.ChartCover2.CutOutTransfer
