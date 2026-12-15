/- Reading edition
Proves that pullbacks along degree d covers multiply the covering degree by d and preserve
regular functions, log weights, and compatible coordinate changes under additional
hypotheses.
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness
import P.GeometricBounds.F.FiniteFiberCountingAndCoverComposition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CoverPullback
open Hyperbolic2 (ComplexVec normSq2)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : BranchedDomain X n} {π : X' → X}

theorem isFiniteCover_pull (hU : U.IsFiniteCover) (hπ : U.IsCoveringOfDegree π d) : (U.pull π).IsFiniteCover := by
  refine ⟨hU.1, fun z hz => hU.2.1 _ hz, ?_, fun ξ => ?_⟩
  · have hq := covering_map_on_comp_of_finite_fibers (ϖ := U.Ω.restrictPreimage π) hU.2.2.1
      (fun ξ _ => ((hU.2.2.2 ξ).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, hx⟩)
      (hπ.1.isCoveringMap_restrictPreimage.isCoveringMapOn.mono (subset_univ _))
    exact hq
  · exact (hU.2.2.2 ξ).preimage' fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)

theorem degree_pull (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) (hπ : U.IsCoveringOfDegree π d) : (U.pull π).indexWeight = d * U.indexWeight := by
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_ne_zero hU.1
  rw [← (sh n X' _ (isFiniteCover_pull hU hπ)).2.1 ξ hξ, ← (sh n X U hU).2.1 ξ hξ]
  have h := encard_preimage_of_const_fiber (hU.2.2.2 ξ) fun x hx => hπ.2 x hx.1
  have e : (U.pull π).stableLead ξ = π ⁻¹' U.stableLead ξ := rfl
  rw [e, ncard_def, h, ← (hU.2.2.2 ξ).cast_ncard_eq, ← Nat.cast_mul, ENat.toNat_natCast]

theorem section_comp_projection (hπ : U.IsCoveringOfDegree π d) {O : Set (ComplexVec n)} {σ : ComplexVec n → X'} (h : (U.pull π).IsLocalSection O σ) :
    U.IsLocalSection O (π ∘ σ) :=
  ⟨h.1, hπ.1.continuousOn.comp h.2.1 fun ξ hξ => (h.2.2 ξ hξ).1, h.2.2⟩

theorem holomorphic_pull (hπ : U.IsCoveringOfDegree π d) {f : X → ℂ} (hf : U.IsRegularAlong f) : (U.pull π).IsRegularAlong (f ∘ π) :=
  fun O _ h => hf O _ (section_comp_projection hπ h)

theorem regular_pull (hπ : U.IsCoveringOfDegree π d) {f : X → ℂ} (hf : U.IsRegularFunction f) : (U.pull π).IsRegularFunction (f ∘ π) := by
  obtain ⟨hCont, a, C, h⟩ := hf
  exact ⟨holomorphic_pull hπ hCont, a, C, fun z hz => h _ hz⟩

theorem log_weight_pull (hπ : U.IsCoveringOfDegree π d) {B : X → ℝ} (hB : U.IsLogSumOfSquares B) : (U.pull π).IsLogSumOfSquares (B ∘ π) := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, fun i => W i ∘ π, fun i => regular_pull hπ (hW i), fun z hz => h _ hz⟩

theorem log_weight_span_pull (hπ : U.IsCoveringOfDegree π d) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) : (U.pull π).IsAdmissibleFunction (φ ∘ π) := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact Submodule.subset_span (log_weight_pull hπ hB)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h

theorem coordinate_change_pull (hπ : U.IsCoveringOfDegree π d) {V : BranchedDomain X n} {J : X → ℂ} (hd : 0 < d) (hV : U.IsLeadingScaledAuto V J)
    (hm : ∀ f, (U.pull π).IsRegularFunction f → (V.pull π).IsRegularFunction f) : (U.pull π).IsLeadingScaledAuto (V.pull π) (J ∘ π) := by
  obtain ⟨hs, ⟨x, hx⟩, ⟨h, hh, hOmegaPos, hp⟩, -, hBound, hJ₀, det_integralSize_le⟩ := hV
  have hsub : V.Ω ⊆ U.Ω := hOmegaPos ▸ sep_subset _ _
  have hRestricted : V.IsCoveringOfDegree π d := ⟨hπ.1.mono hsub, fun y hy => hπ.2 y (hsub hy)⟩
  refine ⟨isFiniteCover_pull hs hRestricted, ?_, ⟨h ∘ π, regular_pull hπ hh, ?_, fun i => ?_⟩, hm, regular_pull hRestricted hBound,
    fun z hz => hJ₀ _ hz, fun O σ hσ ξ hξ hz => det_integralSize_le O _ (section_comp_projection hπ hσ) ξ hξ hz⟩
  · obtain ⟨z, hz⟩ : (π ⁻¹' {x}).Nonempty := by
      rw [← encard_pos, hRestricted.2 x hx]
      exact_mod_cast hd
    exact ⟨z, show π z ∈ V.Ω from (mem_singleton_iff.mp hz).symm ▸ hx⟩
  · change π ⁻¹' V.Ω = _
    rw [hOmegaPos]
    rfl
  · obtain ⟨f, hf, he⟩ := hp i
    exact ⟨f ∘ π, regular_pull hπ hf, fun z hz => he _ hz⟩

end ArithmeticCore.MilnorWood2.ChartCover2.CoverPullback
