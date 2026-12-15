/- Reading edition
Uses multiplication by powers of a section with dense nonzero locus to prove dimension
monotonicity under effective twists on the base and its cover.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma holomorphic_supported_of_mem_span2 {W : BranchedDomain X n} {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.IsRegularAlong f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.IsRegularAlong f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

private lemma pow_mul_mem_twisted_sections {W : BranchedDomain X n} {φ β ψ : X → ℝ} {h f : X → ℂ} (k : ℕ)
    (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.boundedStepPoints β) (hf : f ∈ W.bergmanSpaceWithPotential φ) :
    (fun x => h x ^ k) * f ∈ W.bergmanSpaceWithPotential ψ := by
  obtain ⟨hMem198, hBound135, C, hC⟩ := hh
  obtain ⟨hHol, hZeroMem6, hfRest⟩ := hf
  refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hZeroMem6 x hx], ?_⟩
  · exact ((hMem198 O σ hσ).pow k).mul (hHol O σ hσ)
  set C₀ := max C 0
  have key : ∀ x ∈ W.Ω, ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ≤
      ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
    intro x hx
    have hb : ‖h x‖ ^ 2 ≤ C₀ * Real.exp (β x) :=
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    simp only [Pi.mul_apply, hψ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hC₀ _)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have hPowBound : (‖h x‖ ^ 2) ^ k ≤ (C₀ * Real.exp (β x)) ^ k := pow_le_pow_left₀ (sq_nonneg _) hb k
    calc ‖h x ^ k * f x‖ ^ 2 * Real.exp (-(φ x + k * β x))
        = (‖h x‖ ^ 2) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) := by
          rw [norm_mul, norm_pow]; ring
      _ ≤ (C₀ * Real.exp (β x)) ^ k * (‖f x‖ ^ 2 * Real.exp (-(φ x + k * β x))) :=
          mul_le_mul_of_nonneg_right hPowBound (by positivity)
      _ = C₀ ^ k * (‖f x‖ ^ 2 * (Real.exp (-(φ x + k * β x)) * Real.exp (β x) ^ k)) := by ring
      _ = C₀ ^ k * (‖f x‖ ^ 2 * Real.exp (-φ x)) := by rw [e1]
  calc W.mass2 (fun x => ‖((fun x => h x ^ k) * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)))
      ≤ W.mass2 (fun x => ENNReal.ofReal (C₀ ^ k) * (‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))) := by
        refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
    _ = ENNReal.ofReal (C₀ ^ k) * W.mass2 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
        simp only [BranchedDomain.mass2, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfRest

private lemma dim_le_of_dense_nonzero_section (hAddition3 : BranchedDomainBasicProperties) {W : BranchedDomain X n} (hW : W.IsFiniteCover) {φ β ψ : X → ℝ}
    {h : X → ℂ} (k : ℕ) (hψ : ∀ x, ψ x = φ x + k * β x) (hh : h ∈ W.boundedStepPoints β)
    (hDense2 : W.Ω ⊆ closure {x ∈ W.Ω | h x ≠ 0}) (hfin : Module.Finite ℂ (Submodule.span ℂ (W.bergmanSpaceWithPotential ψ))) :
    dim (W.bergmanSpaceWithPotential φ) ≤ dim (W.bergmanSpaceWithPotential ψ) := by
  have hSpanFacts := hAddition3 n X W hW
  set M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ (fun x => h x ^ k)
  have hMapSpanLe : (Submodule.span ℂ (W.bergmanSpaceWithPotential φ)).map M ≤ Submodule.span ℂ (W.bergmanSpaceWithPotential ψ) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, hf, rfl⟩
    exact pow_mul_mem_twisted_sections k hψ hh hf
  let L : Submodule.span ℂ (W.bergmanSpaceWithPotential φ) →ₗ[ℂ] Submodule.span ℂ (W.bergmanSpaceWithPotential ψ) :=
    (M.comp (Submodule.span ℂ (W.bergmanSpaceWithPotential φ)).subtype).codRestrict _ fun f => hMapSpanLe (Submodule.mem_map_of_mem f.2)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ hfZero
    have hMf : ∀ x, h x ^ k * f x = 0 := fun x => congrFun (congrArg Subtype.val hfZero) x
    obtain ⟨hHol, hZeroMem6⟩ := holomorphic_supported_of_mem_span2 (fun g hg => ⟨hg.1, hg.2.1⟩) hf
    have hcont := hSpanFacts.2.2.2.2.2.1 f hHol
    have heq : EqOn f 0 W.Ω := by
      refine EqOn.of_subset_closure (s := {x ∈ W.Ω | h x ≠ 0}) ?_ hcont continuousOn_const
        (fun x hx => hx.1) hDense2
      intro x hx
      simpa [hx.2] using hMf x
    ext x
    by_cases hx : x ∈ W.Ω
    · exact heq hx
    · exact hZeroMem6 x hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma preimage_subset_closure_of_cover2 {X' : Type} [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, hzSource, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', hzMem, rfl⟩, hIntersect⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds hzSource ht)
  exact ⟨z', hzMem, hIntersect⟩

theorem effective_twist_dimension_step : EffectiveTwistDimensionStep := by
  intro l n X X' _ _ U π d φ β h k hU hcov hφ hβ hh h0
  have hUCover : U.IsFiniteCover := hU.1
  have cover := l.cover n X X' U π d hUCover hcov
  have hShiftMem : U.IsAdmissibleFunction (φ + (k : ℝ) • β) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)
  obtain ⟨x₀, hx₀⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.mp h0
  have hx0Mem : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ (hh.2.1 x₀ hx)
  have hDense2 : U.Ω ⊆ closure {x ∈ U.Ω | h x ≠ 0} :=
    ((l.hAddition3 n X U hUCover).2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hx0Mem, hx₀⟩).1
  refine ⟨dim_le_of_dense_nonzero_section l.hAddition3 hUCover k (fun _ => rfl) hh hDense2
    (l.chartAux n X U hUCover |>.2 _ hShiftMem).1, ?_⟩
  have hPullMem5 : h ∘ π ∈ (U.pull π).boundedStepPoints (β ∘ π) := by
    obtain ⟨hMem198, hBound135, C, hC⟩ := hh
    exact ⟨cover.2.2.1 h hMem198, fun z hz => hBound135 (π z) hz, C, fun z hz => hC (π z) hz⟩
  have hPullDense : (U.pull π).Ω ⊆ closure {z ∈ (U.pull π).Ω | (h ∘ π) z ≠ 0} := by
    exact preimage_subset_closure_of_cover2 hcov.1 hDense2
  exact dim_le_of_dense_nonzero_section l.hAddition3 cover.1 k (fun _ => rfl) hPullMem5 hPullDense
    (l.chartAux n X' (U.pull π) cover.1 |>.2 _ (cover.2.2.2.2.2.1 _ hShiftMem)).1

end ArithmeticCore.MilnorWood2.Normalization2
