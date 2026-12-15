/- Reading edition
Extends holomorphic functions from a cut-out cover to the ambient cover under local
square-integrability, weighted finite mass, or pointwise bounds by exp φ, using a
removable-singularity hypothesis.
-/

import P.GeometricBounds.J.JacobianCutOutStructure

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CutOutTransfer
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : BranchedDomain X n} {J F : X → ℂ}

private theorem JacobianCutOut.isOpen_section_preimage (h : JacobianCutOut Y Z J) {O : Set (ComplexVec n)} {σ : ComplexVec n → X}
    (hσ : Y.IsLocalSection O σ) : IsOpen {ζ ∈ O | σ ζ ∈ Z.Ω} := by
  obtain ⟨u, hu, e⟩ := h.existsDefiningFunction
  have : {ζ ∈ O | σ ζ ∈ Z.Ω} = O ∩ (u ∘ σ) ⁻¹' {0}ᶜ := by
    ext ζ
    exact and_congr_right fun hζ => by simp [e, (hσ.2.2 ζ hζ).1]
  exact this ▸ (hu O σ hσ).continuousOn.isOpen_inter_preimage hσ.1 isOpen_compl_singleton

private theorem exists_ball_bound_along_section {φ : X → ℝ} (hφ : ContinuousOn φ Y.Ω) {O : Set (ComplexVec n)} {σ : ComplexVec n → X}
    (hσ : Y.IsLocalSection O σ) {ξ : ComplexVec n} (hξ : ξ ∈ O) :
    ∃ r > 0, ball ξ r ⊆ O ∧ ∀ ζ ∈ ball ξ r, φ (σ ζ) ≤ φ (σ ξ) + 1 := by
  have hc : ContinuousAt (φ ∘ σ) ξ :=
    (hφ.comp hσ.2.1 fun ζ hζ => (hσ.2.2 ζ hζ).1).continuousAt (hσ.1.mem_nhds hξ)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hσ.1.mem_nhds hξ) (hc.eventually (Iic_mem_nhds (lt_add_one (φ (σ ξ))))))
  exact ⟨r, hr, fun ζ hζ => (h hζ).1, fun ζ hζ => (h hζ).2⟩

theorem JacobianCutOut.exists_holomorphic_extension_of_locally_l2 (sh : BranchedDomainBasicProperties) (rem : L2RiemannExtension) (h : JacobianCutOut Y Z J) (hF : Z.IsRegularAlong F)
    (hL : ∀ O σ, Y.IsLocalSection O σ → ∀ ξ ∈ O, ∃ r > 0, ∫⁻ ζ in ball ξ r ∩ {ζ ∈ O | σ ζ ∈ Z.Ω}, ‖F (σ ζ)‖ₑ ^ 2 < ⊤) :
    ∃ G, Y.IsRegularAlong G ∧ (∀ x ∉ Y.Ω, G x = 0) ∧ EqOn G F Z.Ω := by
  have key : ∀ O σ, Y.IsLocalSection O σ → ∃ g, DifferentiableOn ℂ g O ∧
      (∀ ξ ∈ O, Y.Ω.indicator (extendFrom Z.Ω F) (σ ξ) = g ξ) ∧ ∀ ξ ∈ O, σ ξ ∈ Z.Ω → g ξ = F (σ ξ) := by
    intro O σ hσ
    obtain ⟨u, hu, e⟩ := h.existsDefiningFunction
    have hS : {ζ ∈ O | (u ∘ σ) ζ ≠ 0} = {ζ ∈ O | σ ζ ∈ Z.Ω} := by
      ext ζ
      exact and_congr_right fun hζ => by simp [e, (hσ.2.2 ζ hζ).1]
    have hd : O ⊆ closure {ζ ∈ O | σ ζ ∈ Z.Ω} := by
      intro ξ hξ
      have h₁ : ∃ᶠ y in 𝓝[Y.Ω] (σ ξ), y ∈ Z.Ω := frequently_nhdsWithin_iff.2
        ((mem_closure_iff_frequently.1 (h.dense (hσ.2.2 ξ hξ).1)).mono fun y hy => ⟨hy, h.omega_subset hy⟩)
      rw [← map_section_nhds_eq sh h.left hσ hξ, frequently_map] at h₁
      exact mem_closure_iff_frequently.2 ((h₁.and_eventually (hσ.1.mem_nhds hξ)).mono fun ζ hζ => ⟨hζ.2, hζ.1⟩)
    have hDiffOn : DifferentiableOn ℂ (F ∘ σ) {ζ ∈ O | σ ζ ∈ Z.Ω} := (h.holomorphic_iff F).2 hF _ σ
      ⟨h.isOpen_section_preimage hσ, hσ.2.1.mono (sep_subset _ _), fun ζ hζ => ⟨hζ.2, (hσ.2.2 ζ hζ.1).2⟩⟩
    obtain ⟨g, hg, hgSpec⟩ := rem n O (u ∘ σ) (F ∘ σ) hσ.1 (hu O σ hσ) (hS ▸ hd) (hS ▸ hDiffOn) (hS ▸ hL O σ hσ)
    rw [hS] at hgSpec
    refine ⟨g, hg, fun ξ hξ => ?_, fun ξ hξ hXiMem => hgSpec ⟨hξ, hXiMem⟩⟩
    obtain ⟨hx, hp⟩ := hσ.2.2 ξ hξ
    rw [indicator_of_mem hx]
    refine extendFrom_eq (h.dense hx) ?_
    have ht : Tendsto Y.p (𝓝[Y.Ω] (σ ξ)) (𝓝 ξ) := by
      simpa only [ContinuousWithinAt, hp] using (sh n X Y h.left).1 _ hx
    have hle : 𝓝[Z.Ω] (σ ξ) ≤ 𝓝[Y.Ω] (σ ξ) := nhdsWithin_mono _ h.omega_subset
    refine (((hg.continuousOn.continuousAt (hσ.1.mem_nhds hξ)).tendsto.comp ht).mono_left hle).congr' ?_
    filter_upwards [hle ((sh n X Y h.left).2.2.2.1 O σ hσ ξ hξ), hle (ht (hσ.1.mem_nhds hξ)),
      self_mem_nhdsWithin] with y (hy : σ (Y.p y) = y) hO hXiMem
    rw [Function.comp_apply, hgSpec ⟨hO, hy.symm ▸ hXiMem⟩, Function.comp_apply, hy]
  refine ⟨Y.Ω.indicator (extendFrom Z.Ω F), fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, fun x hx => ?_⟩
  · obtain ⟨g, hg, e, -⟩ := key O σ hσ
    exact hg.congr e
  · obtain ⟨r, hr, σ, hσ, hx'⟩ := exists_local_section_ball sh h.left (h.omega_subset hx)
    obtain ⟨g, -, e, e'⟩ := key _ σ hσ
    have := (e _ (mem_ball_self hr)).trans (e' _ (mem_ball_self hr) (hx'.symm ▸ hx))
    rwa [hx'] at this

theorem JacobianCutOut.exists_extension_of_weighted_mass (sh : BranchedDomainBasicProperties) (rem : L2RiemannExtension) (h : JacobianCutOut Y Z J) (hF : Z.IsRegularAlong F)
    {φ : X → ℝ} (hφ : ContinuousOn φ Y.Ω)
    (hm : Y.mass2 (fun x => ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) < ⊤) :
    ∃ G, Y.IsRegularAlong G ∧ (∀ x ∉ Y.Ω, G x = 0) ∧ EqOn G F Z.Ω := by
  refine h.exists_holomorphic_extension_of_locally_l2 sh rem hF fun O σ hσ ξ hξ => ?_
  obtain ⟨r, hr, hO, hb⟩ := exists_ball_bound_along_section hφ hσ hξ
  refine ⟨r, hr, ?_⟩
  calc ∫⁻ ζ in ball ξ r ∩ {ζ ∈ O | σ ζ ∈ Z.Ω}, ‖F (σ ζ)‖ₑ ^ 2 ≤ ∫⁻ ζ in ball ξ r, ‖F (σ ζ)‖ₑ ^ 2 :=
        lintegral_mono_set inter_subset_left
    _ ≤ ∫⁻ ζ in ball ξ r, ENNReal.ofReal (Real.exp (φ (σ ξ) + 1)) *
          (‖F (σ ζ)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ (σ ζ)))) := by
        refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by linarith [hb ζ hζ])))
    _ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((lintegral_section_le_mass measurableSet_ball (fun ζ hζ => hσ.2.2 ζ (hO hζ)) _).trans_lt hm)

theorem JacobianCutOut.exists_extension_of_pointwise_bound (sh : BranchedDomainBasicProperties) (rem : L2RiemannExtension) (h : JacobianCutOut Y Z J) (hF : Z.IsRegularAlong F)
    {φ : X → ℝ} (hφ : ContinuousOn φ Y.Ω) {C : ℝ} (hb : ∀ x ∈ Z.Ω, ‖F x‖ ^ 2 ≤ C * Real.exp (φ x)) :
    ∃ G, Y.IsRegularAlong G ∧ (∀ x ∉ Y.Ω, G x = 0) ∧ EqOn G F Z.Ω := by
  refine h.exists_holomorphic_extension_of_locally_l2 sh rem hF fun O σ hσ ξ hξ => ?_
  obtain ⟨r, hr, -, hb'⟩ := exists_ball_bound_along_section hφ hσ hξ
  refine ⟨r, hr, ?_⟩
  calc ∫⁻ ζ in ball ξ r ∩ {ζ ∈ O | σ ζ ∈ Z.Ω}, ‖F (σ ζ)‖ₑ ^ 2
      ≤ ∫⁻ _ in ball ξ r ∩ {ζ ∈ O | σ ζ ∈ Z.Ω}, ENNReal.ofReal (|C| * Real.exp (φ (σ ξ) + 1)) := by
        refine setLIntegral_mono' (isOpen_ball.inter (h.isOpen_section_preimage hσ)).measurableSet fun ζ hζ => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((hb _ hζ.2.2).trans ?_)
        exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (hb' ζ hζ.1)) (Real.exp_pos _).le (abs_nonneg C)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)

end ArithmeticCore.MilnorWood2.ChartCover2.CutOutTransfer
