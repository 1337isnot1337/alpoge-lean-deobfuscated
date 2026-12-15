/- Reading edition
Shows that a finite group of deck homeomorphisms tiling the domain by a clopen fundamental
piece multiplies section space dimensions by the group cardinality.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore
import P.GeometricBounds.V.VolumeScalingUnderSplitting

noncomputable section

open MeasureTheory Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Core.DeckSplitting
open Hyperbolic2 (ComplexVec normSq2)

variable {Y : Type} [TopologicalSpace Y] {N : ℕ}

private def restrictCompose (Ω₀ : Set Y) (e : Y → Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := Ω₀.indicator (f ∘ e)
  map_add' f g := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]
  map_smul' c f := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]

omit [TopologicalSpace Y] in
private lemma restrict_compose_apply (Ω₀ : Set Y) (e : Y → Y) (f : Y → ℂ) (y : Y) :
    restrictCompose Ω₀ e f y = Ω₀.indicator (f ∘ e) y := rfl

private lemma local_section_comp_deck (V : BranchedDomain Y N) {e : Y → Y} (hc : Continuous e)
    (hp : ∀ y, V.p (e y) = V.p y) (hPos22 : ∀ y ∈ V.Ω, e y ∈ V.Ω) {O : Set (ComplexVec N)} {σ : ComplexVec N → Y}
    (h : V.IsLocalSection O σ) : V.IsLocalSection O (e ∘ σ) :=
  ⟨h.1, hc.comp_continuousOn h.2.1, fun ξ hξ => ⟨hPos22 _ (h.2.2 ξ hξ).1, by
    simp only [Function.comp_apply, hp, (h.2.2 ξ hξ).2]⟩⟩

omit [TopologicalSpace Y] in
private lemma span_vanishes_off {s : Set Y} {A : Set (Y → ℂ)} (hA : ∀ f ∈ A, ∀ y ∉ s, f y = 0) :
    ∀ f ∈ Submodule.span ℂ A, ∀ y ∉ s, f y = 0 := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => intro y _; rfl
  | add x y _ _ hx hy => intro z hz; simp [hx z hz, hy z hz]
  | smul a x _ hx => intro z hz; simp [hx z hz]

section
variable (V : BranchedDomain Y N) (Ω₀ : Set Y)

private lemma restrict_compose_holomorphic {e : Y → Y} (hc : Continuous e) (hp : ∀ y, V.p (e y) = V.p y)
    (hPos22 : ∀ y ∈ Ω₀, e y ∈ V.Ω) {f : Y → ℂ} (hf : V.IsRegularAlong f) :
    (BranchedDomain.mk Ω₀ V.p V.Δ).IsRegularAlong (restrictCompose Ω₀ e f) := by
  intro O σ hσ
  have hs : V.IsLocalSection O (e ∘ σ) := ⟨hσ.1, hc.comp_continuousOn hσ.2.1, fun ξ hξ =>
    ⟨hPos22 _ (hσ.2.2 ξ hξ).1, by simp only [Function.comp_apply, hp]; exact (hσ.2.2 ξ hξ).2⟩⟩
  refine (hf O (e ∘ σ) hs).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, restrict_compose_apply]
  rw [indicator_of_mem (hσ.2.2 ξ hξ).1]
  rfl

private lemma holomorphic_of_clopen_extension (hClopen2 : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω)) {g : Y → ℂ}
    (hg : (BranchedDomain.mk Ω₀ V.p V.Δ).IsRegularAlong g) (hz : ∀ y ∉ Ω₀, g y = 0) : V.IsRegularAlong g := by
  obtain ⟨W, hW, hWEq⟩ := isOpen_induced_iff.mp hClopen2.isOpen
  obtain ⟨W', hW', hWComplEq⟩ := isOpen_induced_iff.mp hClopen2.isClosed.isOpen_compl
  have hWSub : ∀ y ∈ V.Ω, y ∈ W → y ∈ Ω₀ := fun y hy hMem159 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W : Set V.Ω) := hMem159
    rw [hWEq] at this
    exact this
  have hOutsideOmegaZero : ∀ y ∈ V.Ω, y ∈ W' → y ∉ Ω₀ := fun y hy hMem159 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W' : Set V.Ω) := hMem159
    rw [hWComplEq] at this
    exact this
  have hSubW : ∀ y ∈ V.Ω, y ∈ Ω₀ → y ∈ W := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω) := hy0
    rw [← hWEq] at this
    exact this
  have hNotMemW : ∀ y ∈ V.Ω, y ∉ Ω₀ → y ∈ W' := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω)ᶜ := hy0
    rw [← hWComplEq] at this
    exact this
  intro O σ hσ ξ hξ
  obtain ⟨hO, hSigma, hSigmaEq⟩ := hσ
  by_cases h0 : σ ξ ∈ Ω₀
  · have hOpenInter : IsOpen (O ∩ σ ⁻¹' W) := hSigma.isOpen_inter_preimage hO hW
    have hXiMem : ξ ∈ O ∩ σ ⁻¹' W := ⟨hξ, hSubW _ (hSigmaEq ξ hξ).1 h0⟩
    have hs : (BranchedDomain.mk Ω₀ V.p V.Δ).IsLocalSection (O ∩ σ ⁻¹' W) σ :=
      ⟨hOpenInter, hSigma.mono inter_subset_left, fun ζ hζ =>
        ⟨hWSub _ (hSigmaEq ζ hζ.1).1 hζ.2, (hSigmaEq ζ hζ.1).2⟩⟩
    exact ((hg _ σ hs ξ hXiMem).differentiableAt (hOpenInter.mem_nhds hXiMem)).differentiableWithinAt
  · have hOpenInterCompl : IsOpen (O ∩ σ ⁻¹' W') := hSigma.isOpen_inter_preimage hO hW'
    have hXiMemCompl : ξ ∈ O ∩ σ ⁻¹' W' := ⟨hξ, hNotMemW _ (hSigmaEq ξ hξ).1 h0⟩
    have hEventuallyZero : (g ∘ σ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (hOpenInterCompl.mem_nhds hXiMemCompl) fun ζ hζ =>
        hz _ (hOutsideOmegaZero _ (hSigmaEq ζ hζ.1).1 hζ.2)
    exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hEventuallyZero).differentiableWithinAt

end

theorem dim_eq_card_mul_of_deck_action (V : BranchedDomain Y N) (Ω₀ : Set Y) {K : Type}
    [Fintype K] (E : K → Y ≃ₜ Y) (hp : ∀ k y, V.p (E k y) = V.p y) (hPos22 : ∀ k y, E k y ∈ V.Ω ↔ y ∈ V.Ω)
    (h0 : Ω₀ ⊆ V.Ω) (hClopen2 : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω))
    (hdisj : ∀ k k' y y', y ∈ Ω₀ → y' ∈ Ω₀ → E k y = E k' y' → k = k')
    (hcov : ∀ y ∈ V.Ω, ∃ k, ∃ y₀ ∈ Ω₀, E k y₀ = y) (φ : Y → ℝ) (hφ : ∀ k y, φ (E k y) = φ y) :
    dim (V.boundedStepPoints φ) = Fintype.card K * dim ((BranchedDomain.mk Ω₀ V.p V.Δ).boundedStepPoints φ) ∧
      dim (V.bergmanSpaceWithPotential φ) = Fintype.card K * dim ((BranchedDomain.mk Ω₀ V.p V.Δ).bergmanSpaceWithPotential φ) := by
  set V₀ : BranchedDomain Y N := BranchedDomain.mk Ω₀ V.p V.Δ with hVAux3
  have hps : ∀ k y, V.p ((E k).symm y) = V.p y := fun k y => by
    simpa using (hp k ((E k).symm y)).symm
  have hSymmMem : ∀ k y, (E k).symm y ∈ V.Ω ↔ y ∈ V.Ω := fun k y => by
    simpa using (hPos22 k ((E k).symm y)).symm
  have hPhiInv : ∀ k y, φ ((E k).symm y) = φ y := fun k y => by
    simpa using (hφ k ((E k).symm y)).symm
  let T : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => restrictCompose Ω₀ (E k)
  let X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => LinearMap.funLeft ℂ ℂ (E k).symm
  have hXPrimeApply : ∀ k g y, X' k g y = g ((E k).symm y) := fun _ _ _ => rfl
  have hTHolomorphic : ∀ k f, V.IsRegularAlong f → V₀.IsRegularAlong (T k f) := fun k f hf =>
    restrict_compose_holomorphic V Ω₀ (E k).continuous (hp k) (fun y hy => (hPos22 k y).2 (h0 hy)) hf
  have hXPrimeHolomorphic : ∀ k g, V₀.IsRegularAlong g → (∀ y ∉ Ω₀, g y = 0) → V.IsRegularAlong (X' k g) := fun k g hg hz O σ hσ =>
    holomorphic_of_clopen_extension V Ω₀ hClopen2 hg hz O ((E k).symm ∘ σ)
      (local_section_comp_deck V (E k).symm.continuous (hps k) (fun y hy => (hSymmMem k y).2 hy) hσ)
  have hTZero : ∀ k f y, y ∉ Ω₀ → T k f y = 0 := fun k f y hy => indicator_of_notMem hy _
  have zeroX : ∀ k g, (∀ y ∉ Ω₀, g y = 0) → ∀ y ∉ V.Ω, X' k g y = 0 := fun k g hz y hy =>
    hz _ fun h => hy ((hSymmMem k y).1 (h0 h))
  have hTApply : ∀ k f y, y ∈ Ω₀ → T k f y = f (E k y) := fun k f y hy => indicator_of_mem hy _
  have hSupportOmega : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ V.Ω, f y = 0) →
      ∀ f ∈ Submodule.span ℂ A, (∀ k, T k f = 0) → f = 0 := fun A hA f hf hT => by
    funext y
    by_cases hy : y ∈ V.Ω
    · obtain ⟨k, y₀, hy₀, rfl⟩ := hcov y hy
      have := congrFun (hT k) y₀
      rwa [hTApply k f y₀ hy₀] at this
    · exact span_vanishes_off hA f hf y hy
  have hSupportZero3 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ Ω₀, f y = 0) →
      ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ A) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0 := by
    intro A hA g hg hsum k
    funext y
    by_cases hy : y ∈ Ω₀
    · have := congrFun hsum (E k y)
      rw [Finset.sum_apply, Finset.sum_eq_single k] at this
      · simpa [hXPrimeApply] using this
      · intro k' _ hk'
        rw [hXPrimeApply]
        refine span_vanishes_off hA (g k') (hg k') _ fun hm => hk' ?_
        exact hdisj k' k _ y hm hy (by simp)
      · intro h; exact absurd (Finset.mem_univ k) h
    · exact span_vanishes_off hA (g k) (hg k) y hy
  refine ⟨VolumeScaling.dim_eq_card_mul_dim_of_split _ _ T X' ?_ ?_ (hSupportOmega _ fun f hf => hf.2.1) (hSupportZero3 _ fun f hf => hf.2.1),
    VolumeScaling.dim_eq_card_mul_dim_of_split _ _ T X' ?_ ?_ (hSupportOmega _ fun f hf => hf.2.1) (hSupportZero3 _ fun f hf => hf.2.1)⟩
  ·
    rintro k f ⟨hf, -, C, hC⟩
    refine ⟨hTHolomorphic k f hf, hTZero k f, C, fun y hy => ?_⟩
    have hy' : y ∈ Ω₀ := hy
    rw [hTApply k f y hy', ← hφ k y]
    exact hC _ ((hPos22 k y).2 (h0 hy'))
  ·
    rintro k g ⟨hg, hz, C, hC⟩
    refine ⟨hXPrimeHolomorphic k g hg hz, zeroX k g hz, max C 0, fun y hy => ?_⟩
    rw [hXPrimeApply]
    by_cases hs : (E k).symm y ∈ Ω₀
    · calc ‖g ((E k).symm y)‖ ^ 2 ≤ C * Real.exp (φ ((E k).symm y)) := hC _ hs
        _ ≤ max C 0 * Real.exp (φ y) := by
          rw [hPhiInv]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · rw [hz _ hs]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  ·
    rintro k f ⟨hf, -, hm⟩
    refine ⟨hTHolomorphic k f hf, hTZero k f, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V₀.stableLead ξ) (fun x => ‖T k f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V.stableLead ξ) (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_rhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ V₀.stableLead ξ
    · have hy0 : y ∈ Ω₀ := hy.1
      have hE : (E k).toEquiv y ∈ V.stableLead ξ :=
        ⟨(hPos22 k y).2 (h0 hy0), by simpa [hp] using hy.2⟩
      rw [indicator_of_mem hy, indicator_of_mem hE, hTApply k f y hy0]
      simp [hφ]
    · rw [indicator_of_notMem hy]; exact bot_le
  ·
    rintro k g ⟨hg, hz, hm⟩
    refine ⟨hXPrimeHolomorphic k g hg hz, zeroX k g hz, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V.stableLead ξ) (fun x => ‖X' k g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V₀.stableLead ξ) (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_lhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : (E k).toEquiv y ∈ V.stableLead ξ
    · rw [indicator_of_mem hy]
      simp only [Homeomorph.coe_toEquiv, hXPrimeApply, Homeomorph.symm_apply_apply]
      by_cases hy0 : y ∈ Ω₀
      · have hy' : y ∈ V₀.stableLead ξ := ⟨hy0, by simpa [hp] using hy.2⟩
        rw [indicator_of_mem hy']
        simp [hφ]
      · simp [hz y hy0]
    · rw [indicator_of_notMem hy]; exact bot_le

end ArithmeticCore.MilnorWood2.Core.DeckSplitting
