/- Reading edition
Proves that the transform associated with a test function on a finite group is integrable
along every vertical line.
-/

module

public import P.Zeta.L.LaplaceVerticalDecay
public import P.Zeta.L.LaplaceEntireness
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace ZetaTheory.VerticalTestTransform

open Complex MeasureTheory ZetaTheory.ExplicitFormula

theorem integrable_test_transform_vertical {G : Type*} [Group G] [Fintype G] {T : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (σ : G) (c : ℝ) :
    Integrable fun t : ℝ => twistedCorrelationTransform T F σ (c + t * I) := by
  have hbound : ∀ τ, ∃ M, ∀ u ∈ Set.Icc 0 T, |F τ u| ≤ M := fun τ => by
    obtain ⟨_, hbv, _⟩ := hF τ
    refine ⟨|F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
    have h := hbv.dist_le hu ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at h
    have h' := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have hProdIntegrable : ∀ τ, Integrable fun t : ℝ =>
      truncatedLaplace T (F (σ * τ)) (c + t * I) * truncatedLaplace T (F τ) (-(c + t * I)) := by
    intro τ
    obtain ⟨hm1, hFShiftAux, _⟩ := hF (σ * τ)
    obtain ⟨hFTauMeas, hFTauAux, _⟩ := hF τ
    obtain ⟨mShift, hM1⟩ := hbound (σ * τ)
    obtain ⟨M2, hM2⟩ := hbound τ
    have hContShift := (laplace_differentiable hT.le hm1 hM1).continuous
    have hContTau := (laplace_differentiable hT.le hFTauMeas hM2).continuous
    obtain ⟨C1, hBoundShift⟩ := laplace_decay_on_strip hT hm1 hFShiftAux c c
    obtain ⟨cTau, hBoundTau⟩ := laplace_decay_on_strip hT hFTauMeas hFTauAux (-c) (-c)
    have hcont : Continuous fun t : ℝ =>
        truncatedLaplace T (F (σ * τ)) (c + t * I) * truncatedLaplace T (F τ) (-(c + t * I)) := by
      fun_prop
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
      (by norm_num [Module.finrank_self])).const_mul (C1 * cTau)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h1 := hBoundShift c t le_rfl le_rfl
    have h2 := hBoundTau (-c) (-t) le_rfl le_rfl
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [abs_neg] at h2
    rw [norm_mul, Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, hneg]
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖truncatedLaplace T (F (σ * τ)) (c + t * I)‖ * ‖truncatedLaplace T (F τ) (↑(-c) + ↑(-t) * I)‖
        ≤ C1 / (1 + |t|) * (cTau / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C1 * cTau * ((1 + |t|) ^ 2)⁻¹ := by field_simp
  simp only [twistedCorrelationTransform]
  exact integrable_finset_sum _ fun τ _ => hProdIntegrable τ

end ZetaTheory.VerticalTestTransform
