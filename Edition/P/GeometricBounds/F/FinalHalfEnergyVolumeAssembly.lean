/- Reading edition
Combines transfer of difference weights to subcovers and a nonnegativity criterion along
joined rays to assemble the final volume bound for weights shifted by half the
configuration energy.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open Filter

namespace ArithmeticCore.MilnorWood2.Normalization2

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma bounded_weight_nat_smul3 (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {B : X → ℝ}
    (hB : U.IsLogSumOfSquares B) (m : ℕ) : U.IsLogSumOfSquares ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, hAdd2, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using hAdd2 _ _ ih hB

private lemma weight_difference_add_nat_smul (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover)
    {φ χ : X → ℝ} (hφ : U.IsDifferenceOfLogWeights φ) (hχ : U.IsDifferenceOfLogWeights χ) (m : ℕ) : U.IsDifferenceOfLogWeights (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have hAdd2 := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', hAdd2 _ _ hB (bounded_weight_nat_smul3 hM hU hC m),
    hAdd2 _ _ hB' (bounded_weight_nat_smul3 hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma mem_weight_span_of_weight_difference2 {U : BranchedDomain X n} {φ : X → ℝ} (h : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma weight_difference_of_scaled_auto (hC : ScaledAutoGroupoidProperties) {U V : BranchedDomain X n} {J : X → ℂ} (hU : U.IsConnectedFiniteCover)
    (hV : U.IsLeadingScaledAuto V J) {φ : X → ℝ} (h : U.IsDifferenceOfLogWeights φ) : V.IsDifferenceOfLogWeights φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, hBSpec, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', hBSpec B hB, hBSpec B' hB', rfl⟩

private lemma degree_sub_half_nonneg_of_frequent_le (hH : DegreeLinearityAndAsymptotics) {W : BranchedDomain X (n + 1)} (hW : W.IsFiniteCover) {φ ψ : X → ℝ}
    (hφ : W.IsAdmissibleFunction φ) (hψ : W.IsAdmissibleFunction ψ)
    (hFreqDegree : ∃ᶠ l in genericFlagFilter n, (W.joinedRays l).degree3 ψ ≤ 2 * (W.joinedRays l).degree3 φ) :
    0 ≤ W.genericLineDegree (φ - (1 / 2 : ℝ) • ψ) := by
  obtain ⟨hHSpec, -⟩ := hH n X W hW
  have hφ' := hHSpec φ hφ
  have hψ' := hHSpec ψ hψ
  obtain ⟨l, hl, hlφ, hlSpec⟩ := (hFreqDegree.and_eventually (hφ'.1.and hψ'.1)).exists
  have hneg : W.IsAdmissibleFunction ((-(1 / 2 : ℝ)) • ψ) := Submodule.smul_mem _ _ hψ
  rw [sub_eq_add_neg, ← neg_smul, hφ'.2.2 _ hneg, hψ'.2.1]
  rw [hlφ, hlSpec] at hl
  linarith

theorem square_step_implication : SquareStepImplication := by
  intro hEstimates hCountInput hDual hInjFamily hExtension chart_properties n d μ E X _ U y L hE hU hy hL hμ η hη
  obtain ⟨Λ, hLambdaEq⟩ : ∃ Λ : X → ℝ, Λ = L - (1 / 2 : ℝ) • energy y + U.α := ⟨_, rfl⟩
  obtain ⟨hDataU, -, -, hChartRestriction2, hcover, -⟩ := chart_properties (n + 1) d X U y hU.1 hy
  have hAlpha : U.IsLogSumOfSquares U.α := (hEstimates.hData27 (n + 1) X U hU.1).2.2.2.2.2.2.1
  have hLAdmissible : U.IsAdmissibleFunction L := mem_weight_span_of_weight_difference2 hL
  have hΛ : U.IsAdmissibleFunction Λ := by
    rw [hLambdaEq]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hLAdmissible (Submodule.smul_mem _ _ (Submodule.subset_span hDataU)))
      (Submodule.subset_span hAlpha)
  obtain ⟨r, ξ, hrSpec4, hXiSpec, hXiBound, hσ⟩ := hInjFamily n μ X U Λ hU hΛ hμ
  obtain ⟨V, χ, hUV, hVSpec, hχ, hVExt, hdim⟩ := hExtension n r X U ξ hU hrSpec4 hXiSpec
  have hV : V.IsConnectedFiniteCover := (hEstimates.change (n + 1) X U V 1 hU hUV).1
  have hVPositive : V.IsDifferenceOfLogWeights (L + (μ : ℝ) • χ) :=
    weight_difference_add_nat_smul hEstimates.hData27 hV.1 (weight_difference_of_scaled_auto hEstimates.change hU hUV hL) hχ μ
  by_cases hfr : ∃ᶠ j in atTop,
      η * (E j).deg ≤ (dim ((V.pull ((E j).proj y)).boundedStepPoints ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) : ℝ)
  · exfalso
    have hyV : V.IsNormalizedConfiguration y := hChartRestriction2 V 1 hUV
    obtain ⟨hVData, -, -, -, hVCover, -⟩ := chart_properties (n + 1) d X V y hV.1 hyV
    have hβ : V.IsAdmissibleFunction (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • energy y) :=
      Submodule.sub_mem _ (mem_weight_span_of_weight_difference2 hVPositive) (Submodule.smul_mem _ _ (Submodule.subset_span hVData))
    have hNonneg : ∀ V' J, V.IsLeadingScaledAuto V' J → 0 ≤ V'.genericLineDegree (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • energy y) := by
      intro V' J hElim
      obtain ⟨hV', -, -, hChangeSpec⟩ := hEstimates.change (n + 1) X V V' J hV hElim
      have hYMem : V'.IsNormalizedConfiguration y := (chart_properties (n + 1) d X V y hV.1 hyV).2.2.2.1 V' J hElim
      have hEnergyV : V'.IsLogSumOfSquares (energy y) := (chart_properties (n + 1) d X V' y hV'.1 hYMem).1
      have hPositiveV : V'.IsDifferenceOfLogWeights (L + (μ : ℝ) • χ) := weight_difference_of_scaled_auto hEstimates.change hV hElim hVPositive
      refine degree_sub_half_nonneg_of_frequent_le hCountInput hV'.1 (mem_weight_span_of_weight_difference2 hPositiveV) (Submodule.subset_span hEnergyV) ?_
      refine hE n X V' y (L + (μ : ℝ) • χ) η hV' hYMem hPositiveV hη ?_
      refine hfr.mono fun j hj => ?_
      obtain ⟨hProjFirst, hProjSecond⟩ := hVCover (E j)
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ (E j).proj y) ((E j).proj y ⁻¹' V.Ω) :=
        ((hEstimates.hData27 (n + 1) X V hV.1).2.2.2.2.2.2.2.2 _ (mem_weight_span_of_weight_difference2 hVPositive)).1.comp
          hProjFirst.continuousOn fun _ hz => hz
      rw [((hChangeSpec _ ((E j).proj y) (E j).deg hProjSecond).2.2.2.2 _ hcont).2.2.2]
      exact hj
    obtain ⟨k, hk, h, hh, hkSpec⟩ := hDual n X V _ hV hβ (Or.inr hNonneg) 1 one_pos
    have hAlphaEq : V.α = U.α := by
      funext x
      simp only [BranchedDomain.α, hVSpec]
    have hSmulEq : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • energy y + (1 : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [hAlphaEq, hLambdaEq]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [hSmulEq] at hh
    obtain ⟨g, hg, hgf, hgSpec⟩ := hVExt ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) h hh
    have hg0 : g = 0 := hσ k hk g hg hgSpec
    apply hkSpec
    funext x
    by_cases hx : x ∈ V.Ω
    · rw [← hgf hx, hg0]
    · exact hh.2.1 x hx
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj
    rw [not_le] at hj
    have hd := hdim ((E j).Over y) ((E j).proj y) (E j).deg μ L (hcover (E j)).2 hLAdmissible
    have hd' : (dim ((U.pull ((E j).proj y)).boundedStepPoints (L ∘ (E j).proj y)) : ℝ) ≤
        dim ((V.pull ((E j).proj y)).boundedStepPoints ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) +
          r * ((E j).deg * U.indexWeight * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : U.volume3 (Λ + (μ : ℝ) • U.α) = U.volume3 (L - (1 / 2 : ℝ) • energy y + (μ + 1 : ℝ) • U.α) := by
      rw [hLambdaEq, add_smul, one_smul]
      congr 1
      abel
    rw [hvol] at hXiBound
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((E j).deg * U.indexWeight * (μ + n).choose (n + 1)) ≤
        (E j).deg * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          U.volume3 (L - (1 / 2 : ℝ) • energy y + (μ + 1 : ℝ) • U.α)) := by
      calc (r : ℝ) * ((E j).deg * U.indexWeight * (μ + n).choose (n + 1))
          = ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) * (r * U.indexWeight * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            U.volume3 (L - (1 / 2 : ℝ) • energy y + (μ + 1 : ℝ) • U.α) := mul_le_mul_of_nonneg_left hXiBound h1
        _ = _ := by ring
    nlinarith [hd', hj, key]

end ArithmeticCore.MilnorWood2.Normalization2
