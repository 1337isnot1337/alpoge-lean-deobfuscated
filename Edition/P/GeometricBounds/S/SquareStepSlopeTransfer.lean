/- Reading edition
Transfers bounded differences and spans along scaled automorphic covers and shows a
nonnegative slope when degrees along lines are frequently comparable, assembling a square
step implication.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Filter

namespace ArithmeticCore.MilnorWood2.Core

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma bounded_nsmul (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {B : X → ℝ}
    (hB : U.IsLogSumOfSquares B) (m : ℕ) : U.IsLogSumOfSquares ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, hAddRelation, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using hAddRelation _ _ ih hB

private lemma difference_add_nsmul (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover)
    {φ χ : X → ℝ} (hφ : U.IsDifferenceOfLogWeights φ) (hχ : U.IsDifferenceOfLogWeights χ) (m : ℕ) : U.IsDifferenceOfLogWeights (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have hAddRelation := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', hAddRelation _ _ hB (bounded_nsmul hM hU hC m),
    hAddRelation _ _ hB' (bounded_nsmul hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma nonvanishing_near_cusp_of_difference {U : BranchedDomain X n} {φ : X → ℝ} (h : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma difference_transfer (hC : ScaledAutoGroupoidProperties) {U V : BranchedDomain X n} {J : X → ℂ} (hU : U.IsConnectedFiniteCover)
    (hV : U.IsLeadingScaledAuto V J) {φ : X → ℝ} (h : U.IsDifferenceOfLogWeights φ) : V.IsDifferenceOfLogWeights φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, hBSpec, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', hBSpec B hB, hBSpec B' hB', rfl⟩

private lemma span_transfer (hC : ScaledAutoGroupoidProperties) {U V : BranchedDomain X n} {J : X → ℂ} (hU : U.IsConnectedFiniteCover)
    (hV : U.IsLeadingScaledAuto V J) {φ : X → ℝ} (h : U.IsAdmissibleFunction φ) : V.IsAdmissibleFunction φ :=
  (hC n X U V J hU hV).2.2.1 φ h

private lemma auto_domain_subset {U V : BranchedDomain X n} {J : X → ℂ} (hV : U.IsLeadingScaledAuto V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨-, -, ⟨h, -, hEq, -⟩, -⟩ := hV
  rw [hEq]
  exact fun x hx => hx.1

private lemma regular_coord_of_auto (hM : RegularFunctionFacts) {U V : BranchedDomain X n} {J : X → ℂ} (hU : U.IsFiniteCover)
    (hV : U.IsLeadingScaledAuto V J) (l : Fin n) : V.IsRegularFunction fun x => U.p x l := by
  have h := (hM n X U hU).1 (MvPolynomial.X l)
  simp only [MvPolynomial.eval_X] at h
  exact hV.2.2.2.1 _ h

private lemma slope_nonneg_of_degree_le (hH : Normalization2.DegreeLinearityAndAsymptotics) {W : BranchedDomain X (n + 1)} (hW : W.IsFiniteCover) {φ ψ : X → ℝ}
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
  intro hEstimates hE rescaledSupportFiber existsInjFamily existsExtLimit n c μ t i X _ A U ψ W L hB hW hWU hWp hψ hL hμ ht hCombinationSystem η hη
  obtain ⟨Λ, hLambdaDef⟩ : ∃ Λ : A.recursiveStep i → ℝ, Λ = L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • W.α := ⟨_, rfl⟩
  have hAlphaProp : W.IsLogSumOfSquares W.α := (hEstimates.hData27 (n + 1) _ W hW.1).2.2.2.2.2.2.1
  have hLProp : W.IsAdmissibleFunction L := nonvanishing_near_cusp_of_difference hL
  have hΛ : W.IsAdmissibleFunction Λ := by
    rw [hLambdaDef]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hLProp (Submodule.smul_mem _ _ hψ))
      (Submodule.smul_mem _ _ (Submodule.subset_span hAlphaProp))
  obtain ⟨r, x, hrSpec, hxW, hxSpec, hσ⟩ := existsInjFamily n c μ t _ W Λ hW hΛ hμ ht hCombinationSystem
  obtain ⟨V, χ, hWV, hVExtends, hχ, hExtends, hdim⟩ := existsExtLimit n r _ W x hW hrSpec hxW
  have hV : V.IsConnectedFiniteCover := (hEstimates.change (n + 1) _ W V 1 hW hWV).1
  have hShiftedBundle : V.IsDifferenceOfLogWeights (L + (μ : ℝ) • χ) :=
    difference_add_nsmul hEstimates.hData27 hV.1 (difference_transfer hEstimates.change hW hWV hL) hχ μ
  have hCoverAll : ∀ j (h : i ≤ j), W.IsCoveringOfDegree (A.exists_power_series_correction h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((rescaledSupportFiber X A j).2.2.2.2.2 i h).2.2 (n + 1) W
  by_cases hfr : ∃ᶠ j in atTop, ∃ h : i ≤ j,
      η * (A.N j).relIndex (A.N i) ≤ (dim ((V.pull (A.exists_power_series_correction h)).boundedStepPoints ((L + (μ : ℝ) • χ) ∘ A.exists_power_series_correction h)) : ℝ)
  · exfalso
    have hPsiNonvanishing : V.IsAdmissibleFunction (ψ ∘ A.proj i) := span_transfer hEstimates.change hW hWV hψ
    have hβ : V.IsAdmissibleFunction (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) :=
      Submodule.sub_mem _ (nonvanishing_near_cusp_of_difference hShiftedBundle) (Submodule.smul_mem _ _ hPsiNonvanishing)
    have hIndexPos : 0 < (A.N i).index := (rescaledSupportFiber X A i).1
    have hDegreeNonneg : ∀ V' J, V.IsLeadingScaledAuto V' J → 0 ≤ V'.genericLineDegree (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) := by
      intro V' J hLeading
      obtain ⟨hV', -, -, hTransfer⟩ := hEstimates.change (n + 1) _ V V' J hV hLeading
      have hPositiveV : V'.IsDifferenceOfLogWeights (L + (μ : ℝ) • χ) := difference_transfer hEstimates.change hV hLeading hShiftedBundle
      have hPsiNonvanishingV : V'.IsAdmissibleFunction (ψ ∘ A.proj i) := span_transfer hEstimates.change hV hLeading hPsiNonvanishing
      refine slope_nonneg_of_degree_le hE.closing_estimate hV'.1 (nonvanishing_near_cusp_of_difference hPositiveV) hPsiNonvanishingV ?_
      have hmaps : Set.MapsTo (A.proj i) V'.Ω U.Ω :=
        fun y hy => hWU (auto_domain_subset hWV (auto_domain_subset hLeading hy))
      have hPullbackProp : ∀ l, V'.IsRegularFunction fun y => U.p (A.proj i y) l := by
        intro l
        have h := regular_coord_of_auto hEstimates.hData27 hV.1 hLeading l
        simpa [hVExtends, hWp] using h
      refine hB i n V' (L + (μ : ℝ) • χ) (η / (A.N i).index) hV' hmaps hPullbackProp hPositiveV (by positivity) ?_
      refine hfr.mono fun j ⟨h, hj⟩ => ⟨h, ?_⟩
      have hCoverV : V.IsCoveringOfDegree (A.exists_power_series_correction h) ((A.N j).relIndex (A.N i)) :=
        ((hEstimates.change (n + 1) _ W V 1 hW hWV).2.2.2 _ (A.exists_power_series_correction h) _ (hCoverAll j h)).1
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ A.exists_power_series_correction h) (A.exists_power_series_correction h ⁻¹' V.Ω) :=
        ((hEstimates.hData27 (n + 1) _ V hV.1).2.2.2.2.2.2.2.2 _ (nonvanishing_near_cusp_of_difference hShiftedBundle)).1.comp
          ((rescaledSupportFiber X A j).2.2.2.2.2 i h).2.1.continuous.continuousOn fun _ hz => hz
      rw [((hTransfer _ (A.exists_power_series_correction h) _ hCoverV).2.2.2.2 _ hcont).2.2.2]
      have hidx : ((A.N j).index : ℝ) = (A.N j).relIndex (A.N i) * (A.N i).index := by
        exact_mod_cast (Subgroup.relIndex_mul_index (A.anti h)).symm
      have hI : ((A.N i).index : ℝ) ≠ 0 := by positivity
      rw [hidx, show η / (A.N i).index * ((A.N j).relIndex (A.N i) * (A.N i).index : ℝ) =
        η * (A.N j).relIndex (A.N i) by field_simp]
      exact hj
    obtain ⟨k, hk, g, hg, hg0⟩ := hE.dual n _ V _ hV hβ (Or.inr hDegreeNonneg) (1 / t) (by positivity)
    have hAlphaEq : V.α = W.α := by
      funext y
      simp only [BranchedDomain.α, hVExtends]
    have hScaledEq : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [hAlphaEq, hLambdaDef]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [hScaledEq] at hg
    obtain ⟨g', hg', hgg', hExtEq⟩ := hExtends ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) g hg
    have hgZero : g' = 0 := hσ k hk g' hg' hExtEq
    apply hg0
    funext y
    by_cases hy : y ∈ V.Ω
    · rw [← hgg' hy, hgZero]
    · exact hg.2.1 y hy
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj h
    have hj' : (dim ((V.pull (A.exists_power_series_correction h)).boundedStepPoints ((L + (μ : ℝ) • χ) ∘ A.exists_power_series_correction h)) : ℝ) <
        η * (A.N j).relIndex (A.N i) := by
      by_contra hc
      exact hj ⟨h, not_lt.mp hc⟩
    have hd := hdim (A.recursiveStep j) (A.exists_power_series_correction h) ((A.N j).relIndex (A.N i)) μ L (hCoverAll j h) hLProp
    have hd' : (dim ((W.pull (A.exists_power_series_correction h)).boundedStepPoints (L ∘ A.exists_power_series_correction h)) : ℝ) ≤
        dim ((V.pull (A.exists_power_series_correction h)).boundedStepPoints ((L + (μ : ℝ) • χ) ∘ A.exists_power_series_correction h)) +
          r * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : W.volume3 (Λ + (c / t : ℝ) • W.α) =
        W.volume3 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
      rw [hLambdaDef]
      congr 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvol] at hxSpec
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) ≤
        (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          W.volume3 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α)) := by
      calc (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1))
          = ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
              (r * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            W.volume3 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
            gcongr
        _ = _ := by ring
    nlinarith [hd', hj', key]

end ArithmeticCore.MilnorWood2.Core
