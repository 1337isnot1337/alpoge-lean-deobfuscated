/- Reading edition
Bounds the number of index subsets and supported exponent tuples, compares log(1/η) with
log(T/η)², and covers points by few discs on which approximate relations hold or few
points lie.
-/

import Mathlib
import P.AdditionalResults.Q.QExpansionMonomialsAndCounting
import P.AdditionalResults.R.RestrictionCoverCombinators
import P.AdditionalResults.R.RestrictionCountAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.CountingArgument

open Metric Finset

noncomputable section

variable {n : ℕ}

theorem card_subsets_le (boxSize : ℕ) : Fintype.card (CardSubsets boxSize) ≤ 2 ^ 8 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem card_supportedIndex_le (J : Finset (Fin 8)) (d : ℕ) :
    Fintype.card (SupportedIndex J d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem log_inv_nonneg_and_le_log_ratio_sq (T η : ℝ) (hT : 2 ≤ T) (hη : 0 < η) (hEtaLe15 : η ≤ 1 / 4) :
    0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (T / η) ^ 2 := by
  have hEightLe : 8 ≤ T / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have hOneLeLog : 1 ≤ Real.log (T / η) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (1 / η) ≤ Real.log (T / η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη.le)
  exact ⟨h0, by nlinarith⟩

open scoped Classical in
theorem exists_approximate_chart_cover (P : UpperHalfPlaneParametrization n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (E d : ℕ) :
    ∃ covConst : ℝ, 0 ≤ covConst ∧ ∀ (boxSize : ℕ) (Q : CardSubsets boxSize → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ),
      (∀ J' α s, (Q J' α).degreeOf s ≤ E) → (∀ J' : CardSubsets boxSize, ∃ α ∈ supportedTuples J'.1 d, Q J' α ≠ 0) →
      ∀ (CellAssignment : Finset ℂ) (T r η : ℝ), (CellAssignment : Set ℂ) ⊆ R → 2 ≤ T → 0 < r → r ≤ 1 / 4 → 0 < η →
      η ≤ 1 / 4 → ((∀ s ∈ S₀, P.e s = 0) ∨ ∀ u ∈ CellAssignment, u.im ≤ T) →
      ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ covConst * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 ∧
        (∀ u ∈ CellAssignment, ∃ j, u ∈ W j) ∧
        ∀ j, HasApproximateProjectiveChart (evaluatedCoefficientFamily P d Q) r η (W j ∩ CellAssignment) ∨ ((CellAssignment.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
  obtain ⟨C0, hC0Bound⟩ := ModularUnlikelyIntersections.A.disk_restriction_count (HeightElimination S₀ E) (placeLabel P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (qMonomial_differentiableOn P S₀ E)
  obtain ⟨C1, hC1Bound⟩ := ModularUnlikelyIntersections.A.strip_restriction_count (HeightElimination S₀ E) (n * E) (placeLabel P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (qMonomial_differentiableOn P S₀ E)
  refine ⟨max C0 0 + max C1 0, by positivity, ?_⟩
  intro boxSize Q hMonicRel hPowNeZero CellAssignment T r η hSAux hT hr hr' hη hEtaLe15 hCases
  have hp := card_subsets_le boxSize
  have hm : ∀ J' : CardSubsets boxSize, Fintype.card (SupportedIndex J'.1 d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card :=
    fun J' => card_supportedIndex_le J'.1 d
  obtain ⟨hLogLower, hL⟩ := log_inv_nonneg_and_le_log_ratio_sq T η hT hη hEtaLe15
  have hA : 0 ≤ r⁻¹ ^ 2 := by positivity
  have hC0LeMax : C0 ≤ max C0 0 := le_max_left _ _
  have hM1 : C1 ≤ max C1 0 := le_max_left _ _
  have hMaxC0Nonneg : 0 ≤ max C0 0 := le_max_right _ _
  have hMaxC1Nonneg : 0 ≤ max C1 0 := le_max_right _ _
  have hL2 : 0 ≤ Real.log (T / η) ^ 2 := by positivity
  rcases hCases with h0 | hFnBound2
  ·
    let evalFamily : (J' : CardSubsets boxSize) → ℂ → SupportedIndex J'.1 d → ℂ :=
      fun J' q α => MvPolynomial.eval (fun s : S₀ => P.φ s q) (Q J' α.1)
    have hct : ∀ J' u, evaluatedCoefficientFamily P d Q J' u = evalFamily J' (expTwoPiI u) := by
      intro J' u
      funext α
      have hf : (fun s : S₀ => P.β u s) = (fun s : S₀ => P.φ s (expTwoPiI u)) := by
        funext s
        simp [UpperHalfPlaneParametrization.β, h0 s.1 s.2]
      simp only [evaluatedCoefficientFamily, evalFamily, hf]
    choose w hw using fun (J' : CardSubsets boxSize) (α : SupportedIndex J'.1 d) => eval_eq_qMonomial_sum P S₀ E (Q J' α.1) (hMonicRel J' α.1)
    have hnz : ∀ J' : CardSubsets boxSize, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, evalFamily J' q α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := hPowNeZero J'
      obtain ⟨u, hu, hWitness⟩ := exists_eval_ne_zero5 P S₀ hI _ hQ
      refine ⟨⟨α, hα⟩, expTwoPiI u, qParam_mem_ball hu, ?_⟩
      have := congrFun (hct J' u) ⟨α, hα⟩
      rw [← this]
      exact hWitness
    obtain ⟨m, W, hmN, hcov, hW⟩ := hC0Bound (CardSubsets boxSize) (fun J' => SupportedIndex J'.1 d) evalFamily w r η hp hm
      (fun J' α q _ => hw J' α q) hnz hr hr' hη hEtaLe15
    refine ⟨m, fun j => expTwoPiI ⁻¹' W j, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C0 * r⁻¹ ^ 2 * Real.log (1 / η) := hmN
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (1 / η) := by gcongr
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (qParam_mem_quarterBall (hSAux hu)))
      exact ⟨j, hj⟩
    · intro j
      rcases hW j with hc | hs
      · left
        obtain ⟨t, ch, h1, h2, h3, h4, h5⟩ := hc
        refine ⟨t ∘ expTwoPiI, ch, fun u hu => h1 _ hu.1, h2, h3, h4, fun u hu a => ?_⟩
        obtain ⟨l, hl⟩ := h5 _ hu.1 a
        refine ⟨l, ?_⟩
        rw [hct a u]
        exact hl
      · right
        have : (CellAssignment.filter (fun u => u ∈ expTwoPiI ⁻¹' W j)).card ≤ 3 := by
          apply card_le_three_of_qParam_eq
          · intro u hu
            exact hSAux (Finset.mem_filter.1 hu).1
          · intro u hu v hWitness
            exact hs (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hWitness).2
        exact_mod_cast this
  ·
    choose w hw using fun (J' : CardSubsets boxSize) (α : SupportedIndex J'.1 d) => eval_beta_eq_combination P S₀ E (Q J' α.1) (hMonicRel J' α.1)
    have hnz : ∀ J' : CardSubsets boxSize, ∃ α, ∃ u ∈ upperHalf, evaluatedCoefficientFamily P d Q J' u α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := hPowNeZero J'
      obtain ⟨u, hu, hWitness⟩ := exists_eval_ne_zero5 P S₀ hI _ hQ
      exact ⟨⟨α, hα⟩, u, hu, hWitness⟩
    obtain ⟨m, W, hmN, hcov, hW⟩ := hC1Bound (CardSubsets boxSize) (fun J' => SupportedIndex J'.1 d) (evaluatedCoefficientFamily P d Q) w r η T hp hm
      (fun J' α u _ => hw J' α u) hnz hr hr' hη hEtaLe15 hT
    refine ⟨m, W, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C1 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := hmN
        _ ≤ max C1 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      exact Set.mem_iUnion.1 (hcov ⟨hSAux hu, hFnBound2 u hu⟩)
    · intro j
      rcases hW j with hc | hs
      · left
        exact ModularUnlikelyIntersections.A.relationIndex_mono (CardSubsets boxSize) _ (evaluatedCoefficientFamily P d Q) r r η η (W j) (W j ∩ CellAssignment) le_rfl le_rfl
          Set.inter_subset_left hc
      · right
        have : (CellAssignment.filter (fun u => u ∈ W j)).card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb =>
            hs (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
        have h' : ((CellAssignment.filter (fun u => u ∈ W j)).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end

end ModularUnlikelyIntersections.H.CountingArgument
