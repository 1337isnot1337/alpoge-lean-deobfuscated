/- Reading edition
Under the band approximant hypothesis, shows stacks of zeta data and of lifts are close
within η√|σ|, bounds the family norm of a local product expansion by
(√n + ε + 1)√|σ|, and bounds cross energy by m.
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.R.RegularFamilyUniqueness
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.R.RestrictedTransferErrorBound
public import P.Zeta.P.PositiveScaleStackEnergyBounds
public import P.Zeta.C.CalibrationWitnessBounds
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem stack_zeta_unique (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → WeightSystem} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ ζ ζ' : ∀ α, CellStableFamily w sc (q α) (boundedStepFamily h η P α),
      ControlledApprox (StructuralData.stack fun α => (ζ α).toStructuralData) (StructuralData.stack fun α => (ζ' α).toStructuralData) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨threshold3, C₀, hS⟩ := exists_good_modulus_top_window hH
  refine ⟨threshold3, C₀, 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hS ce hce
  refine ⟨max c₁ 6000, ?_⟩
  intro B x bound12 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq ζ ζ'
  have hΘ : 100 ≤ Θ := s.step.ge
  have hThetaPow6000LeT : Θ ^ 6000 ≤ sc.T :=
    (pow_le_pow_right₀ (by linarith) (le_max_right c₁ 6000)).trans s.step.pow_le
  have hsup := (hc₁ (w := w) (U := sc.T / 4) hx (admissibleDefect.mono hx (le_max_left _ _) le_rfl le_rfl s) hm le_rfl).1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hT : (0 : ℝ) < sc.T := by linarith
  have hApprox39 : ∀ α, ControlledApprox (ζ α).toStructuralData (ζ' α).toStructuralData (2 / sc.T) := by
    intro α
    have hb : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
      have := s.step.hSymm
      linarith
    obtain ⟨Q, hQNonneg, hQq, hQAux, hQLogLower, hQSpec⟩ :=
      CellLemmas.exists_large_modulus_with_log_bound hΘ hThetaPow6000LeT hb (q α) (NeZero.pos (q α)) (hq α)
    haveI : NeZero Q := ⟨hQNonneg.ne'⟩
    obtain ⟨J⟩ := (hsup (P α) (hP α)).1 Q hQAux hQSpec
    exact PrimePowerApproximation.regular_families_close hQq hQLogLower J (ζ α) (ζ' α)
  have h2 : 2 / sc.T ≤ η := by
    have hη := s.step.hEtaPos7
    have hThetaSqLeT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hThetaPow6000LeT
    have h1 : 1 ≤ η * Θ := by
      have h := mul_le_mul_of_nonneg_left s.step.eta hη.le
      rwa [mul_inv_cancel₀ hη.ne'] at h
    rw [div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left hThetaSqLeT hη.le, mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Θ)]
  intro X hX
  refine (ControlledApprox.stack hApprox39 X hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

theorem lift_stack_near_zeta (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → WeightSystem} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ (J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η P α)) (ζ : ∀ α, CellStableFamily w sc (q α) (boundedStepFamily h η P α)),
      ControlledApprox (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack fun α => (ζ α).toStructuralData) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨threshold3, C₀, C, hC, H⟩ := stack_zeta_unique hH
  obtain ⟨threshold, H₁⟩ := admissibleDefect_scale_consequences 0
  refine ⟨max threshold3 threshold, C₀, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc⟩ := H ce (le_of_max_le_left hce)
  obtain ⟨c₂, hc₂⟩ := H₁ ce (le_of_max_le_right hce)
  refine ⟨max (max c c₂) 6000, ?_⟩
  intro B x bound12 Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq J ζ
  have hT := (hc₂ hx (admissibleDefect.mono hx (le_trans (le_max_right c c₂) (le_max_left _ _)) (Nat.zero_le _) le_rfl s)).1
  have hΘ : 100 ≤ Θ := s.step.ge
  have hThetaPow6000LeT : Θ ^ 6000 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (le_max_right _ _)).trans s.step.pow_le
  have hScaleLower := (CellLemmas.theta_log_and_rpow_bounds hΘ hThetaPow6000LeT).1
  have hcell : ∀ α, ∃ cellData4 : CellStableFamily w sc (q α) (boundedStepFamily h η P α), cellData4.toStructuralData = (J α).toRationalApproximantFamily.toStructuralData := by
    intro α
    obtain ⟨cellData4, h₀, _⟩ := PrimePowerApproximation.exists_regular_of_approximant hT ((hq α).trans hScaleLower) (J α)
    exact ⟨cellData4, h₀⟩
  choose cellData4 hFirstModel using hcell
  have key := hc hx (admissibleDefect.mono hx (le_trans (le_max_left c c₂) (le_max_left _ _)) le_rfl le_rfl s) hm hP hq cellData4 ζ
  simpa only [hFirstModel] using key

theorem unselected_le_sqrt (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → WeightSystem} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε, familyNorm s.y ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x bound12 Θ w sc h η σ _ _ _ P m q _ D R o ε hx s hm hP hq ho hAux hε st
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.scale9.hPowLeH)
  have hη := s.step.hEtaPos7
  have hEtaLeOneFiftieth : η ≤ 1 / 50 := s.step.scaleEta_pos_le_one.trans (by norm_num)
  have hR : 0 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by positivity
  by_cases hU : ∃ X : SampleDomain → Box q, Uniform2 X
  · obtain ⟨X, hX⟩ := hU
    rw [unselectedFactor_eq_normFromZero _ X hX]
    have hBc := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
    have hZetaYMem : ∀ α, (st.ζ α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun o => X o α) :=
      fun α => ⟨(st.ζ α).fix _ (hBc.1 α), (st.ζ α).mean _ (hBc.1 α)⟩
    have P' : norm2 ((StructuralData.stack fun α => (st.ζ α).toStructuralData).Y X) ^ 2 = ∑ α, norm2 ((st.ζ α).Y fun o => X o α) ^ 2 := by
      rw [← inner_self]
      simp only [← inner_self]
      exact PrimePowerApproximation.IndependentSums.gram_boxSum_of_indep hBc.2 hZetaYMem hZetaYMem
    have hOneLeT5 : 1 / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hT
    have hApprox39 : ∀ α, norm2 ((st.ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
      intro α
      have e1 := (abs_le.1 ((st.good α).norm_sq_eq_weighted_step_sum _ (hBc.1 α))).2
      have e2 := DefectVanishesOn.PositiveScaleEnergy.positive_step_self_energy_le (n := sc.n) hh hη hEtaLeOneFiftieth hm (hP α)
      linarith
    have hpi : norm2 ((StructuralData.stack fun α => (st.ζ α).toStructuralData).Y X) ^ 2 ≤ ((m : ℝ) + 1) * Fintype.card σ := by
      rw [P']
      calc ∑ α, norm2 ((st.ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
            Finset.sum_le_sum fun α _ => hApprox39 α
        _ = ((m : ℝ) + 1) * Fintype.card σ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hsq : norm2 ((StructuralData.stack fun α => (st.ζ α).toStructuralData).Y X) ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card σ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hpi)
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt sc.n + 1 := by
      have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) sc.n)
      have hSqrtNNonneg := Real.sqrt_nonneg (sc.n : ℝ)
      have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
      calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((Real.sqrt sc.n + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt sc.n + 1 := Real.sqrt_sq (by positivity)
    have hd := st.controlled_approx_of_same_point X hX
    have hNormLeDistAdd : norm2 (st.y.Y X) ≤ dist (st.y.Y X) ((StructuralData.stack fun α => (st.ζ α).toStructuralData).Y X) +
        norm2 ((StructuralData.stack fun α => (st.ζ α).toStructuralData).Y X) := dist_triangle _ _ _
    have hs0 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hs0]
  · unfold familyNorm
    rw [dif_neg hU]
    exact hR

theorem crossEnergy_le (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → WeightSystem} {m : ℕ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) →
    ∀ α, crossEnergy sc.n (boundedStepFamily h η P α) (boundedStepFamily h η P α) ≤ m := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x bound12 Θ w sc h η σ _ _ _ P m hx s hm hP α
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.scale9.hPowLeH)
  exact DefectVanishesOn.PositiveScaleEnergy.positive_step_self_energy_le hh s.step.hEtaPos7 (s.step.scaleEta_pos_le_one.trans (by norm_num)) hm (hP α)

end ZetaTheory.SieveParams.Sieve
