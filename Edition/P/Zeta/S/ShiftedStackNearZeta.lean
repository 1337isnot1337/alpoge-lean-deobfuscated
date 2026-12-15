/- Reading edition
Proves under the band approximant hypothesis that a shifted stack built from repeated
profiles approximates the stack of zeta data within δ1 times the square root of the index
cardinality.
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.R.ReplicationOfRationalApproximants
public import P.Zeta.F.FrameAndModulusSetup
public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.S.StageExpansionExtraction
public import P.Zeta.S.ScaledHeightInequalities
public import P.Zeta.S.SplitIndexTranslationTransfer
public import P.ZeroEstimates.P.PlaceNuDistanceEqualsCenteredDistance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem shifted_stack_near_zeta (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {θ : ℝ≥0} {K P : σ → WeightSystem} {m e ex e₃ : ℕ} {D R o ε Λ e₀ U δ δ₁ : ℝ} (N : ℕ),
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (2 * Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ bound12 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (K α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    CappedProfileApproximationData w sc h η σ θ K P e ex e₃ D R o ε (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ (3 * sc.n * Real.log sc.Y) U δ δ₁ →
    ∃ v : StructuralData w (Box fun _ : σ × Fin N => 2 ^ ex),
      HasUniformPathApproximation v (Θ ^ 13 * Real.sqrt N)
        (N * (D - h * (∑ α, WeightSystem.wt (cappedWeights θ K α) η m 0 (MatrixExpBound.topScaleIndex η)) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
        (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
      AsympMonotone v (sc.T ^ (1 / 1000 : ℝ)) (Θ ^ 11 * N) (2 * N * e₀) ∧
      PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η fun p : σ × Fin N => P p.1) v (3 * sc.n * Real.log sc.Y) U δ ∧
      ∀ ζ : ∀ p : σ × Fin N, CellStableFamily w sc (2 ^ e₃) (boundedStepFamily h η (fun p : σ × Fin N => P p.1) p),
        (∀ p, PrimePowerApproximation.CellApproximationBounds (ζ p)) →
        Le liftAdd v (StructuralData.stack fun p => (ζ p).toStructuralData) (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  obtain ⟨cr, hdr⟩ := frame_band_approximation_transfer hH
  obtain ⟨ceMid, midConst, hmid⟩ := tower_sandwich_bounds cr
  obtain ⟨ceFr, hfr⟩ := exists_frame4 cr
  obtain ⟨ceB, powConst, hPowLe⟩ := moduli_bounds_and_lifts hH cr
  obtain ⟨cCop, copConst, hcop⟩ := RepeatedExpansion.repeat_expansion_bounds hH
  obtain ⟨numParam, numConst, C, hOneLeC, hnum⟩ := ScaledHeight.exists_constants_for_defect_bounds cr
  obtain ⟨ceSup, supConst, hsup⟩ := exists_good_modulus_top_window hH
  obtain ⟨cFac, hfac⟩ := admissibleDefect_scale_consequences 0
  refine ⟨max (max (max ceMid ceFr) (max ceB cCop)) (max (max numParam ceSup) cFac),
    max (max (max midConst cr) (max powConst copConst)) (max numConst supConst), C, hOneLeC, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨hExponentBound, hMulExponentBound⟩, hCeBound, hCeBoundAux⟩, ⟨hCeLeft, hCeRight⟩, hCeRest⟩ := hce
  obtain ⟨cM, hM⟩ := hmid ce hExponentBound
  obtain ⟨cF, hF⟩ := hfr ce hMulExponentBound
  obtain ⟨cB, hB⟩ := hPowLe ce hCeBound
  obtain ⟨cCopAux, hDegZero⟩ := hcop ce hCeBoundAux
  obtain ⟨cN, hN⟩ := hnum ce hCeLeft
  obtain ⟨cS, hS⟩ := hsup ce hCeRight
  obtain ⟨cFac2, hFacBound⟩ := hfac ce hCeRest
  refine ⟨max (max (max cM cF) (max cB cCopAux)) (max (max cN cS) cFac2), ?_⟩
  intro B x bound12 Θ w sc h η σ _ _ _ θ K P m e ex e₃ D R o ε Λ e₀ U δ δ₁ N hx hst hStepLe hStepAux hRBound hEvalRZero hD0 hDThetaBound
    hONonneg hoLeInvPow hm he hDeltaLower3 hδ1 hDeltaOneNonneg hDeltaLeOne2 hε0 hkAux4 hK hP hLambdaLower3 hLeTheta2 hEZeroMomentZero hEZeroLeQuarterPow hex hlo hN1 hN2 hExpansionConditions
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hst.scale9.hPowLeH
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.etaPos
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := hst.step.scaleEta_pos_le_one.trans (by norm_num)
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hcard : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ := by rw [Fintype.card_sum]; omega
  have sM := hst.mono (c' := cM) (C₀' := midConst) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hStB := hst.mono (c' := cB) (C₀' := powConst) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hStCop := hst.mono (c' := cCopAux) (C₀' := copConst) hx (by simp [le_max_iff]) (by simp [le_max_iff]) hcard
  have hStNum := hst.mono (c' := cN) (C₀' := numConst) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hStSup := hst.mono (c' := cS) (C₀' := supConst) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hStFac := hst.mono (c' := cFac2) (C₀' := 0) hx (by simp [le_max_iff]) (Nat.zero_le _) le_rfl
  obtain ⟨-, -, -, -, -, -, hFacEstimate, -⟩ := hFacBound hx hStFac
  set combinedP : σ ⊕ σ → WeightSystem := Sum.elim P (cappedWeights θ K) with hSumElim
  have hCombinedPSpec : ∀ α, (combinedP α).withinBounds m 0 (MatrixExpBound.topScaleIndex η) := by
    rintro (i | i)
    · exact hP i
    · exact cappedWeights_withinBounds θ hK i
  set W : σ → ℝ := fun i => WeightSystem.wt (cappedWeights θ K i) η m 0 (MatrixExpBound.topScaleIndex η) with hWDef2
  have hW : ∀ i, 0 ≤ W i ∧ W i ≤ sc.n := by
    intro i
    obtain ⟨h0, h1⟩ := top_window_weight_bounds (P := cappedWeights θ K i) (m := m) hη (hst.step.scaleEta_pos_le_one.trans (by norm_num))
      (cappedWeights_withinBounds θ hK i).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨hNData, hNDataAux, hMParam, hZParam, hScaleData, hScaleDataAux, hPowBound, hPowBetaBound, hApproxData, hApproxAux, hApproxBetaBound, hApproxEstimateAux, hApproxEstimate, hEstimateAux6, hEstimateLower, hEstimateUpper, hEstimateFinal, hErrorAux,
    hNEstimateLower, hNEstimateUpper, hNEstimateFinal⟩ := hN (W := W) hx hStNum hD0 hDThetaBound hONonneg hoLeInvPow hε0 hkAux4 hLambdaLower3 hLeTheta2 hex hlo he hN1 hN2 hW
  obtain ⟨s, hsSpec, hCases, hInd⟩ := ScaledHeight.exists_monotone_expansion_of_stage hExpansionConditions N
  have hScaleLeTheta : bound12 ≤ Θ := hst.hScaleBoundLeTheta
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hExLogLeELog : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    have : (ex : ℝ) ≤ e := by exact_mod_cast hex
    exact mul_le_mul_of_nonneg_right this hLogTwoPos.le
  have hLogTwoPow : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have hCombinedLogBound : ∀ α, Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (i | i)
    · simp only [Sum.elim_inl]; rw [hLogTwoPow]; linarith
    · simp only [Sum.elim_inr]; rw [hLogTwoPow]
  have hThetaSqLeN : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ hOneLeTheta (by norm_num)).trans hN1
  obtain ⟨hCopFirst, hCopSecond, hDegreeConclusion⟩ := hDegZero N hx hStCop hm hCombinedPSpec (fun α => (hCombinedLogBound α).trans (he.trans hScaleLeTheta)) hRBound hEvalRZero hD0
    hDThetaBound hONonneg hoLeInvPow hε0 (by linarith) hThetaSqLeN hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx hStSup hm le_rfl
  have hNonemptyAt : ∀ α, Nonempty (w.VanishingWeights sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α)
      ((combinedP α).toBoundedStep h η)) := by
    intro α
    refine (hsupp (combinedP α) (hCombinedPSpec α)).1 _ ?_ ?_
    · rcases α with i | i
      · simp only [Sum.elim_inl]; rw [hLogTwoPow]; exact hlo
      · simp only [Sum.elim_inr]; rw [hLogTwoPow]; linarith
    · linarith [hCombinedLogBound α]
  let J : ∀ α, w.VanishingWeights sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α) (boundedStepFamily h η combinedP α) :=
    fun α => (hNonemptyAt α).some
  have hcell : ∀ i : σ, ∃ ζ : CellStableFamily w sc (2 ^ (5 * sc.n)) ((cappedWeights θ K i).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro i
    refine (hsupp _ (cappedWeights_withinBounds θ hK i)).2 _ ?_ ?_
    · rw [hLogTwoPow]; push_cast; exact le_rfl
    · rw [hLogTwoPow]; push_cast; exact hNDataAux
  set G := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη hEtaLeOneDivFifty 0 (MatrixExpBound.topScaleIndex η) with hG
  have hβ : G.β = h := by simp [hG, ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid]
  have hMid := hM (M := 2 * Fintype.card σ) (z := e * Real.log 2) hh hη hEtaLeOneDivFifty hx sM hMParam he hZParam
  have hE : ∀ α, 3 * sc.n * Real.log sc.Y ≤ ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    rintro (i | i)
    · exact ⟨hlo, hExLogLeELog⟩
    · exact ⟨hlo.trans hExLogLeELog, le_rfl⟩
  have hSumCardLeTheta : (Fintype.card (σ ⊕ σ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hcard).trans hst.step.names
  obtain ⟨Ω, hOmega⟩ := hF (σ := σ ⊕ σ) (P := combinedP) (N := N) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hh hη hEtaLeOneDivFifty hx sF hm hCombinedPSpec hSumCardLeTheta hE hScaleData hScaleDataAux
  have hPowSumElimEq : (fun α : σ ⊕ σ => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α)) =
      Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) := by
    funext α; rcases α with i | i <;> rfl
  rw [hPowSumElimEq] at hOmega
  obtain ⟨hB1, hBAux, hBFinal⟩ := hB (w := w) (σ := σ ⊕ σ) (P := combinedP) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hx hStB hm hCombinedPSpec he hE
  have hI : AdaptedPathDistanceIdentity w.A := fun ℓ _ _ hx hx' => dist_nu_eq_dist_centered w.exact ℓ hx hx'
  have hsum : ∑ i : σ, ZetaTheory.totalProfileMass sc.n (boundedStepFamily h η combinedP (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ i, h * W i * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
        (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ZetaTheory.totalProfileMass sc.n (boundedStepFamily h η combinedP (Sum.inr i)) = h * W i := decreasing_sum_eq_wt hh hη hm (cappedWeights_withinBounds θ hK i)
    rw [h1, hβ]
    simp only [Sum.elim_inr]
    rw [hLogTwoPow e]
  obtain ⟨sizeCeiling, _, y', -, -, hRadiusEstimate, hXSpec, hCaseEstimate, hYSpec⟩ := hdr w hI sc G Θ (e * Real.log 2) hMid σ σ N
    (boundedStepFamily h η combinedP) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) Ω hOmega J
    (fun α => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α + 2 * sc.n))
    (by intro α; rw [hβ]; rcases α with i | i
        · exact hB1 (Sum.inl i)
        · exact hB1 (Sum.inr i))
    (by intro α; rcases α with i | i
        · exact hBAux (Sum.inl i)
        · exact hBAux (Sum.inr i))
    (by intro α Q _ h1 h2; rcases α with i | i
        · exact hBFinal (Sum.inl i) Q h1 h2
        · exact hBFinal (Sum.inr i) Q h1 h2)
    (fun _ : σ => 2 ^ (5 * sc.n)) (fun _ => hPowBound) (fun _ => by rw [hβ]; exact hPowBetaBound)
    (fun i => (hcell i).choose) (fun i X hX => (hcell i).choose_spec.norm_sq_eq_weighted_step_sum X hX)
    (RepeatedExpansion.repeatFamily N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨hCopFirst X hX, hCopSecond J X hX⟩) hApproxData hApproxAux (by positivity) (by rw [hβ]; exact hApproxBetaBound)
    (by positivity) hApproxEstimateAux (by positivity) hApproxEstimate (h * sc.T ^ 2) sc.T sc.T⁻¹ hFacEstimate hEstimateLower (by rw [hβ]; exact hEstimateAux6)
    (by
      show N * D + h - N * ∑ i : σ, ZetaTheory.totalProfileMass sc.n (boundedStepFamily h η combinedP (Sum.inr i)) *
          (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
            Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ h * sc.T ^ 2 / 10 ^ 9
      rw [hsum, hβ]
      exact hEstimateUpper)
  refine ⟨y', ?_, ?_, ?_, ?_⟩
  · refine pathApprox_mono hRadiusEstimate hNEstimateLower ?_ hNEstimateFinal
    show N * D + h - N * ∑ i : σ, ZetaTheory.totalProfileMass sc.n (boundedStepFamily h η combinedP (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
          (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ _
    rw [hsum, hβ]
    exact hNEstimateUpper
  · have h1 := hXSpec _ _ _ (hDegreeConclusion _ _ _ hsSpec) hEstimateFinal
    refine asympMonotone_mono h1 hErrorAux ?_
    have : (0 : ℝ) ≤ N * e₀ := by positivity
    linarith
  · intro Q _ hQ hQAux hQFinal
    have h1 := hCaseEstimate _ _ (hCases Q hQ hQAux hQFinal)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact h1
  · intro ζ hζ
    have h1 := hYSpec _ (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) _ (hInd ζ hζ)
    rw [Fintype.card_prod, Fintype.card_fin]
    have hact : (liftAdd (Q := fun _ : σ × Fin N => 2 ^ ex) (q := fun _ : σ × Fin N => 2 ^ e₃)) =
        shiftResidues (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) := by
      funext X d k
      simp [shiftResidues, liftAdd]
    rw [hact]
    exact h1

end ZetaTheory.SieveParams.Sieve
