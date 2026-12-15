/- Reading edition
Constructs, under the band approximant hypothesis, a repeated local product expansion
whose height parameter records an explicit energy decrease plus a correction of order
h·N·(n² + εn e²).
-/

module

public import P.Zeta.F.FrameAndModulusSetup
public import P.Zeta.Z.ZetaStackComparisons
public import P.Zeta.M.MixedModulusResidueLift
public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.R.RepeatedExpansionFamily
public import P.Zeta.U.UnitBoxExpansionTransport
public import P.Zeta.O.OffsetHeightBounds
public import P.ZeroEstimates.P.PlaceNuDistanceEqualsCenteredDistance
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem product_expansion_energy_drop (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → WeightSystem} {m e : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (e : ℝ) * Real.log 2 ≤ bound12 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    HasLocalProductExpansion w sc h η P (fun _ : σ => 2 ^ e) D R o ε →
    Nonempty (HasLocalProductExpansion w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => 2 ^ f p.1)
      (N * (D - h * (∑ α, WeightSystem.wt (P α) η m 0 (MatrixExpBound.topScaleIndex η) * ((e : ℝ) - f α)) * Real.log 2) +
        C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
      (Θ ^ 13 * Real.sqrt N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + 2 * η)) := by
  obtain ⟨cr, hCr⟩ := exists_modulus_change_entropy_bound hH
  obtain ⟨ceMid, midConst, hmid⟩ := tower_sandwich_bounds cr
  obtain ⟨ceFr, hfr⟩ := exists_frame4 cr
  obtain ⟨ceB, powConst, hPowLe⟩ := moduli_bounds_and_lifts hH cr
  obtain ⟨cCop, thresholdCop, hcop⟩ := RepeatedExpansion.repeat_expansion_bounds hH
  obtain ⟨numParam, hNumParam, C, hOneLeC, hnum⟩ := OffsetHeight.offset_height_ineq cr
  obtain ⟨cSup, thresholdSup, hsup⟩ := exists_good_modulus_top_window hH
  refine ⟨max (max (max ceMid ceFr) (max ceB cCop)) (max numParam cSup),
    max (max (max midConst cr) (max powConst thresholdCop)) (max hNumParam thresholdSup), C, hOneLeC, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨hExponentBound, hMulExponentBound⟩, hCeBound, hCeBoundAux⟩, hCeLeft, hCeRight⟩ := hce
  obtain ⟨cM, hM⟩ := hmid ce hExponentBound
  obtain ⟨cF, hF⟩ := hfr ce hMulExponentBound
  obtain ⟨cB, hB⟩ := hPowLe ce hCeBound
  obtain ⟨cCopAux, hDegZero⟩ := hcop ce hCeBoundAux
  obtain ⟨cN, hN⟩ := hnum ce hCeLeft
  obtain ⟨cS, hS⟩ := hsup ce hCeRight
  refine ⟨max (max (max cM cF) (max cB cCopAux)) (max cN cS), ?_⟩
  intro B x bound12 Θ w sc h η σ _ _ _ P m e f D R o ε N hx hst hRBound hEvalRZero hD0 hDThetaBound hONonneg hInvTBound hm he hlo hε0 hLeOne hP
    hFiveNLeF hf2 hN1 hN2 s
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hst.scale9.hPowLeH
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.etaPos
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := hst.step.scaleEta_pos_le_one.trans (by norm_num)
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hScaleBoundLeTheta2 : bound12 ≤ Θ := hst.hScaleBoundLeTheta
  have sM := hst.mono (c' := cM) (C₀' := midConst) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hStB := hst.mono (c' := cB) (C₀' := powConst) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hStCop := hst.mono (c' := cCopAux) (C₀' := thresholdCop) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hStNum := hst.mono (c' := cN) (C₀' := hNumParam) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hStSup := hst.mono (c' := cS) (C₀' := thresholdSup) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  set W : σ → ℝ := fun α => WeightSystem.wt (P α) η m 0 (MatrixExpBound.topScaleIndex η) with hWDef2
  have hW : ∀ α, 0 ≤ W α ∧ W α ≤ sc.n := by
    intro α
    obtain ⟨h0, h1⟩ := top_window_weight_bounds (P := P α) (m := m) hη (hst.step.scaleEta_pos_le_one.trans (by norm_num)) (hP α).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨hNData, hNDataAux, hMParam, hZParam, hScaleData, hScaleDataAux, hPowBound, hPowBetaBound, hApproxData, hApproxAux, hApproxBetaBound, hApproxEstimateAux, hApproxEstimate, hNEstimateLower, hNEstimateUpper, hNEstimateFinal, hNConclusion2⟩ :=
    hN (W := W) hx hStNum hD0 hDThetaBound hONonneg hInvTBound hε0 hLeOne hlo he hFiveNLeF hf2 hN1 hN2 hW
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoPow : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have hfe : ∀ α, (f α : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    intro α
    have : (f α : ℝ) ≤ e := by exact_mod_cast (le_trans (Nat.le_add_right _ _) (hf2 α))
    exact mul_le_mul_of_nonneg_right this hLogTwoPos.le
  have hThetaSqLeN : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ hOneLeTheta (by norm_num)).trans hN1
  obtain ⟨hPowerData, hPowerDataAux, -⟩ := hDegZero N hx hStCop hm hP (fun _ => by rw [hLogTwoPow]; linarith) hRBound hEvalRZero hD0 hDThetaBound hONonneg hInvTBound
    hε0 (by linarith) hThetaSqLeN hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx hStSup hm le_rfl
  have hStepNonempty : ∀ α, Nonempty (w.VanishingWeights sc (2 ^ e) ((P α).toBoundedStep h η)) := by
    intro α
    refine (hsupp (P α) (hP α)).1 _ ?_ ?_
    · rw [hLogTwoPow]; exact hlo
    · rw [hLogTwoPow]; linarith
  let J : ∀ α, w.VanishingWeights sc ((fun _ : σ => 2 ^ e) α) (boundedStepFamily h η P α) := fun α => (hStepNonempty α).some
  have hcell : ∀ α, ∃ ζ : CellStableFamily w sc (2 ^ f α) ((P α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α
    refine (hsupp _ (hP α)).2 _ ?_ ?_
    · rw [hLogTwoPow]
      have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast hFiveNLeF α
      push_cast
      exact mul_le_mul_of_nonneg_right this hLogTwoPos.le
    · rw [hLogTwoPow]; linarith [hfe α]
  set G := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη hEtaLeOneDivFifty 0 (MatrixExpBound.topScaleIndex η) with hG
  have hβ : G.β = h := by simp [hG, ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid]
  have hMEstimate := hM (M := Fintype.card σ) (z := e * Real.log 2) hh hη hEtaLeOneDivFifty hx sM hMParam he hZParam
  have hE : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := fun _ => ⟨hlo, le_rfl⟩
  obtain ⟨Ω, hOmega⟩ := hF (σ := σ) (P := P) (N := N) (e := fun _ : σ => e) (z := e * Real.log 2) hh hη hEtaLeOneDivFifty hx sF hm
    hP hst.step.names hE hScaleData hScaleDataAux
  obtain ⟨hB1, hTwoLe, hProbBound⟩ := hB (w := w) (σ := σ) (P := P) (e := fun _ : σ => e) (z := e * Real.log 2) hx hStB hm hP
    he hE
  have hI : AdaptedPathDistanceIdentity w.A := fun ℓ _ _ hx hx' => dist_nu_eq_dist_centered w.exact ℓ hx hx'
  obtain ⟨fiberData, _, -, -, -, fibreInterpInt⟩ := hCr w hI sc G Θ (e * Real.log 2) hMEstimate σ N (boundedStepFamily h η P) (fun _ : σ => 2 ^ e) Ω hOmega
    J (fun _ : σ => 2 ^ (e + 2 * sc.n)) (fun α => by rw [hβ]; exact hB1 α) (fun α => hTwoLe α)
    (fun α Q _ h1 h2 => hProbBound α Q h1 h2) Finset.univ (fun α => 2 ^ f α) (fun α _ => hPowBound α)
    (fun α _ => by rw [hβ]; exact hPowBetaBound α) (fun α _ => (hcell α).choose)
    (fun α _ X hX => (hcell α).choose_spec.norm_sq_eq_weighted_step_sum X hX)
    (RepeatedExpansion.repeatFamily N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨hPowerData X hX, hPowerDataAux J X hX⟩) hApproxData hApproxAux (by positivity) (by rw [hβ]; exact hApproxBetaBound)
    (by positivity) hApproxEstimateAux (by positivity) hApproxEstimate
  obtain ⟨st⟩ := OffsetHeight.nonempty_expansion_of_unit_box (w := w) (sc := sc) (h := h) (η := η) (P := P) J
    (fun α _ => (hcell α).choose) (fun α _ => (hcell α).choose_spec) _ fibreInterpInt
    (ε' := ε + 2 * η) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right hNConclusion2 (Real.sqrt_nonneg _))
  have hsum : ∑ α ∈ Finset.univ, ZetaTheory.totalProfileMass sc.n (boundedStepFamily h η P α) *
        (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
          (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : ZetaTheory.totalProfileMass sc.n (boundedStepFamily h η P α) = h * W α := decreasing_sum_eq_wt hh hη hm (hP α)
    rw [h1, hβ, hLogTwoPow e]
  obtain ⟨st', -⟩ := HasLocalProductExpansion.mono (D' := N * (D - h * (∑ α, WeightSystem.wt (P α) η m 0 (MatrixExpBound.topScaleIndex η) * ((e : ℝ) - f α)) *
      Real.log 2) + C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
    (R' := Θ ^ 13 * Real.sqrt N) (o' := Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε' := ε + 2 * η)
    (by
      show N * D + h - N * ∑ α ∈ Finset.univ, ZetaTheory.totalProfileMass sc.n (boundedStepFamily h η P α) *
          (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
            (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card σ * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ _
      rw [hsum, hβ]
      exact hNEstimateUpper)
    hNEstimateLower hNEstimateFinal le_rfl st
  exact ⟨st'⟩

end ZetaTheory.SieveParams.Sieve
