/- Reading edition
Under scale, antitonicity, gap and admissibility hypotheses, bounds from below the pairing
of a gathered profile with the barycenter of a weighted tower by an explicit
depth-weighted sum minus a small error.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.L.LevelSumPairingLowerBound
public import P.Zeta.C.ConfigurationPairingBound
public import P.Zeta.S.StableWeightBusemannPointComparison
public import P.Zeta.L.LadderPairingComparison
public import P.Zeta.P.ProfileStabilityBusemannTransfer

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localPairScore (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : WeightProfile L) (X : SampleDomain → ResidueVector E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.index7 →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.bandScale i)) →
      E.SizeParams m (E.weight3 v) q → E.liftStable m r (E.Z ^ k')⁻¹ (E.weight3 v) → E.AdmissibleModulus m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      E.bandWidth * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weight3 v) q X) (E.S.nu2 (E.piSuffixProd σ r X)) := by
  intro k
  obtain ⟨c0, h0⟩ := pairing_ge_weighted_level_sum hH k
  obtain ⟨thresholdAux, c2, h2⟩ := gamma_le_configuration_pairing hH (k + 3)
  obtain ⟨thresholdLower, lowerConstant, h3⟩ := busemann_center_change_of_stability hH (k + 3)
  obtain ⟨thresholdFirstTerm, firstTermConstant, h4⟩ := pairing_ladder_le_combined hH (k + 3)
  obtain ⟨thresholdMul, mulConstant, h5⟩ := busemann_transfer_of_weight_stability hH (k + 3)
  refine ⟨max (max thresholdAux thresholdLower) (max thresholdFirstTerm thresholdMul), max (max c0 (max c2 lowerConstant)) (max firstTermConstant mulConstant), ?_⟩
  intro E hE m m' r q _ σ α τ i v X hm hmm hrm hIndexBound hmn hi hσ hTauSpec hSigma hα0 hAlphaLeSigma hAlphaSome hMemAll hGood hValid hq hX
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hMonoDelta : ∀ {m r : ℕ} {a : GaloisWeightFamily L} {δ δ' : ℝ}, δ ≤ δ' → E.liftStable m r δ a → E.liftStable m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' h1 h2 h3 h4 h5
    exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ
  have hInvZPowAntitone : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have hk : 4 * (E.g.β * (E.Z ^ (k + 3))⁻¹) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hβ := E.g.betaPos
    have e : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : (E.Z ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith
    have hBetaScaledPos : 0 < E.g.β * (E.Z ^ (k + 1))⁻¹ := by positivity
    rw [e]
    calc 4 * (E.g.β * ((E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹))
        = 4 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := one_mul _
  refine h0 E (hE.mono (le_max_of_le_left (le_max_left _ _))) _ ?_ m m' r q σ α τ i v X hm hmm hrm hIndexBound hmn
    hi hσ hTauSpec hSigma hα0 hAlphaLeSigma hAlphaSome hMemAll hGood hValid hq hX
  intro F hF
  have e2 := h2 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))) F
    (hMonoDelta (hInvZPowAntitone (le_max_of_le_left (le_max_left _ _))) hF)
  have hThirdBound := h3 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))) F
    (hMonoDelta (hInvZPowAntitone (le_max_of_le_left (le_max_right _ _))) hF)
  have hFourthBound := h4 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (hMonoDelta (hInvZPowAntitone (le_max_of_le_right (le_max_left _ _))) hF)
  have hFifthBound := h5 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (hMonoDelta (hInvZPowAntitone (le_max_of_le_right (le_max_right _ _))) hF)
  linarith

end ZetaTheory.ZeroDensityData2

end
