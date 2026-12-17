/- Reading edition
Shows that pairing a configuration against its coordinatewise ladder is at most the
pairing against the combined ladder plus a small inverse power correction.
Warning: `hExpEqPow2` carries two meanings here. One is a stability hypothesis.
The other is the upper ray bound. Neither is an exponential equality.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.T.TowerSplitEntropyComparison
public import P.Zeta.C.ComplementAdditionBusemannBound
public import P.Zeta.S.SplitAndComplementSumIdentity
public import P.Zeta.A.AugmentedTowerBusemannDrop
public import P.Zeta.C.CascadeQuotientEncodingEquivalence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_ladder_le_combined (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 F.profileTower) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 F.digitPartitionSum) := by
  intro k
  obtain ⟨cMul, c1, h1⟩ := DescentStepComparison.conditionalEntropy_le_error_bound hH (k + 2)
  obtain ⟨cAdd, c2, h2⟩ := DescentStepComparison.add hH (k + 2)
  obtain ⟨cUpper, cUpperAux, h3⟩ := DescentStepComparison.upperRay hH (k + 2)
  refine ⟨max cMul (max cAdd cUpper), max c1 (max c2 cUpperAux), ?_⟩
  intro E hE F hF
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hMonoDelta : ∀ {m r : ℕ} {a : GaloisWeightFamily L} {δ δ' : ℝ}, δ ≤ δ' → E.liftStable m r δ a → E.liftStable m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 hExpEqPow2 hXCondition hXPrimeCondition
    exact (h q q' X X' e1 e2 hExpEqPow2 hXCondition hXPrimeCondition).trans hδ
  have hInvZPowAntitone : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  obtain ⟨m, C, hC, hCf, hCEq⟩ := Local2.ModularCascade.QuotientEncoding.exists_complement_H_V_A F.X
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (hMonoDelta (hInvZPowAntitone (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (hMonoDelta (hInvZPowAntitone (le_max_of_le_right (le_max_left _ _))) hF) C hC hCf hCEq
  have hExpEqPow2 := h3 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (hMonoDelta (hInvZPowAntitone (le_max_of_le_right (le_max_right _ _))) hF)
  rw [DescentStepComparison.box_add_eq_of_mutual_determination F C hC hCf hCEq] at e2
  have hk : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.betaPos
    have e : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    have hBetaMulInvPowPos : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 3 * (E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹))
        = 3 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ZetaTheory.ZeroDensityData2

end
