/- Reading edition
Establishes that adding the complementary box sum to the split profile tower lowers the
Busemann value by at most an inverse-power error under band-approximant, stability,
nondegeneracy, and mutual determination hypotheses.
-/

module
public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.C.ComplementGramLowerBound
public import P.Zeta.S.SplitPlusGramBusemannLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem add (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      ∀ {m : ℕ} (C : SampleDomain → Fin m), Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      determinedBy C (fun ω => (F.X.V ω, F.X.A ω)) →
      determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.nu2 (splitProfileTower F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 (splitProfileTower F ⊞₂ complementTowerSum F C)) := by
  intro k
  obtain ⟨firstThreshold, c1, h1⟩ := AdjointBounds.gram_B_complement_ge_neg_err hH (k + 1)
  obtain ⟨secondThreshold, c2, h2⟩ := AdjointBounds.busemann_split_add_gram_complement_le hH (k + 1)
  refine ⟨max firstThreshold secondThreshold, max c1 c2, ?_⟩
  intro E hE F hF m C hC hCf hCg
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hMonoDelta : ∀ {m r : ℕ} {a : GaloisWeightFamily L} {δ δ' : ℝ}, δ ≤ δ' → E.liftStable m r δ a → E.liftStable m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 hPairCondition hXCondition hXPrimeCondition
    exact (h q q' X X' e1 e2 hPairCondition hXCondition hXPrimeCondition).trans hδ
  have hInvZPowAntitone : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (hMonoDelta (hInvZPowAntitone (le_max_left _ _)) hF) C hC hCf hCg
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (hMonoDelta (hInvZPowAntitone (le_max_right _ _)) hF) C hC hCf hCg
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.betaPos
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have hBetaMulInvPowPos : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ZetaTheory.ZeroDensityData2.DescentStepComparison

end
