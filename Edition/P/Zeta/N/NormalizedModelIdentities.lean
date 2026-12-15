/- Reading edition
States that, for sufficiently large x, a refined setup satisfies local cover conditions,
shifted-sum bounds, height approximation at the special prime, and size bounds on
cardinalities and entropy budget.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.R.RealizationFlatnessCondition
public import P.Zeta.O.OrbitSumUpperBoundsForRealization
public import P.Zeta.B.BandConstantProfilesAndShiftChains
public import P.Zeta.A.AdmissibleExtensionRegimeBounds
public import P.Zeta.R.RealizationModulusAndHeightBounds
public import P.Zeta.R.RealizationIndexClosingBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.normalized_model_identities :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      (∀ p : R.supp, ∀ b : Fin Support2.I,
        (R.L' p).AdmissibleSplitting Support2.a₀ (fun k : {k : R.ComponentIndex2 // R.pieceBlock k = b} => R.S k.1) Support2.sc.n ⌈Support2.x ^ (a + 3)⌉₊) ∧
      (∀ (p : R.supp) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).index7 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
          R.S k ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (Support2.exponentBound : ℝ) / 2) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).index7 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
          R.S k ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ Support2.sc.n) ∧
      (∀ k, ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k))) ∧
      IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound Support2.q ∧ IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound R.q' ∧
      (∀ p : R.supp, (R.L' p).IsAdmissibleModulus3 Support2.exponentBound Support2.exponentBound Support2.q ∧ (R.L' p).AdmissibleModulus Support2.exponentBound (Support2.exponentBound / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((Support2.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.attachedSuppAtQ, (R.L' p).IsAdmissibleModulus3 Support2.sc.n R.r' Support2.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).AdmissibleModulus Support2.exponentBound Support2.sc.n R.q') ∧
      (Fintype.card Support2.w.D : ℝ) * R.q' ≤ R.sc'.τ * Support2.q / 32 ∧
      (Fintype.card R.ComponentIndex2 : ℝ) ≤ R.Z ∧ R.entropyBudget2 ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := RegimeChecks.flat (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := RegimeChecks.shifted_orbit_sum_le_eventually (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := RegimeChecks.pairModel_property (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := RegimeChecks.scaleFilter (L := L) β₀ A a K₀ Q cH
  obtain ⟨cFive, h₅⟩ := RegimeChecks.eventually_admissible_moduli (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := RegimeChecks.eventually_card_and_size_le (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max cFive c₆)))), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc₁, hc₂, hc₃, hc₄, hCFive, hCSix⟩ := hc
  obtain ⟨x₁, g₁⟩ := h₁ bound5 hc₁ windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, g₂⟩ := h₂ bound5 hc₂ windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, g₃⟩ := h₃ bound5 hc₃ windowProfileFamily2 upperExponent c B
  obtain ⟨x₄, g₄⟩ := h₄ bound5 hc₄ windowProfileFamily2 upperExponent c B
  obtain ⟨x₅, hXFive2⟩ := h₅ bound5 hCFive windowProfileFamily2 upperExponent c B
  obtain ⟨x₆, hXSix2⟩ := h₆ bound5 hCSix windowProfileFamily2 upperExponent c B
  refine ⟨max x₁ (max x₂ (max x₃ (max x₄ (max x₅ x₆)))), fun Support2 R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx₁, hx₂, hx₃, hXFour, hXFive, hXSix⟩ := hx
  have f := g₁ Support2 R hx₁
  obtain ⟨o₁, o₂⟩ := g₂ Support2 R hx₂
  have t := g₃ Support2 R hx₃
  obtain ⟨a₁, a₂, a₃⟩ := g₄ Support2 R hXFour
  obtain ⟨s₁, s₂, s₃⟩ := hXFive2 Support2 R hXFive
  obtain ⟨k₁, k₂⟩ := hXSix2 Support2 R hXSix
  exact ⟨f, o₁, o₂, t, a₁, a₂, s₁, s₂, s₃, a₃, k₁, k₂⟩

end ZetaTheory
