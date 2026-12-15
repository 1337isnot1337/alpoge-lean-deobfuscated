/- Reading edition
Exchange step showing a two index transport quantity is bounded by the version with two
coordinates updated in opposite directions, plus an inverse power error.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.S.ScaleArithmeticAndSwapStep
public import P.Zeta.S.SwapStepWithGaloisKernels
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r₁ F → E.IsBoundedIncrementSequence m r₂ F' → E.disjointSupports (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AdmissibleModulus m (r₁ + r₂) Q →
      E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IsAdmissibleExtension E.w E.sc m (q z)) → E.jointlyNondegenerate X →
      E.gramPairing F F' t q X ≤
        E.gramPairing F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := transport_le_update_add_err hH κ k
  obtain ⟨c₂, h₂⟩ := shift_le_update_shift_add_err hH κ k
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X hcard hm1 hMoment hmn hr hF hF' hT hxy htx hScaledY hle hQ hS1 hS2 hSFour
    hCoordCondition5 hqz hLevelAux7 hIndexJ
  have hi : i < r₁ := by
    have h := (hle x).1
    rw [htx] at h
    exact h
  have hj : j < r₂ := by
    have h := (hle x).2
    rw [htx] at h
    exact h
  obtain ⟨τ, j₁, hj₁, hTauWitness⟩ := hF.2.1 i hi
  obtain ⟨τ', j₂, hj₂, hTauOtherWitness⟩ := hF'.2.1 j hj
  by_cases hk : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
  · exact h₁ E (withinBounds.mono (le_max_left _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF
      hF' hT hxy htx hScaledY hle hQ hS1 hS2 hSFour hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hTauWitness hTauOtherWitness hk
  · exact h₂ E (withinBounds.mono (le_max_right _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF
      hF' hT hxy htx hScaledY hle hQ hS1 hS2 hSFour hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hTauWitness hTauOtherWitness hk

end ZetaTheory.ZeroDensityData2

end
