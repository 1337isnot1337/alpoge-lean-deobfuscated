/- Reading edition
For a zero-one matrix with determinant one, under size and divisibility hypotheses and an
input uniformity statement, proves a uniformity conclusion for the approximate and cast
families. It also bounds the probability that the integer lift combination disagrees, by
τ / 8, and bounds the logarithm of the state count by T². No lifted families are produced.
The names hX, hD, and hqX assert facts about X, D, and a q that their statements do not
contain. They are divisibility bounds on the copy count and multiplicity, and a size
bound on the copy count.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.L.LiftedMatrixPairNondegeneracy
public import P.Zeta.I.IntegerLiftMatrixCarryBounds
public import P.Zeta.P.ProductLogCardinalityBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace UnimodularLift

theorem lift_combination_and_card_bound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (copyCount multiplicity : ι → ℕ) [∀ i, NeZero (copyCount i)]
      [∀ i, NeZero (multiplicity i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity i))
      (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ copyCount i) → (∀ i, E.P ^ r ∣ multiplicity i) → (∀ i, multiplicity i * E.Υ ≤ copyCount i) → (∀ i, copyCount i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      Uniform2 (pair2 (fun ω i => Moduli.hGApprox E G r D H i ω) (fun ω i => Moduli.subCastVal (X i) (D i) ω)) ∧
      (∀ i, prob (fun o => E.w.galoisIntegerLift 1 (Moduli.shiftByMatrix E G (Moduli.hGApprox E G r D H)
          (fun l => Moduli.subCastVal (X l) (D l)) i) o ≠
          1 * E.w.galoisIntegerLift 1 (Moduli.hGApprox E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * lift2 (E.w.right_independent_of_basis_change 1) (Moduli.subCastVal (X l) (D l) o)) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i, ResidueVector E.w.D (copyCount i))) ≤ E.sc.T ^ 2 := by
  intro κ
  obtain ⟨c₁, h₁⟩ := MatrixLiftCarryBounds.matrix_lift_disagreement_le (L := L) κ
  obtain ⟨c₂, h₂⟩ := ProductCardBound.log_card_pi_le_tolerance_sq (L := L) κ
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ r G copyCount multiplicity _ _ X D H hι hr hG hDetEqOne hX hD hMultiplicityLeCopy hqX hU
  exact ⟨LiftedPairNondegeneracy.nondegenerate_lifted_difference_pair E r G copyCount multiplicity X D H hr hDetEqOne hD hU,
    h₁ E (hE.mono (le_max_left _ _)) r G copyCount multiplicity X D H hι hr hG hDetEqOne hX hD hMultiplicityLeCopy hqX hU,
    h₂ E (hE.mono (le_max_right _ _)) copyCount hι hqX⟩

end UnimodularLift

end ZetaTheory.ZeroDensityData2

end
