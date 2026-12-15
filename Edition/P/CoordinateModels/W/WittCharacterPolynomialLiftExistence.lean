/- Reading edition
Proves over an infinite field of characteristic p that a finitely supported algebra family
satisfying a Witt-index hypothesis and slot-degree vanishing bounds admits a lift for an
integer character polynomial.
-/

module
public import P.CoordinateModels.W.WittExponentialCharacterFactorization
public import P.CoordinateModels.W.WeightedCountsAndTruncatedDualRanks
import P.CoordinateModels.G.GradedFamiliesFromWittRepresentations

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_lift_int {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) {K : Type} [Field K] [CharP K p] [Infinite K]
    {E : Type} [Ring E] [Algebra K E] (D : ℕ) {t : WittMultiIndex (slotLengths dep) →₀ E} (ht : IsWittRepresentation p K t)
    (hCut3 : ∀ I (β : CoordIndex dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (integerCharacterPolynomial p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hUSpec, hVSpec⟩ := ht.exists_universal_realization
  obtain ⟨n, M, hb, hM, hMSpec⟩ := GradedFamilies.exists_val_eq_prod_wittCharacterSeries hc ht hCut3 hf hT hUSpec hVSpec
  obtain ⟨M', ν, g⟩ := hb.exists_refactorization hc
  exact ⟨_, _, GradedFamilies.lift_of_digit_factorization hc hb g hM hMSpec⟩
end AuxiliaryTheory.CoordinateModels.WittPolynomials
