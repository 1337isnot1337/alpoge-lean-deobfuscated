/- Reading edition
Proves that multiplicative Witt evaluations satisfying coordinatewise degree cutoffs admit
lifts for the integer character polynomials over an infinite field of characteristic p.
-/

module
public import P.CoordinateModels.W.WittCharacterBranchFactorization
public import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions
import P.CoordinateModels.P.PullbackFiltrationLiftConstruction

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_lift_int {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) {K : Type} [Field K] [CharP K p] [Infinite K] {E : Type} [Ring E]
    [Algebra K E] (D : ℕ) {t : WittMultiIndex (slotLengths dep) →₀ E} (ht : IsWittRepresentation p K t)
    (hEstimate : ∀ I (β : CoordIndex dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (integerCharacterPolynomial p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hLast⟩ := ht.exists_universal_realization
  obtain ⟨n, M, h, hM, hBound⟩ := GradedFamilies.exists_val_eq_prod_wittCharacterSeries hc ht hEstimate hf hT hcoeff hLast
  obtain ⟨M', ν, g⟩ := h.exists_refactorization hc
  exact ⟨_, _, GradedFamilies.lift_of_digit_factorization hc h g hM hBound⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials
