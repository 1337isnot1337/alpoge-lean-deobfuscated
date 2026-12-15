/- Reading edition
Establishes that every element of a characteristic-zero field satisfies a bounded
algebraic relation over any transcendence basis, and bundles this equivalence with the
generator characterization of transcendence bases.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
import P.Vojta.J.JacobianUnitCoordinateCover
import P.Arithmetic.P.PolynomialAndPresentationSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace TranscendenceBasisAlgSize

theorem exists_alg_of_size_of_transcendence_basis2 {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, AlgOfSize2 g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, hNotAlgebraic⟩
    exact hNotAlgebraic (ht.isAlgebraic.isAlgebraic _)
  have hNotIndependent : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hNotIndependent
  push Not at hNotIndependent
  obtain ⟨H, hH, hHAux⟩ := hNotIndependent
  obtain ⟨g, hg⟩ := EffectiveHeights.LogFormBoundedPresentation.exists_bounded3 H
  exact ⟨g, H, hHAux, hg, hH⟩

end TranscendenceBasisAlgSize

theorem transcendence_basis_alg_size : TranscendenceBasisAlgSize := fun K _ _ _ z =>
  ⟨fun _ ⟨hz, _, _, _, w, hw, hgen⟩ => V.SchemeSetting2.ChartHeightSupport.isTranscendenceBasis_of_algebraic_generators z w hz hw hgen,
    fun hz x => TranscendenceBasisAlgSize.exists_alg_of_size_of_transcendence_basis2 z hz x⟩

end ArithmeticCore.ProofSteps
