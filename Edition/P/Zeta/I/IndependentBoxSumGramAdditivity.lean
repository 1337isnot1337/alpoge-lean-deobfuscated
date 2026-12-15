/- Reading edition
Shows that for independent stabilizer-fixed elements in the fixed polar, binary box
summation interchanges across pairs and the Gram pairing splits additively across the two
independent components.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
import P.ZeroEstimates.I.IndependentBoxSumPythagoreanIdentities
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PairedSumDecoupling

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem fixed_box_of_eqv (w : Quantitative2.Setup2 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : SampleDomain → Γ} {T' : SampleDomain → Δ}
    (hT : Uniform2 (pair2 T T')) {x x' u u' : w.W.M.F} (hx : Invariant2 T x) (hx' : Invariant2 T x') (hu : Invariant2 T' u)
    (hu' : Invariant2 T' u') (hXFixedPolar : InFixedPolar x) (hXPrime2 : InFixedPolar x') (hUFixedPolar : InFixedPolar u) (huPrime2 : InFixedPolar u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ pairing2 (x ⊞₂ u) (x' ⊞₂ u') = pairing2 x x' + pairing2 u u' := by
  haveI := w.toExt.isDense
  have hI := WeightedDigitApproximation.indep_of_nondegenerate_pair hT
  have hxx' : InFixedPolar (x ⊞₂ x') :=
    ((ZeroEstimates.Field.Quantitative2.LocalExpansion2.fixed_polar_set_tangent_realization w.toLocalExpansionData T).box x ⟨hx, hXFixedPolar⟩ x' ⟨hx', hXPrime2⟩).2
  obtain ⟨-, hip, hSpec⟩ := indep_product_formulas (W := w.W) hI hXFixedPolar hXPrime2 hxx' hx hx' hu hu'
  exact ⟨hSpec, hip⟩

end ZetaTheory.PairedSumDecoupling

end
