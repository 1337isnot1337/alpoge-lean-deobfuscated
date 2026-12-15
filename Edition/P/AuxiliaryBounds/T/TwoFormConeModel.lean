/- Reading edition
For a nondegenerate pair of linear forms mod p, builds a cone model sharing the base
measure whose values on admissible directions are weighted supports of combinations.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportSystemLinearity
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Bundle2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace Admissibility

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportData W)

theorem exists_bundle_of_pair {e f : SampleDomain → ZMod p} (he : Uniform2 (pair2 e f)) :
    ∃ B : TransportedFamily p W.M, B.m = D.m ∧ ∀ γ (d : CoordSpace p), isAdmissibleWeight p γ → d ≠ 0 → supportBelow p 2 d →
      B.F γ d = D.digitCone γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → SampleDomain → ZMod p) α ω := by
  have hE : Uniform2 fun ω α => (![e, f] : Fin 2 → SampleDomain → ZMod p) α ω := nondegenerate_fin_two_iff_pair.2 he
  obtain ⟨representingBlock, hRepresents⟩ := Uniform2.exists_signed_digit_expansion2 hE
  obtain ⟨B, hm, hF, -⟩ := D.exists_transported_family_of_signed_digits hE hRepresents
  exact ⟨B, hm, hF⟩

end ZeroEstimates.Cone.Bundle2
