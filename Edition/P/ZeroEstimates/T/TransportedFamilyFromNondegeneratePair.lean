/- Reading edition
Constructs a transported family from a nondegenerate pair of mod-p maps preserving the
underlying measure and matching weighted support evaluations on all nonzero coordinate
vectors supported in the first two coordinates.
-/

module
public import P.PrimeCoordinates.W.WeightedSupportSystemProperties
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ConeBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace Admissibility

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)

theorem exists_bundle_of_pair {e f : SampleDomain → ZMod p} (he : Uniform2 (pair2 e f)) :
    ∃ B : TransportedFamily p W.M, B.m = D.m ∧ ∀ γ (d : CoordSpace p), isAdmissibleWeight p γ → d ≠ 0 → supportBelow p 2 d →
      B.F γ d = D.digitPartition γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → SampleDomain → ZMod p) α ω := by
  have hE : Uniform2 fun ω α => (![e, f] : Fin 2 → SampleDomain → ZMod p) α ω := nondegenerate_fin_two_iff_pair.2 he
  obtain ⟨representingBlock, hRepresents⟩ := Uniform2.exists_signed_digit_expansion2 hE
  obtain ⟨B, hm, hF, -⟩ := D.exists_model_for_coordinate_family hE hRepresents
  exact ⟨B, hm, hF⟩

end ZeroEstimates.Cone.ConeBounds2
