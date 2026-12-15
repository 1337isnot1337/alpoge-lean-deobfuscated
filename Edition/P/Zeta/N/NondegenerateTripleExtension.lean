/- Reading edition
Shows that whenever a pair of box-valued random coordinates is nondegenerate, one can
choose a third box-valued coordinate of any positive modulus so that the resulting triple
stays nondegenerate.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem remove_basic_tensor {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q₂ Q smallModulus : ℕ} [NeZero Q₂] [NeZero Q] [NeZero smallModulus]
    (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus)
    (hU : Uniform2 fun o => (B' o, Z o)) :
    ∃ A : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂, Uniform2 fun o => (A o, (B' o, Z o)) := by
  obtain ⟨E, hE, hI⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂) hU.1
  exact ⟨E, nondegenerate_pair_iff.2 ⟨hE, hU, hI⟩⟩

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
