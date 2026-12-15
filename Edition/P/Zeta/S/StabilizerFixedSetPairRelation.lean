/- Reading edition
Establishes a binary set relation between collections of filtrations fixed by the
stabilizers of two finite-valued maps whose pair is nondegenerate.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.PrimeCoordinates.I.IndependenceAndDeterminacy
public import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem fixedByStabilizer_pair_relation {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : SampleDomain → Γ} {T' : SampleDomain → Δ}
    (hT : Uniform2 (pair2 T T')) {A B : Set h.W.M.F} (hA : ∀ y ∈ A, Invariant2 T y) (hB : ∀ z ∈ B, Invariant2 T' z) :
    IsSeparatedSupport h A B := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := EquivariantIndependence.exists_injective_variable_code (WeightedDigitApproximation.indep_of_nondegenerate_pair hT)
  exact ⟨g, I, I', hd, fun y hy => ((hA y hy).smul g).supported_on_of_depends_on hI, fun z hz => ((hB z hz).smul g).supported_on_of_depends_on hI'⟩

end ZetaTheory.ImportedHeightTransferSite
