/- Reading edition
Constructs a jointly nondegenerate residue family with prescribed replacement moduli whose
modular reductions match those of a given family outside a small exception probability at
every index.
-/

module

public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.R.RandomizedModulusTransfer
public import P.Zeta.S.SimultaneousNondegenerateExtensions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FamilyModulusChange
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_family_modulus_coupling : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)), (∀ z, E.AdmissibleModulus m r (q z)) →
      (∀ z, E.AdmissibleModulus m r (q' z)) → E.jointlyNondegenerate X →
      ∃ X' : ∀ z, SampleDomain → ResidueVector E.w.D (q' z), E.jointlyNondegenerate X' ∧
        ∀ z, prob (fun o => E.upper_companion r (X z) o ≠ E.upper_companion r (X' z) o) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := ModulusTransfer4.exists_map_with_small_reduction_error (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι _ _ m r q q' _ _ X hS hS' hX
  choose Θ hThetaDiv hNLeTheta2 f hf using fun z => hc E hE m r (q z) (q' z) (hS z) (hS' z)
  letI : ∀ z, Fintype (Θ z) := hThetaDiv
  haveI : ∀ z, Nonempty (Θ z) := hNLeTheta2
  obtain ⟨W, hW, hout⟩ := FamilyExtensions.exists_nondegenerate_family_extension Θ f (fun z => (hf z).1) X hX
  refine ⟨fun z o => f z (X z o) (W z o), hout, fun z => (hf z).2 (X z) (W z) ?_⟩
  exact (nondegenerate_family_iff.mp hW).1 z

end ZetaTheory.ZeroDensityData2.FamilyModulusChange

end
