/- Reading edition
Proves that any jointly nondegenerate finite residue family admits auxiliary low-digit and
high-digit residue families that remain jointly nondegenerate with the original family.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NondegenerateFiniteExtension

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DigitDecoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_disjoint_uniform_copy (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (hX : E.jointlyNondegenerate X) :
    ∃ (D : ∀ i, SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H : ∀ i, SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      Uniform2 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) := by
  obtain ⟨W, hW⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.exists_nondegenerate_pair_extension
    (Θ := (ι → ResidueVector E.w.D (E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r))) (fun ω i => X i ω) hX
  exact ⟨fun i ω => (W ω).1 i, fun i ω => (W ω).2 i, hW⟩

end ZetaTheory.ZeroDensityData2.DigitDecoupling

end
