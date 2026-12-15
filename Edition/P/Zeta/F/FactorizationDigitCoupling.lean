/- Reading edition
Constructs factorization data for a nondegenerate modular tuple below the top modulus so
that its digits match the given tuple outside probability bounded by the coordinate count
times the relative modulus gap.
-/

module

public import P.Zeta.M.ModularCascadeMainProperties
public import P.Zeta.M.ModularVectorCouplingsAndTranslations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FactorizationCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_digit_coupling_with_error_bound (S : ScaleConditions) {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (hq : q ≤ S.Ω)
    (X : SampleDomain → ResidueVector D q) (hX : Uniform2 X) :
    ∃ Lt : Construction3 S D, prob (fun o => ∃ j, (Lt.baseCoord7 o j).val ≠ (X o j).val) ≤
      Fintype.card D * ((S.Ω : ℝ) - q) / S.Ω := by
  obtain ⟨Θ, _, W, f, hWSpec, hf, hpr⟩ := ZetaTheory.RealizationSystem.exists_larger_modulus_coupling hq X hX
  obtain ⟨indepFamily, hENondeg, hEIndep⟩ := exists_nondegenerate_indep
    (ResidueVector D S.totalVGram × ((j : Fin S.r) → ResidueVector D (S.N (j + 1))) × (Fin S.r → ResidueVector D S.sizeBound3)) (Loc.pair2 hWSpec.1 hWSpec.2.1)
  have hI : Indep (fun o => f (X o) (W o)) indepFamily :=
    hEIndep.symm.mono (fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h
      rw [h.1, h.2]) (Locality.factors_through_self indepFamily)
  exact ⟨⟨fun o => f (X o) (W o), fun o => (indepFamily o).1, fun o => (indepFamily o).2.1, fun o => (indepFamily o).2.2,
    nondegenerate_pair_iff.mpr ⟨hf, hENondeg, hI⟩⟩, hpr⟩

end ZetaTheory.ZeroDensityData2.FactorizationCoupling

end
