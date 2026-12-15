/- Reading edition
Proves that each shifted base variable in a copy frame remains jointly nondegenerate
together with the full family of auxiliary copy variables.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_shifted_with_copies {E : ZeroDensityData2 L} (F : E.CopyFrame) (j : Fin F.M) :
    Uniform2 fun ω => (reindex2 F j ω, fun k => F.coords3 k ω) := by
  exact Uniform2.pair_add_function_of_snd F.exists_uniform_multiplier_of_lifts fun xs : Fin F.M → ResidueVector E.w.D F.q₁ => fun d => (((xs j d).val : ℕ) : ZMod F.q)

end ZetaTheory.ZeroDensityData2.CopyFrameShift

end
