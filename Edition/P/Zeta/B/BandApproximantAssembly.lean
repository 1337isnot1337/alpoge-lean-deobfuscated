/- Reading edition
Combines a positive path hypothesis, the derived sieve bound, scale window bounds and a
constant bound to establish band approximant existence, both globally and for each Galois
number field.
-/

module

public import P.ZeroEstimates.R.RiemannHypothesisFinalAssembly
public import P.ZeroEstimates.F.FieldCriterionFromMainHypotheses

@[expose] public section

noncomputable section

namespace ZetaTheory

theorem bandApproximant_exists : ZeroEstimates.BandApproximantExists :=
  ZeroEstimates.main_of_constant_bound (ZeroEstimates.scaleWindowBound_of_indicatorBound
    (ZeroEstimates.derived_main (ZeroEstimates.sieveBound_of_positivePath ZeroEstimates.positivePathHypothesis_holds)))

theorem bandApproximant_exists_field (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : ZeroEstimates.Field.Quantitative2.BandApproximantExists L :=
  ZeroEstimates.Field.Quantitative2.main_of_constant_bound (ZeroEstimates.Field.Quantitative2.scaleWindowBound_of_indicatorBound L
    (ZeroEstimates.Field.Quantitative2.derived_main
      (ZeroEstimates.Field.Quantitative2.sieveBound_of_positivePath (ZeroEstimates.Field.Quantitative2.positivePathHypothesis_holds L))))

end ZetaTheory
