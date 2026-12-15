/- Reading edition
Combines unbounded limit data, an auxiliary hypothesis and a weighted explicit bound to
prove the layered correlation bound for the Frobenius share of a Galois number field.
-/

module

public import P.Zeta.F.FieldEstimateTransfer
public import P.Zeta.L.LayeredCorrelationAssembly
public import P.Zeta.B.BandApproximantAssembly

@[expose] public section

noncomputable section

namespace ZetaTheory

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem layeredCorrelation_of_unbounded (hw : ZeroEstimates.Field.Quantitative2.HasUnboundedLimitData L) (hq : profileFamilyStatement) (hl : primeCorrelationStatement L) :
    layeredCorrelationBound (ZeroEstimates.frobeniusShare L) :=
  layeredCorrelation_of_inputs L hw (bandApproximant_exists_field L) (field_estimate_of_base L hq (bandApproximant_exists_field L)) hl

end ZetaTheory
