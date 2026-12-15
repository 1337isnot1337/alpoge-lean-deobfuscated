/- Reading edition
Uses radical principal equations for the boundary zero loci to identify the vanishing
ideal on each standard projective line chart.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

theorem boundary_equations_of_radical : BoundaryEquationsOfRadical := by
  intro hz b
  obtain ⟨h, hpre, hMemRadical, hGerm3⟩ := hz b
  refine ⟨h, ?_, hGerm3⟩
  rw [boundaryIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine (congrArg PrimeSpectrum.vanishingIdeal hpre).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span]
  exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical (Ideal.span {h})).trans hMemRadical.radical

end ArithmeticCore.V.SchemeSetting2
