/- Reading edition
Identifies membership in the valuation ring of a height-one prime with having finite-place
absolute value at most one.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem finite_place_valuation_membership : FinitePlaceValuationMembership := by
  intro F _ _ l a
  rw [Valuation.mem_valuationSubring_iff, NumberField.FinitePlace.mk_apply,
    NumberField.FinitePlace.norm_embedding]
  simp [NumberField.HeightOneSpectrum.adicAbv, IsDedekindDomain.HeightOneSpectrum.adicAbv,
    IsDedekindDomain.HeightOneSpectrum.adicAbvDef,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

end ArithmeticCore.SmoothCurveData
