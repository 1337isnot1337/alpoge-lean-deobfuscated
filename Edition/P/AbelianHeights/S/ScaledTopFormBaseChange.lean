/- Reading edition
Shows that scaling a top-form model by a nonzero constant scales its coefficient
accordingly and that the base-changed top form scales by the image of that constant.
-/

module
public import P.AbelianHeights.H.HeightAndThetaIdealStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private lemma smul_coeff_eq {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    (m : ImportedTopFormModel L K g) (c : L) (hc : c ≠ 0) :
    ((m.smul c hc).coeff : K) = algebraMap L K c * (m.coeff : K) := by
  show ((algebraMap L m.ring c * m.coeff : m.ring) : K) = _
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]

theorem form_smul_base_change : formInSmul := by
  intro g L K _ _ _ _ m c hc L' K' _ _ _ _ _ _
  show algebraMap K K' ((m.smul c hc).coeff : K) • exteriorPower.ιMulti K' g
      (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K))) = _
  rw [smul_coeff_eq, map_mul, ← IsScalarTower.algebraMap_apply, mul_smul]
  rfl

end ArithmeticCore.AbelianHeights2
