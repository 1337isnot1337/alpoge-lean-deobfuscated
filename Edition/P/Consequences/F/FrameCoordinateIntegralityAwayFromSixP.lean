/- Reading edition
Shows that nonzero torsion vectors give frame coordinates of valuation at most one
wherever 6p is a unit and the embedded j-invariant is integral.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient
public import P.Consequences.C.CMFrobeniusConjugacyModP

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem valuation_frame_xi_le_one (f : Frame W p L) (w : HeightOneSpectrum (𝓞 L))
    (hw : projectiveVanishingOrder w (6 * p : L) = 0) (a : F →+* L) (hValAux3 : 0 ≤ projectiveVanishingOrder w (a (jInv2 W))) (k : Fin 3)
    {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) : w.valuation L (f.ξ a k v) ≤ 1 := by
  have hj : w.valuation L (a (jInv2 W)) ≤ 1 := by
    unfold projectiveVanishingOrder at hValAux3
    by_cases h0 : w.valuation L (a (jInv2 W)) = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at hValAux3
      exact hValAux3
  exact frickeValue_integral f.root hw (f.invariant a) hj (f.compat12 a) k hWitness

end ArithmeticResults.DegreeTheory
