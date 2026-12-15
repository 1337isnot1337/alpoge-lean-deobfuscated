/- Reading edition
Constructs domain powers with a quadratic size bound and combines arithmetic, height and
auxiliary hypotheses to derive a further uniform statement.
-/

import P.SpecialPoints.A.AuxiliaryPolynomialReductionStatements
import P.SpecialPoints.F.FinitePowersOfPeriodDomains

set_option autoImplicit false
namespace PureShimuraBounds2.U
open PureShimura2

theorem scale2 : auxiliaryStatement2 := fun D j => by
  obtain ⟨E, e, h⟩ := PeriodDomainPowers.scale2 D j
  refine ⟨E, e, h, fun R ⟨b, s, a⟩ l => ?_⟩
  have r : R ≤ R * R := Nat.le_mul_self R
  have r' : (R : ℤ) ≤ (R * R : ℕ) := Nat.cast_le.2 r
  refine ⟨le_trans b r, ⟨?_, fun k l m => ?_⟩, fun k => ?_⟩
  · have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
    exact this.ge.trans (Nat.mul_le_mul l s.1)
  · rcases h.c e k l m with o | ⟨a, b, d, o⟩ <;> rw [o]
    exacts [Nat.cast_nonneg _, (s.2 a b d).trans r']
  · obtain ⟨P, p, q, t, u⟩ := a ((e.symm k.1).2, ())
    exact ⟨P, p, q.trans r, fun i => (t i).trans r', by rw [h.2.2]; exact u⟩
theorem combine_domain_arithmetic_inputs (ch : N.BoundedFrobeniusPrime) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) : ProductModelCompatibility :=
  fun _ _ _ _ C h => PeriodDomainPowers.combine_domain_arithmetic_inputs ch cn lv dvd_rfl base hPrimeCase dq three_pos C h

end PureShimuraBounds2.U
