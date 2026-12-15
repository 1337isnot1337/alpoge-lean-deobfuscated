/- Reading edition
Proves the generator twist step from ground relations and a local ring, using the closure
toolkit to extract auxiliary functions and valuations satisfying a unit lower bound.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem generator_twist_step_holds : GeneratorTwistStep := by
  intro hLift K L Ω F _ _ _ _ _ _ t ht X b S M hP β n q
  have cl := hLift.saturated_of_lift_base
  obtain ⟨f2, v1, v2, hFSpec⟩ := K.coneGenerators L Ω F t ht X b S M hP β
  have go := fun h => (K.jetData L Ω F t ht X b S M hP β h).2
  generalize M.gen X β = g at *
  have hGNeZero : g ≠ 0 := fun h => by simp [h, GaussianRayAgreement.differentialNorm] at v1
  have e : ∀ i, q * g ^ n = q / X.D (M.z i) ^ n * (g / X.D (M.z i) ^ (-1 : ℤ)) ^ n := fun i => by
    have := zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have hValMulPow : ∀ i, M.differentialNorm X (-1) i g = 1 → M.v i (q * g ^ n) = M.differentialNorm X n i q := fun i h => by
    rw [e i, map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one, GaussianRayAgreement.differentialNorm]
  have s0 := ((K.skel L S).2.2.1 β).1
  have u0 := div_ne_zero (show M.reduceQuotientByDerivPow X (-1) g β.1 ≠ 0 from (hP.toIsReductionModel.val_eq_one_iff_reduce_ne_zero v1.le).1 v1) s0
  refine ⟨hValMulPow _ v1, hValMulPow _ v2, fun q0 x hx => ?_, _, zpow_ne_zero n u0, ?_, fun h => ?_, fun h => ?_⟩
  · rw [cl.existence3 _ _ _ _ _ q0 (zpow_ne_zero _ hGNeZero), x.order_zpow2 cl.existence3 hGNeZero, f2 x hx]
  · rw [β.2.order_zpow2 cl.existence3 u0, hFSpec, mul_zero]
  · rw [β.2.val_zpow cl u0 hFSpec, β.2.val_eq_measure cl.existence3 cl.dualSpan cl.valZero cl.valMul (c := 1) (by simpa using go h),
      one_zpow]
  · rw [e β.1, hP.addLe _ _ _ h (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]), hP.toIsReductionModel.red_zpow v1,
      mul_assoc, ← mul_zpow, mul_div_cancel₀ _ s0]
    rfl

end ArithmeticCore.ValuedFunctionFields.Statements3
