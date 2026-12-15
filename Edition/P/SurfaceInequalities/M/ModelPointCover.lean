/- Reading edition
Derives a conditional covering property by obtaining model points from the local cover
construction and combining them with the saturation fact of the input.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem model_point_cover : DerivativeOrderStep := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β a h
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hLoc := T.loc.cover2 L Ω F t₀ hB X b
  obtain ⟨u, u0, u1, -, hUProp⟩ := (T.point_bound_inputs.form.realize L Ω F t₀ hB X b S M hM β 1 (X.D a)).2.2.2
  have e := hUProp (by
    rw [GaussianRayAgreement.differentialNorm, zpow_one]
    exact ((hLoc.1 _ _ (hLoc.2 S M.toReductionData5 hM.toIsReductionModel _).1).2 a).trans h.2.1)
  rw [zpow_one, zpow_one, mul_comm, T.loc.rank4 L Ω F t₀ hB X b S M hM _ a h.2.1] at e
  obtain ⟨hGZero, g1⟩ := (T.loc.skel L S).2.2.1 β
  rw [(T.loc.skel L S).2.1] at g1
  rw [e]
  refine ⟨fun h1 => ?_, fun hn h1 => ?_⟩
  · have d0 : (S.X β.1).D (M.red β.1 a) ≠ 0 :=
      (S.X β.1).derivation_ne_zero_of_order_one3 hC.valZero hC.valMul2 hC.valInv β.2 h1
    refine ⟨mul_ne_zero (mul_ne_zero d0 hGZero) u0, ?_⟩
    rw [hC.existence3 _ _ _ _ _ (mul_ne_zero d0 hGZero) u0, hC.existence3 _ _ _ _ _ d0 hGZero, u1, g1, hC.valSub2 _ _ _ _ _ h1]
    split_ifs <;> simp
  · obtain ⟨-, -, -, -, c1, c2, -, -, hFormBound, -⟩ := T.point_bound_inputs.concentrationData L _ (S.X β.1) β.2 _ (β.2.order_uniformizer hC.valNeZero)
    have := (hFormBound 1 1 ((S.X β.1).D (M.red β.1 a))).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2, (c1 2 _).mp h1 _ (by omega), mul_zero])
    rw [if_pos hn] at g1
    exact β.2.bounded_mono232 (by omega) (β.2.bounded_mul67 hC.existence3 (β.2.bounded_mul67 hC.existence3 this (.inr g1.ge)) (.inr u1.ge))

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
