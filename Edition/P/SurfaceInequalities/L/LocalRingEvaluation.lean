/- Reading edition
Defines the subalgebra of elements regular at a place and the evaluation homomorphism to
the algebraic closure, using them to prove the Newton-type relation at points.
-/

import P.SurfaceInequalities.F.FrameReductionStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

namespace LocalRingEvaluation

variable {K : Type} [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (hC : FunctionFieldInputs) (Q : Place5 Qbar K)

def regularAtSubalgebra2 : Subalgebra Qbar K where
  carrier := {a | Q.OrderAtLeast3 0 a}
  mul_mem' ha hb := by simpa using Q.bounded_mul67 hC.existence3 ha hb
  add_mem' ha hb := hC.dualSpan Qbar K Q 0 _ _ ha hb
  algebraMap_mem' c := Q.ordGe_zero_algebraMap hC.valZero c

def hom : regularAtSubalgebra2 hC Q →ₐ[Qbar] Qbar where
  toFun a := Q.val a
  map_one' := by simpa using Q.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 1
  map_mul' a b := Q.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul a.2 b.2
  map_zero' := by simpa using Q.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 0
  map_add' a b := Q.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul a.2 b.2
  commutes' c := Q.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul c

end LocalRingEvaluation

open IntermediateField in
theorem point_newton_relation_holds : PointNewtonRelationReduction := by
  intro hC T hN K _ _ _ X s b hb w φ hφ Q hQ hn
  obtain ⟨ht, hf, -⟩ := T.exists_order_set_card_eq_finrank Qbar K X s b hb
  have hK : X.K Q = 0 := by_contra fun h => hn (hb.ramificationIndex Q hQ h)
  have h0 : Q.OrderAtLeast3 0 φ := by simpa [hK] using (hC.spaceMono Qbar K _ φ).1 hφ Q
  refine ⟨h0, ?_⟩
  have : CharZero Qbar⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap Qbar _).injective
  obtain ⟨e, e0, e1, e2⟩ := hN Qbar⟮X.x⟯ K (φ * exists_conjugating X b ^ w)
  have t := fun i => (T.isolation Qbar K X s b hb w φ hφ i).1
  simp only [TracePolyRepresents] at t
  have c : ∀ q : Qbar[X], algebraMap Qbar⟮X.x⟯ K (aeval (AdjoinSimple.gen Qbar X.x) q) = aeval X.x q := fun q => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have inj : ∀ q q' : Qbar[X], aeval (AdjoinSimple.gen Qbar X.x) q = aeval (AdjoinSimple.gen Qbar X.x) q' → q = q' :=
    fun q q' h => transcendental_iff_injective.1 ht (by rw [← c, ← c, h])
  have ex : ∀ j, e j ∈ (aeval (AdjoinSimple.gen Qbar X.x) : Qbar[X] →ₐ[Qbar] _).range := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · exact e0 ▸ one_mem _
      have : e j = (j : Qbar)⁻¹ • (j * e j) := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul Qbar, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hj.ne'),
          one_smul]
      rw [this, e1]
      exact Subalgebra.smul_mem _ (neg_mem (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) ⟨_, t _⟩)) _
  simp only [AlgHom.mem_range] at ex
  choose p hp using ex
  refine ⟨fun j => (p j).eval (Q.val X.x), ?_, fun j => ?_, ?_⟩
  · simp [inj (p 0) 1 (by rw [hp, e0, map_one])]
  · simpa [eval_finset_sum] using congrArg (eval (Q.val X.x)) (inj (j * p j)
      (-∑ i ∈ Finset.range j, p i * translateWitt X ((φ * exists_conjugating X b ^ w) ^ (j - i))) (by
        simp only [map_mul, map_neg, map_sum, map_natCast, hp, t, e1]))
  · let x : LocalRingEvaluation.regularAtSubalgebra2 hC Q := ⟨X.x, hQ⟩
    let y : LocalRingEvaluation.regularAtSubalgebra2 hC Q := ⟨φ, h0⟩
    have : ∑ j ∈ Finset.range (indexWeight X + 1), aeval x (p j) * (y * (∏ i, (x - algebraMap Qbar _ (b i))) ^ w) ^
        (indexWeight X - j) = 0 := by
      refine Subtype.ext (Eq.trans ?_ e2)
      change (LocalRingEvaluation.regularAtSubalgebra2 hC Q).val _ = _
      simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, ← hp,
        Algebra.smul_def, c]
      rfl
    have := congrArg (LocalRingEvaluation.hom hC Q) this
    simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, map_zero,
      coe_aeval_eq_eval] at this
    exact this

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
