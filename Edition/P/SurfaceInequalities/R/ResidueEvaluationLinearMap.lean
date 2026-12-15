/- Reading edition
Defines the linear map sending sections of a divisor space to their residues at finitely
many places, proves order shift and point counting lemmas, and derives the residue
evaluation input.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace residue_evaluation_input

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs)

def residueEval4 (E : Divisor2 Ω F) (Z : Finset (Place5 Ω F)) : riemannRochSpace2 Ω E →ₗ[Ω] Z → Ω where
  toFun a P := P.1.val ((a : F) * P.1.uniformizer5 ^ E P.1)
  map_add' a b := funext fun P => by
    simp only [Submodule.coe_add, add_mul, Pi.add_apply]
    exact P.1.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (order_nonneg_of_mem hC a.2 P.1)
      (order_nonneg_of_mem hC b.2 P.1)
  map_smul' c a := funext fun P => by
    simp only [Submodule.coe_smul, Algebra.smul_def, mul_assoc, RingHom.id_apply, Pi.smul_apply]
    rw [P.1.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (P.1.ordGe_zero_algebraMap hC.valZero c)
      (order_nonneg_of_mem hC a.2 P.1), P.1.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]
    simp

include hC in
theorem order_mul_uniformizer_zpow (P : Place5 Ω F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    P.order3 (a * P.uniformizer5 ^ n) = P.order3 a + n := by
  rw [hC.existence3 Ω F P a _ ha (zpow_ne_zero n (P.uniformizer_ne_zero4 hC.valNeZero)),
    P.order_zpow2 hC.existence3 (P.uniformizer_ne_zero4 hC.valNeZero), P.order_uniformizer hC.valNeZero, mul_one]

include hC in
theorem orderAtLeast_mul_uniformizer_pow (P : Place5 Ω F) (a : F) (n : ℤ) :
    P.OrderAtLeast3 1 (a * P.uniformizer5 ^ n) ↔ P.OrderAtLeast3 (-(n - 1)) a := by
  by_cases ha : a = 0
  · simp [ha, Place5.OrderAtLeast3]
  have h0 : a * P.uniformizer5 ^ n ≠ 0 :=
    mul_ne_zero ha (zpow_ne_zero n (P.uniformizer_ne_zero4 hC.valNeZero))
  rw [P.upperTail_iff_of_ne_zero h0, P.upperTail_iff_of_ne_zero ha, order_mul_uniformizer_zpow hC P ha]
  omega

omit [IsCurveFunctionField Ω F] in
theorem sum_single_apply3 (Z : Finset (Place5 Ω F)) (Q : Place5 Ω F) :
    (∑ P ∈ Z, Finsupp.single P 1 : Divisor2 Ω F) Q = if Q ∈ Z then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end residue_evaluation_input

theorem residue_evaluation_input : BlockSumReduction := by
  intro hB Ω F _ _ _ _ E Z
  have hC := hB.1
  have := hC.finiteDim Ω F E
  obtain ⟨ev, hEvExt⟩ := LinearMap.exists_extend (residue_evaluation_input.residueEval4 hC E Z)
  have hEvFormula : ∀ a ∈ riemannRochSpace2 Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.uniformizer5 ^ E P) :=
    fun a ha P => by
    have := congrArg (fun g => g ⟨a, ha⟩ P) hEvExt
    simpa [residue_evaluation_input.residueEval4] using this
  set D : Divisor2 Ω F := ∑ P ∈ Z, Finsupp.single P 1 with hD
  have hIndexSub : (E - D).indexWeight = E.indexWeight - Z.card := by rw [Divisor2.degree_sub, hD, indexWeight_sum_single_eq_card]
  have hInterKer : riemannRochSpace2 Ω E ⊓ LinearMap.ker ev = riemannRochSpace2 Ω (E - D) := by
    ext a
    constructor
    · rintro ⟨hAMem2, hk⟩
      have hk : ev a = 0 := hk
      have hAMem2 : a ∈ riemannRochSpace2 Ω E := hAMem2
      rw [hC.spaceMono Ω F] at hAMem2 ⊢
      intro Q
      rw [Finsupp.sub_apply, hD, residue_evaluation_input.sum_single_apply3]
      by_cases hQ : Q ∈ Z
      · rw [if_pos hQ, ← residue_evaluation_input.orderAtLeast_mul_uniformizer_pow hC]
        have h0 : Q.val (a * Q.uniformizer5 ^ E Q) = 0 := by
          have := congrFun hk ⟨Q, hQ⟩
          rwa [hEvFormula a ((hC.spaceMono Ω F E a).mpr hAMem2)] at this
        have := Q.sub_val_upperTail hC.valMul (order_nonneg_of_mem hC ((hC.spaceMono Ω F E a).mpr hAMem2) Q)
        rwa [h0, map_zero, sub_zero] at this
      · rw [if_neg hQ, sub_zero]
        exact hAMem2 Q
    · intro ha
      have hAMem2 : a ∈ riemannRochSpace2 Ω E := by
        rw [hC.spaceMono Ω F] at ha ⊢
        intro Q
        refine Q.bounded_mono232 ?_ (ha Q)
        rw [Finsupp.sub_apply, hD, residue_evaluation_input.sum_single_apply3]
        split_ifs <;> omega
      refine ⟨hAMem2, ?_⟩
      show ev a = 0
      funext P
      rw [hEvFormula a hAMem2 P, Pi.zero_apply]
      apply P.1.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
      rw [map_zero, sub_zero, residue_evaluation_input.orderAtLeast_mul_uniformizer_pow hC]
      have := (hC.spaceMono Ω F _ a).mp ha P.1
      rwa [Finsupp.sub_apply, hD, residue_evaluation_input.sum_single_apply3, if_pos P.2] at this
  refine ⟨ev, hEvFormula, hInterKer, fun h => ?_, hIndexSub⟩
  have := hC.finiteDim Ω F (E - D)
  have hE := hC.weightData Ω F E (by omega)
  have hDim := hC.weightData Ω F (E - D) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (riemannRochSpace2 Ω E))
  rw [LinearMap.range_domRestrict] at hrn
  have hk : Module.finrank Ω (LinearMap.ker (ev.domRestrict (riemannRochSpace2 Ω E))) =
      Module.finrank Ω (riemannRochSpace2 Ω (E - D)) := by
    rw [← Submodule.finrank_map_subtype_eq, ← hInterKer, ← Submodule.map_comap_subtype]
    rfl
  rw [hk] at hrn
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
