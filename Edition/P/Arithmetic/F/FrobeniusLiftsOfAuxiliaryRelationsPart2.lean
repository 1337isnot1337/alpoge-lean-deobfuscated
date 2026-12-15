/- Reading edition
Identifies Frobenius lifts of integer polynomials with powers of zeroth Witt coefficients
and uses their weights to place the seven lifted relations in the relation space.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatementsPart3

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

theorem frobenius_lift_map_int_cast (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (AuxVar2 r) ℤ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (Int.castRingHom K) f) =
      ((aeval (wittVariables p (auxVarDepth r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (CoordPolynomial K (auxVarDepth r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (CoordPolynomial K (auxVarDepth r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (wittFrobeniusSubstitution p (auxVarDepth r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoordPolynomial K (auxVarDepth r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (wittVariables p (auxVarDepth r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((wittFrobeniusSubstitution p (auxVarDepth r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (CoordPolynomial K (auxVarDepth r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (wittVariables p (auxVarDepth r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, wittFrobeniusSubstitution, auxVarDepth, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def stepFamily3 (m : ℕ) (j : Fin 7) : CoordIndex (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩

theorem relation_zero_coord_pow_weight_one (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    indexWeight p (1 : Fin 7 → ℝ) (Finsupp.single (stepFamily3 m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, stepFamily3, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem residue_closure_relation_bound : frobeniusRelationsMembership := by
  intro p _ r m k j hk
  haveI : CharP (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).injective p
  let v := stepFamily3 m j
  have hsupp : (X v ^ p ^ m : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hPowMem := relation_zero_coord_pow_weight_one p m j
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hPowMem.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hPowMem]
    exact_mod_cast hk
  · rw [frobenius_lift_map_int_cast]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

end ArithmeticCore.A
