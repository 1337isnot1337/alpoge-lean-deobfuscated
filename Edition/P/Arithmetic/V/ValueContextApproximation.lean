/- Reading edition
Shows that quadratic approximations for z and x together with derivative bounds produce a
constant γ approximating p by a combination of x and z within m divided by the norm.
-/

import P.Arithmetic.G.GradedConstantFactorExtraction

noncomputable section
namespace ArithmeticCore.GaussNorm.CurveData
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => encoding_of_combined_input K t

theorem exists_p_approximation (C : CurveData K t) {ev basisVec2 levelStepCount hKKNonneg : A} (intCast_mulVec_eq : IsConstant ev) (powAct : IsConstant basisVec2) (replaceActivityBit : IsConstant levelStepCount) (hCancelPrime : IsConstant hKKNonneg) {m : ℝ}
    (v0 : ev ≠ 0) (hj : o153732 basisVec2 ≤ o153732 ev) (hm : 0 ≤ m)
    (hA : o153732 ((C.z - 1) ^ 2 + basisVec2 * (C.z - 1) - (ev * (1 + T)) ^ 2) < o153732 ev ^ 2)
    (hB : o153732 ((C.x - T) ^ 2 + basisVec2 * (C.x - T) * T - (ev * (1 + T)) ^ 2) < o153732 ev ^ 2)
    (h12 : o153732 (T * C.x' - C.x * C.t' - levelStepCount * C.x * T) ≤ m)
    (hThreeLtFour : o153732 (C.z' - hKKNonneg * C.z) ≤ m) :
    ∃ γ, IsConstant γ ∧ o153732 (C.p - (γ + levelStepCount - hKKNonneg) * C.x * C.z) ≤ m / o153732 ev := by
  have vp : 0 < o153732 ev := size_pos_of_ne_zero v0
  have hT : ∀ (R : ReductionSystem K t) v, R.ρ v T ≠ 0 := fun R v e => R.reduced_theta_diff_mem_constants v (by rw [e]; exact (R.G v).C.zero_mem)
  have hWeightAux4 : o153732 ((ev * (1 + T)) ^ 2) ≤ o153732 ev ^ 2 := by
    rw [size_pow]; exact pow_le_pow_left₀ (val_nonneg2 _) (size_mul_le_left _ _) 2
  have chainAction := C.chainAction
  have mappedLift := C.mappedLift
  have equalityExponent : HasLevel 1 (C.z - 1) := by gg
  have gs' : HasLevel 1 (C.x - T) := by gg
  obtain ⟨S, hEqS, -, hFactors3⟩ := intCast_mulVec_eq.exists_factor_of_le (norm_le_of_quadratic_approx hj hWeightAux4 hA (val_nonneg2 _))
  obtain ⟨S', hGramCentered, -, hSPrimeBound3⟩ := intCast_mulVec_eq.exists_factor_of_le (norm_le_of_quadratic_approx (f := C.x - T) (c := basisVec2 * T) (w := (ev * (1 + T)) ^ 2)
    ((size_mul_le_left _ _).trans hj) hWeightAux4 ((congrArg o153732 (by ring)).trans_lt hB) (val_nonneg2 _))
  obtain ⟨J, hRewrite6, hCardEq7, -⟩ := intCast_mulVec_eq.exists_factor_of_le hj
  have hCardEq7 := hCardEq7 powAct
  have hSApprox := hFactors3 1 equalityExponent
  have hSPrimeApprox := hSPrimeBound3 1 gs'
  have c1 : o153732 (S ^ 2 + J * S - (1 + T) ^ 2) < 1 := (intCast_mulVec_eq.pow 2).hSteps (by
    rw [size_pow]; refine (congrArg o153732 ?_).trans_lt hA; rw [hEqS, hRewrite6]; ring)
  have c2 : o153732 (S' ^ 2 + J * S' * T - (1 + T) ^ 2) < 1 := (intCast_mulVec_eq.pow 2).hSteps (by
    rw [size_pow]; refine (congrArg o153732 ?_).trans_lt hB; rw [hGramCentered, hRewrite6]; ring)
  have gt' := C.gt'
  obtain ⟨γ, hComm2, -, hInjOpt⟩ := C.exists_single_reduction_coeff (k := 2) (f := T) (g := C.t') (HasLevel.mono HasLevel.encoding_of_combined_input (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * T := ⟨_, rfl⟩
  have scaleMat : HasLevel 2 Q := by rw [hQ]; gg
  have hTerm2 : T * (C.x' - (γ + levelStepCount) * C.x - Q) = (C.x - T) * Q + (T * C.x' - C.x * C.t' - levelStepCount * C.x * T) := by
    linear_combination (-C.x) * hQ
  have algE : (C.z * C.t' - T * C.z') - (γ - hKKNonneg) * T * C.z - Q = (C.z - 1) * Q - T * (C.z' - hKKNonneg * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : o153732 Q * o153732 ev ≤ m := by
    by_contra hN
    push_neg at hN
    obtain ⟨c0, hCoeffNe11, hcSize⟩ := exists_constant_same_size Q
    have hQZero2 : 0 < o153732 Q := by nlinarith [val_nonneg2 Q]
    have hTopLeftEq3 : c0 ≠ 0 := ne_zero_of_size_pos (by rw [hcSize]; exact hQZero2)
    obtain ⟨q, hqPos2, -, evalPolynomial2⟩ := hCoeffNe11.exists_factor_of_le hcSize.ge
    have hqAux19 := evalPolynomial2 2 scaleMat
    have hPolar : o153732 q = 1 := by
      have h := hCoeffNe11.size_mul3 q
      rw [← hqPos2, hcSize] at h
      exact mul_left_cancel₀ hQZero2.ne' (h.symm.trans (mul_one _).symm)
    have hProduct13 : IsConstant (c0 * ev) := hCoeffNe11.mul intCast_mulVec_eq
    have hMapEq43 : o153732 (c0 * ev) = o153732 Q * o153732 ev := by rw [hCoeffNe11.size_mul3, hcSize]
    have hmBound6 : m < o153732 (c0 * ev) := by rw [hMapEq43]; exact hN
    have hPair23Estimate := C.hPair23Estimate
    have hInvariant2 : HasLevel 2 ((C.z * C.t' - T * C.z') - (γ - hKKNonneg) * T * C.z - Q) := by gg
    have hResidualBound : o153732 ((C.z * C.t' - T * C.z') - (γ - hKKNonneg) * T * C.z - Q) ≤ o153732 (c0 * ev) := by
      rw [algE, hEqS, hqPos2]
      exact size_sub_le2 ((congrArg o153732 (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (size_mul_le_left _ _))
        ((size_mul_le_right _ _).trans (hThreeLtFour.trans hmBound6.le))
    obtain ⟨e', ee', -, ge'⟩ := hProduct13.exists_factor_of_le hResidualBound
    have hePrimeBound2 := ge' 2 hInvariant2
    have r1 : o153732 (e' - S * q) < 1 := hProduct13.hSteps ((congrArg o153732 (show (c0 * ev) * (e' - S * q) =
        -(T * (C.z' - hKKNonneg * C.z)) by linear_combination algE - ee' + Q * hEqS + ev * S * hqPos2)).trans_lt
      (by rw [val_neg4]; exact ((size_mul_le_right _ _).trans hThreeLtFour).trans_lt hmBound6))
    have hContext := C.hContext
    have quadraticStep : HasLevel 2 (C.x' - (γ + levelStepCount) * C.x - Q) := by gg
    have le_factorial_bound : o153732 (C.x' - (γ + levelStepCount) * C.x - Q) ≤ o153732 (c0 * ev) := by
      rw [← C.nu_mul_eq_of_residues_ne_zero hT, hTerm2, hGramCentered, hqPos2]
      exact val_add_le2 ((congrArg o153732 (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (size_mul_le_left _ _))
        (h12.trans hmBound6.le)
    obtain ⟨e, hIdem4, -, ge⟩ := hProduct13.exists_factor_of_le le_factorial_bound
    have heBound6 := ge 2 quadraticStep
    have r2 : o153732 (T * e - S' * q) < 1 := hProduct13.hSteps ((congrArg o153732 (show (c0 * ev) * (T * e - S' * q) =
        T * C.x' - C.x * C.t' - levelStepCount * C.x * T by linear_combination (-T) * hIdem4 + hTerm2 + Q * hGramCentered + ev * S' * hqPos2)).trans_lt
      (h12.trans_lt hmBound6))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * T) + e' * (S + J) := ⟨_, rfl⟩
    have levelProduct : HasLevel 3 w := by rw [hw]; gg
    obtain ⟨R, ⟨o, hSmul3, hq, hPowBound, he, heBound2, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨hqAux19, levelProduct, heBound6, hePrimeBound2, hSApprox, hSPrimeApprox⟩
    have hq : R.Good 2 fun x => R.ρ x q := hq
    have hPowBound : R.Good 3 fun x => R.ρ x w := hPowBound
    have he : R.Good 2 fun x => R.ρ x e := he
    have heBound2 : R.Good 2 fun x => R.ρ x e' := heBound2
    have hS : R.Good 1 fun x => R.ρ x S := hS
    have hS' : R.Good 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have hMulLeftLe := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 hMulLeftLe
      exact CharTwoValuedField.exists_const_factor_of_relations (R.reduced_theta_diff_mem_constants x) (ReductionSystem.constant_mem hCardEq7 x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (heBound2.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 hMulLeftLe)
    choose κ hCKappa hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have hMulLeftLe := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 hMulLeftLe
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * hMulLeftLe + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := ReductionSystem.exists_const_of_shifted_square_growth (j := 2) (k := 3) (y := fun x => R.T x) o hSmul3 hCKappa 0 0
      (ReductionSystem.Good.up o hSmul3 (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (hPowBound.congr fun x => by rw [hwx x]; ring)
    have hOneLeZ2 : o153732 (q - g * T) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (hInjOpt c0 q g hCoeffNe11 hTopLeftEq3 (by rw [← hQ, hqPos2]) cg hOneLeZ2).ne hPolar
  have mm : m ≤ m / o153732 ev := by rw [le_div_iff₀ vp]; nlinarith [size_le_one ev]
  have hQb : o153732 Q ≤ m / o153732 ev := by rw [le_div_iff₀ vp]; exact hN
  have hEstimateAux : o153732 (C.x' - (γ + levelStepCount) * C.x - Q) ≤ m / o153732 ev := by
    rw [← C.nu_mul_eq_of_residues_ne_zero hT, hTerm2, hGramCentered]
    refine val_add_le2 ?_ (h12.trans mm)
    calc o153732 (ev * S' * Q) ≤ o153732 ev * o153732 Q := (size_mul3 _ _).trans (mul_le_mul_of_nonneg_right (size_mul_le_left _ _) (val_nonneg2 _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / o153732 ev := mm
  refine ⟨γ, hComm2, ?_⟩
  have hLocal2 : C.p - (γ + levelStepCount - hKKNonneg) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + levelStepCount) * C.x - Q)) - C.x * (C.z' - hKKNonneg * C.z) := by
    rw [C.hp]; ring
  rw [hLocal2]
  exact size_sub_le2 ((size_mul_le_right _ _).trans (val_add_le2 hQb hEstimateAux)) ((size_mul_le_right _ _).trans (hThreeLtFour.trans mm))

end ArithmeticCore.GaussNorm.CurveData
