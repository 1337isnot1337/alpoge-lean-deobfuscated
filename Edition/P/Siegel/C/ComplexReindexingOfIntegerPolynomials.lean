/- Reading edition
Defines an injective ring map sending integer polynomials in shifted variables to complex
polynomials indexed by an option type, compatible with evaluation, and proves product
coefficient bounds.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
import P.Siegel.D.DifferentialOperatorValuationEstimates

set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.pairedRowProduct
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Filter Topology

theorem boundedPoly_prod {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, HasPermutationExpansion (f i) D B) :
    HasPermutationExpansion (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasPermutationExpansion.one2
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def succRename (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem intToComplexReindex_injective (n : ℕ) : Function.Injective (succRename n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem eval_comp_intToComplexReindex {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (netParams t)).comp (succRename n) = intPolyEval t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [succRename, netParams]

theorem frameEquations (hStep16 : FrobeniusProjectiveFiltration.hErrorNonneg2) (h3 : FrobeniusProjectiveFiltration.MinpolyLiftBound) (additional_joint_input_proof : FrobeniusProjectiveFiltration.OrderDiscriminantBound) : BoundedDefiningMatrices := by
  intro n q
  refine ⟨q + 4, ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have hEvalS : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, intPolyEval t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have hScaledPowMemBase : ∀ k, (N k * T 0 ^ e k : L) ∈ baseKernel T := fun k => mul_mem (natCast_mem _ _) (pow_mem (var_mem_adjoin T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, FrobeniusProjectiveFiltration.indexWeight T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold FrobeniusProjectiveFiltration.indexWeight
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := baseKernel T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (baseKernel T) {b k}).algebraMap_mem ⟨_, hScaledPowMemBase k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd hDerivEq14 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ hDeltaNe8 hEventually9 hBPrime2 hSplit9 using fun k => (additional_joint_input_proof _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, hDeltaProdEq, hJProp⟩ := (hStep16 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => hDeltaNe8 k)
  have hJNeZero : J ≠ 0 := fun h => hJProp (h ▸ dvd_zero _)
  have hDeltaDvd : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => hDeltaProdEq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have hExponentLeA : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, succRename n (s k) ∣ succRename n (X 0) ^ e k := fun k => by
    have : IsUnit (succRename n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have hScaledDeltaDvdPow : ∀ k i, i ≤ Y + 1 → succRename n (s k) ^ i * succRename n (Δ k) ∣ succRename n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (hDeltaDvd k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := hExponentLeA k
    omega
  have fs : ∀ k, succRename n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (intToComplexReindex_injective n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (succRename n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let evalToSubring : MvPolynomial (Fin (n + 1)) ℤ →+* integralClosureSubring T := (intPolyEval T).codRestrict _ (aeval_mem _ (var_mem_rational_hull T))
  have ev : ∀ k (x : integralClosureSubring T), ((((p k).map evalToSubring).eval x : integralClosureSubring T) : L) = Polynomial.aeval (x : L) (minpoly (baseKernel T) (u k)) ∧
      (((Polynomial.derivative ((p k).map evalToSubring)).eval x : integralClosureSubring T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (baseKernel T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← hDerivEq14,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ evalToSubring (integralClosureSubring T).subtype x, Polynomial.hom_eval₂ _ evalToSubring (integralClosureSubring T).subtype x⟩
  have hRootEval : ∀ k, ((p k).map evalToSubring).eval ⟨u k, (h k).2.1.mem_adjoin⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (succRename n)).comp (Polynomial.C (succRename n (s k)) * Polynomial.X),
    succRename n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (intToComplexReindex_injective n)).2 (mul_ne_zero (X_ne_zero _) hJNeZero)),
    fun k => ?_, fun k => ?_⟩, hJProp, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (hScaledDeltaDvdPow k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := hSplit9 k (p k) (hDerivEq14 k)
    obtain ⟨c, hc⟩ := hScaledDeltaDvdPow k 1 (by omega)
    have := congrArg (fun r => (r.map (succRename n)).comp (Polynomial.C (succRename n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (succRename n (s k)) * (A.map (succRename n)).comp (Polynomial.C (succRename n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (succRename n)).comp (Polynomial.C (succRename n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have hDeltaBound : ∀ k, HasPermutationExpansion (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : FrobeniusProjectiveFiltration.indexWeight T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (hEventually9 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have hCardMulPowLe : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (hStep16 _ J _ _ 0).2.1 a₀ (hDeltaProdEq ▸ (boundedPoly_prod Finset.univ hDeltaBound).mono hCardMulPowLe ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two hCardMulPowLe
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp evalToSubring = intPolyEval fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [eval_hom_apply, aeval_X, val_of_cleared_denominator φ (var_mem_rational_hull T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (hRootEval k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← val_of_cleared_denominator φ (h k).2.1.mem_adjoin, ← hy, map_zero] at e2
    have hEvalMappedS : eval (netParams fun i => val φ (T i)) (succRename n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (eval_comp_intToComplexReindex _) _).trans (hEvalS _ k)
    simp only [AnalyticUniformization.polyEvalAt, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, eval_comp_intToComplexReindex, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hEvalMappedS]
    rwa [Polynomial.eval_map]
  · have hGUMem : g (u k) ∈ integralClosureSubring T := rational_hull_map (g : L →+* L) (alg_equiv_fixes_var g) (h k).2.1.mem_adjoin
    have hGUSubEq : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, alg_equiv_fixes_var]; ring
    have hGUSubNeZero : g (u k) - u k ≠ 0 := by
      rw [hGUSubEq, ← hEvalS]; exact mul_ne_zero (sub_ne_zero.2 hg) ((has_small_quotient_adjoin hT.1).discriminant_ne_zero_of_adjoint (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map evalToSubring).binomExpansion ⟨u k, (h k).2.1.mem_adjoin⟩ (⟨_, hGUMem⟩ - ⟨u k, (h k).2.1.mem_adjoin⟩)
    rw [add_sub_cancel, hRootEval] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have hUEqNegMulDiff : FrobeniusProjectiveFiltration.biquadratic_eval_difference_bounds T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ hGUSubNeZero (by unfold FrobeniusProjectiveFiltration.biquadratic_eval_difference_bounds; linear_combination -hc')
    obtain ⟨b', hb', hBPrimeRelation⟩ := hBPrime2 k
    obtain ⟨r, hr⟩ := hDeltaDvd k
    have hEvalFactorEq := congrArg (intPolyEval T) hr
    simp only [map_mul, map_pow, eval_hom_apply, aeval_X] at hEvalFactorEq
    refine ⟨-(intPolyEval T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aeval_mem _ (var_mem_rational_hull T) _) c.2) hb'.mem_adjoin),
      a₀ + 1, ?_⟩
    rw [hUEqNegMulDiff, hGUSubEq] at hBPrimeRelation
    simp only [map_mul, map_pow, hEvalS]
    simp only [eval_hom_apply, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * hBPrimeRelation - (T 0 * aeval T J ^ a₀) * hEvalFactorEq

end Siegel2.uniformHeightOrSubspace.pairedRowProduct
