/- Reading edition
Establishes power-series embedding compatibility with polynomial evaluation and proves
existence of a normalized Laurent branch through a smooth base point with unit third
partial derivative.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.L.LaurentDerivativeChainRule
import P.GeometricBounds.H.HenselRootUniqueness

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.LaurentBranchExistence
open Genus2

variable {R : Type} [CommRing R]

private lemma ofPowerSeries_aeval {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    HahnSeries.ofPowerSeries ℤ R (aeval u P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, algebraMap_eq_single_zero, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma constantCoeff_aeval4 {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    PowerSeries.constantCoeff (aeval u P) = eval (fun i => PowerSeries.constantCoeff (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma ofPowerSeries_coeff_neg2 (p : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  simpa [hn] using this

private lemma ofPowerSeries_coeff_zero (p : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff 0 = PowerSeries.constantCoeff p := by
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  simpa using this

theorem exists_normalized_laurent_branch (δ : ℕ) (G : CoordDual R) (hG : G.IsHomogeneous δ) (h0 : eval ![0, 1, 0] G = 0)
    (hu : IsUnit (evalGradient G (![0, 1, 0] : Fin 3 → R) 2)) :
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ IsLaurentParametrization2 G ![0, 1, 0] X ρ := by
  classical
  set φ := HahnSeries.ofPowerSeries ℤ R with hφ
  let v : Fin 3 → PowerSeries R := ![PowerSeries.X, 1, 0]
  let f := MvPolynomial.aeval (fun j => if j = 2 then Polynomial.X else Polynomial.C (v j)) G
  have hOfConstZero : ∀ a : PowerSeries R, PowerSeries.constantCoeff a = 0 →
      (fun i => PowerSeries.constantCoeff (Function.update v 2 a i)) = ![0, 1, 0] := by
    intro a ha
    funext j; fin_cases j <;> simp [v, ha]
  have hEvalPderivEq : evalGradient G (![0, 1, 0] : Fin 3 → R) 2 = eval ![0, 1, 0] (pderiv 2 G) := by
    simp [evalGradient]
  have h₁ : f.eval 0 ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
    rw [setup8.LaurentBranchProperties.HenselUniqueness.eval_aeval_line2, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      constantCoeff_aeval4, hOfConstZero 0 (map_zero _), h0]
  have h₂ : IsUnit (f.derivative.eval 0) := by
    rw [setup8.LaurentBranchProperties.HenselUniqueness.derivative_aeval_line, setup8.LaurentBranchProperties.HenselUniqueness.eval_aeval_line2, PowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_aeval4, hOfConstZero 0 (map_zero _), ← hEvalPderivEq]
    exact hu
  obtain ⟨a, ha, ha0⟩ := setup8.LaurentBranchProperties.HenselUniqueness.hensel_root_exists _ f 0 h₁ h₂
  rw [sub_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at ha0
  rw [Polynomial.IsRoot, setup8.LaurentBranchProperties.HenselUniqueness.eval_aeval_line2] at ha
  set u := Function.update v 2 a with hu'
  have hcu := hOfConstZero a ha0
  have hg2 : IsUnit (aeval u (pderiv 2 G)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_aeval4, hcu, ← hEvalPderivEq]
    exact hu
  set X : Fin 3 → R⸨X⸩ := fun i => φ (u i) with hX
  set w : R⸨X⸩ := φ ↑(hg2.unit⁻¹) with hw
  have hXZeroEq : X 0 = HahnSeries.single 1 1 := by
    simp [hX, u, v, hφ, HahnSeries.ofPowerSeries_X]
  have hX1 : X 1 = 1 := by simp [hX, u, v]
  have hGX : aeval X G = 0 := by
    rw [hX, ← ofPowerSeries_aeval, ha, map_zero]
  have hAevalPderiv : ∀ i, aeval X (pderiv i G) = φ (aeval u (pderiv i G)) := fun i => by
    rw [hX, ofPowerSeries_aeval]
  have hwMulPderiv : w * aeval X (pderiv 2 G) = 1 := by
    rw [hAevalPderiv, hw, ← map_mul, IsUnit.val_inv_mul, map_one]
  have hD1 : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
    rw [LaurentSeries.hasseDeriv_single]
    simp
  have hD0 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
    rw [← HahnSeries.single_zero_one, LaurentSeries.hasseDeriv_single]
    simp
  have hchain := setup8.LaurentBranchProperties.LaurentDerivativeChainRule.derivative_aeval X G
  simp only [hGX, map_zero, Fin.sum_univ_three, hXZeroEq, hX1, LaurentSeries.derivative_apply, hD1, hD0,
    mul_one, mul_zero, add_zero] at hchain
  have hSumPderiv := congrArg (aeval X) hG.sum_X_mul_pderiv
  rw [map_nsmul, hGX, smul_zero, map_sum, Fin.sum_univ_three] at hSumPderiv
  simp only [map_mul, aeval_X, hXZeroEq, hX1, one_mul] at hSumPderiv
  refine ⟨X, -w, hXZeroEq, hX1, hGX, fun i => ⟨?_, fun n hn => ofPowerSeries_coeff_neg2 _ hn⟩,
    fun n hn => ?_, ?_, ?_⟩
  · rw [ofPowerSeries_coeff_zero]
    exact congrFun hcu i
  · rw [HahnSeries.coeff_neg, hw, ofPowerSeries_coeff_neg2 _ hn, neg_zero]
  · rw [HahnSeries.coeff_neg, hw, ofPowerSeries_coeff_zero]
    exact ((hg2.unit⁻¹).isUnit.map _).neg
  · funext j
    fin_cases j <;> simp [cross_apply, evalGradient, hXZeroEq, hX1, hD0, hD1]
    · linear_combination (-(LaurentSeries.hasseDeriv R 1 (X 2))) * hwMulPderiv + (-w) * hchain
    · linear_combination (-(X 2) + HahnSeries.single 1 1 * LaurentSeries.hasseDeriv R 1 (X 2)) * hwMulPderiv +
        w * hSumPderiv + (HahnSeries.single 1 1 * w) * hchain
    · linear_combination (-1 : R⸨X⸩) * hwMulPderiv

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.LaurentBranchExistence
