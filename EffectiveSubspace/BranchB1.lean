import EffectiveSubspace.BranchB1Helpers
import EffectiveSubspace.Reduction
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Branch B1: Root Bounds for Successive Minima, Gap Criterion, Reduced Basis, and Galois Closure

Reading edition of project 11 root modules:
- `P.M52152` (lines 11–237): `successive_minima_product_bound` (`SuccessiveMinimaProductBound exceptionalGapConst`)
- `P.M19507` (lines 13–466): `exceptional_gap_criterion` (`ExceptionalGapCriterion (augmentedProductConst C₃)`)
- `P.M71222` (lines 13–268): `perturbed_basis_bound` (`PerturbedBasisBound (perturbedBasisConst C)`)
- `P.M63685` (lines 18–356): `galois_closure_bound` (`GaloisClosureBound galoisDiscrConst`)
-/

open scoped BigOperators Classical IntermediateField
open Matrix Module NumberField Polynomial

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Successive Minima Product Bound (`P.M52152`) -/

section SuccessiveMinimaProductBoundSection

open Finset BranchB1

-- Project 11 · P.M52152 · lines 11–66
private theorem log_nat_cast_le_self (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem log_factorial_le_sq (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (log_nat_cast_le_self m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem coefficients_le_exceptionalGapConst (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ exceptionalGapConst n R d ∧
      d * n ≤ exceptionalGapConst n R d ∧
      n ≤ exceptionalGapConst n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ exceptionalGapConst n R d ∧
      (d * d + d * R ^ n) * n ≤ exceptionalGapConst n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : exceptionalGapConst n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have hDLeSuccSq : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have hDMulSumSuccLe : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) :=
    Nat.mul_le_mul hDLeSuccSq (by omega)
  have hDMulSumLe : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) :=
    Nat.mul_le_mul hDLeSuccSq (by omega)
  have hDMulAddFiveLe : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans hDLeSuccSq (Nat.le_mul_of_pos_right _ (by omega))
  have hSuccSqProdLeQ : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul hDMulAddFiveLe hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ hSuccSqProdLeQ
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hDMulSumSuccLe hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hDMulSumLe hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

-- Project 11 · P.M52152 · lines 68–237
theorem successive_minima_product_bound (hP : TriangularPermBound) :
    SuccessiveMinimaProductBound exceptionalGapConst := by
  intro n R d K _ _ hd L h₁ hL hh T fI fF hF a b x lam hS
  have hLogAbsDiscrNonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ fieldHeightOverhead K h₁ := by unfold fieldHeightOverhead; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b = 0 := by
      simp [adelicLogVolume]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hDetNe : ∀ w, ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (fI w i) j)).mp (hF.1 w))).ne_zero
  have hLamPos := successive_minimum_pos _ a b x lam hS hDetNe
  have hLamProdPos : 0 < ∏ j, lam j := prod_pos fun j _ => hLamPos j
  have hPlaceFactorPos : ∀ v : FinitePlace K, 0 < finitePlaceNorm v :=
    fun v => lt_trans one_pos (one_lt_finitePlaceNorm v)
  have hPlaceProdPos : 0 < ∏ v ∈ T, ∏ i, finitePlaceNorm v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (hPlaceFactorPos v) _
  have hLogPlaceProd : Real.log (∏ v ∈ T, ∏ i, finitePlaceNorm v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finitePlaceNorm v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (hPlaceFactorPos v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (hPlaceFactorPos v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, finitePlaceNorm v ^ a v i) := by
    rw [hLogPlaceProd]; rfl
  have hSchemeAux := det_prod_le_successive_minima_bound
    (AdelicFrame.ofLinearForms L T fI fF) a b x lam hS
  have hSchemeBound := one_le_scaled_frame_det_prod L h₁ hL hh T fI fF hF
  rw [hd] at hSchemeAux hSchemeBound
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hPlaceProdLe : ∏ v ∈ T, ∏ i, finitePlaceNorm v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, finitePlaceNorm v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K,
                w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((AdelicFrame.ofLinearForms L T fI fF).fin v).det)) *
            ∏ v ∈ T, ∏ i, finitePlaceNorm v ^ a v i := le_mul_of_one_le_left hPlaceProdPos.le hSchemeBound
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K,
                w ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((AdelicFrame.ofLinearForms L T fI fF).fin v).det) *
              ∏ v ∈ T, ∏ i, finitePlaceNorm v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSchemeAux
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have hProdAux := successive_minima_product_bound_aux hP
    (AdelicFrame.ofLinearForms L T fI fF) a b x lam hS hDetNe
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at hProdAux
  set P := ∏ j, lam j with hPEq
  set NT := ∏ v ∈ T, ∏ i, finitePlaceNorm v ^ a v i with hNT
  set weightedSum := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with hSAux2
  set logAbsDiscr := Real.log |(discr K : ℝ)| with hLocalAux2
  set F := (n.factorial : ℝ) with hFDef
  set factorialExp := F * Real.exp (n * h₁) with hHStep
  set c0 : ℝ := 2 * n * 2 ^ n with hc0Def
  set dnFactorial := ((d * n).factorial : ℝ) with hFactorialDef
  set expFactorPow := (2 * n * Real.exp h₁) ^ (d * n) with hDef
  set sqrtDiscrPow := Real.sqrt |(discr K : ℝ)| ^ n with hSqrtDef
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < dnFactorial := by rw [hFactorialDef]; exact_mod_cast Nat.factorial_pos _
  have hExpFactorPowPos : 0 < expFactorPow := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have hSqrtDiscrPowPos : 0 < sqrtDiscrPow := pow_pos hsq n
  have hFactorialExpPos : 0 < factorialExp := mul_pos hF0 (Real.exp_pos _)
  have hPowDivLe : P ^ d / (c0 ^ n) ^ d ≤
      Real.exp (-weightedSum) * (dnFactorial * expFactorPow) * (NT * sqrtDiscrPow) := by
    have h := hProdAux
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have hPPowLe : P ^ d ≤
      (c0 ^ n) ^ d * (Real.exp (-weightedSum) * (dnFactorial * expFactorPow) * (NT * sqrtDiscrPow)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at hPowDivLe
  have hR1 : 0 < Real.exp (-weightedSum) * (dnFactorial * expFactorPow) :=
    mul_pos (Real.exp_pos _) (mul_pos hFa hExpFactorPowPos)
  have hNTMulDiscrPos : 0 < NT * sqrtDiscrPow := mul_pos hPlaceProdPos hSqrtDiscrPowPos
  have hLogBoundEq : Real.log ((c0 ^ n) ^ d *
        (Real.exp (-weightedSum) * (dnFactorial * expFactorPow) * (NT * sqrtDiscrPow))) =
      Real.log ((c0 ^ n) ^ d) + -weightedSum + Real.log dnFactorial + Real.log expFactorPow +
        Real.log NT + Real.log sqrtDiscrPow := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 hNTMulDiscrPos).ne',
      Real.log_mul hR1.ne' hNTMulDiscrPos.ne',
      Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa hExpFactorPowPos).ne',
      Real.log_exp, Real.log_mul hFa.ne' hExpFactorPowPos.ne',
      Real.log_mul hPlaceProdPos.ne' hSqrtDiscrPowPos.ne']
    ring
  have hLogConstPow : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have hLogExpFactorPow : Real.log expFactorPow = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [hDef, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hLogSqrtDiscrPow : Real.log sqrtDiscrPow = n * (logAbsDiscr / 2) := by
    rw [hSqrtDef, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have hLogPPowLe := Real.log_le_log (pow_pos hLamProdPos d) hPPowLe
  rw [Real.log_pow, hLogBoundEq, hLogConstPow, hLogExpFactorPow, hLogSqrtDiscrPow] at hLogPPowLe
  have hFactorialPowExpPos : 0 < F ^ d * Real.exp weightedSum :=
    mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp weightedSum * P ^ d :=
    mul_pos hFactorialPowExpPos (pow_pos hLamProdPos d)
  have hLogNTLe := Real.log_le_log hPlaceProdPos hPlaceProdLe
  rw [Real.log_mul (pow_pos hFactorialExpPos _).ne' hL2.ne', Real.log_pow,
    Real.log_mul hFactorialPowExpPos.ne' (pow_pos hLamProdPos d).ne',
    Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, hHStep, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hLogNTLe
  push_cast at hLogNTLe
  have hLogFLeSq : Real.log F ≤ (n : ℝ) ^ 2 := log_factorial_le_sq n
  have hLogDnFactorialLeSq : Real.log dnFactorial ≤ ((d : ℝ) * n) ^ 2 := by
    have := log_factorial_le_sq (d * n)
    push_cast at this
    exact this
  have hLogTwoNLe : Real.log (2 * n) ≤ 2 * n := by
    have := log_nat_cast_le_self (2 * n)
    push_cast at this
    exact this
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogConstLeThreeN : Real.log c0 ≤ 3 * n := by
    rw [hc0Def, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left hLogTwoLeOne hnn
    linarith
  obtain ⟨hQuadraticLeC, hDnLeC, qc, hCoeffAux, hCoeffBound⟩ :=
    coefficients_le_exceptionalGapConst n R d
  set boundConst : ℝ := (exceptionalGapConst n R d : ℝ) with hConstantDef
  have hQuadraticLeCReal : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ boundConst := by
    rw [hConstantDef]; exact_mod_cast hQuadraticLeC
  have hDnLeCReal : ((d : ℝ) * n) ≤ boundConst := by
    rw [hConstantDef]; exact_mod_cast hDnLeC
  have rc : (n : ℝ) ≤ boundConst := by rw [hConstantDef]; exact_mod_cast qc
  have hWeightedSqLeC : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ boundConst := by
    rw [hConstantDef]; exact_mod_cast hCoeffAux
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ boundConst := by
    rw [hConstantDef]; exact_mod_cast hCoeffBound
  have hConstNonneg : 0 ≤ boundConst := Nat.cast_nonneg _
  have hCs : boundConst * (1 + h₁ + logAbsDiscr) =
      boundConst + boundConst * h₁ + boundConst * logAbsDiscr := by ring
  have hConstMulLogNonneg : 0 ≤ boundConst * logAbsDiscr :=
    mul_nonneg hConstNonneg hLogAbsDiscrNonneg
  rw [hV]
  unfold fieldHeightOverhead
  rw [← hLocalAux2, abs_le]
  constructor
  · set placeExponent : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with hMulVec2
    have hLogBound31 : -(d * Real.log P + (weightedSum - Real.log NT)) ≤
        placeExponent * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have hWeightedLogFLe : placeExponent * (Real.log F + n * h₁) + d * Real.log F ≤
        (placeExponent * n ^ 2 + d * n ^ 2) + (placeExponent * n) * h₁ := by
      have e1 : placeExponent * Real.log F ≤ placeExponent * n ^ 2 :=
        mul_le_mul_of_nonneg_left hLogFLeSq (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left hLogFLeSq hdn
      have hExpand8 : placeExponent * (Real.log F + n * h₁) =
          placeExponent * Real.log F + (placeExponent * n) * h₁ := by ring
      linarith
    have hWeightedSumLe : (placeExponent * n ^ 2 + d * n ^ 2) + (placeExponent * n) * h₁ ≤
        boundConst + boundConst * h₁ := by
      have hMulHeightLe : (placeExponent * n) * h₁ ≤ boundConst * h₁ :=
        mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  · have hLogBound31 : (d : ℝ) * Real.log P + (weightedSum - Real.log NT) ≤
        ((n : ℝ) * d) * Real.log c0 + Real.log dnFactorial +
          ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (logAbsDiscr / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left hLogConstLeThreeN (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have hExpand8 : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have hMulHeightLe : ((d : ℝ) * n) * h₁ ≤ boundConst * h₁ :=
      mul_le_mul_of_nonneg_right hDnLeCReal hh
    have hHalfLogDiscrLe : (n : ℝ) * (logAbsDiscr / 2) ≤ boundConst * logAbsDiscr := by
      have : (n : ℝ) * logAbsDiscr ≤ boundConst * logAbsDiscr :=
        mul_le_mul_of_nonneg_right rc hLogAbsDiscrNonneg
      have : (0 : ℝ) ≤ n * logAbsDiscr := mul_nonneg hnn hLogAbsDiscrNonneg
      linarith
    linarith

end SuccessiveMinimaProductBoundSection

/-! ## Successive Minima Reduced Basis (`P.M71222`) -/

section SuccessiveMinimaReducedBasisSection

open BranchB1

section ReducedBasisHelpers

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M71222 · lines 13–248
private theorem scaled_coord_le_weightedSupNorm (A : AdelicFrame K n)
    (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ weightedSupNorm A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
      (Finite.bddAbove_range _) i)

private theorem weightedSupNorm_nonneg' (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ)
    (z : Fin n → K) : 0 ≤ weightedSupNorm A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

private theorem successive_minima_monotone {A : AdelicFrame K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : SuccessiveMinimaBasis A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ prefixSpan x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

private theorem exists_reduced_basis_near_minima (A : AdelicFrame K n)
    (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K)
    (lam : Fin n → ℝ) (hx : SuccessiveMinimaBasis A a b x lam)
    (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, PermutedCoordinateBound (weightedEmbeddingMatrix A b w)
      (fun l => embedVector w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K,
      ∀ l, g l ∈ adelicLattice A a ∧ g l - x l ∈ integralPrefixSpan x l.val ∧
        ∀ w i, ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector w (g l)) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have hLamNonneg : ∀ l, 0 ≤ lam l := fun l => by
    rw [(hx.2 l).2.1]
    exact weightedSupNorm_nonneg' A b _
  have hMulVecNormLeLam : ∀ w r l,
      ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [norm_weighted_mulVec_apply, (hx.2 l).2.1]
    exact scaled_coord_le_weightedSupNorm A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have hOneLeNMulEAddOne : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ adelicLattice A a ∧ G l - x l ∈ integralPrefixSpan x l.val ∧
      ∀ w i, ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have hExistsTau : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (weightedEmbeddingMatrix A b w *ᵥ
            (embedVector w (x J) + ∑ l, τ l • embedVector w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(weightedEmbeddingMatrix A b w *ᵥ
            (embedVector w (x J) + ∑ l, τ l • embedVector w (G l))) (π w i)‖ ≤
              (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, huJacobian, huBound⟩ := exists_bounded_triangular_correction
          (scaled_matrix_isUnit A b w (hA w)) (linearIndependent_embedVector hx.1 w) (hπ w) J
          (hLamNonneg J) (fun r => hMulVecNormLeLam w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then embedVector w (G l) else embedVector w (x l) := ⟨_, fun _ => rfl⟩
        have hDiffMemSpan : ∀ l : Fin n,
            Y l - embedVector w (x l) ∈ complexPrefixSpan (fun l => embedVector w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l]; simp only [hl, ite_true]
            obtain ⟨t, -, htZeroOn, ht⟩ := (hG l hl).2.1
            rw [← embedVector_sub, ht, embedVector_sum_smul]
            exact sum_smul_mem_complexPrefixSpan _ _ fun i hi => by rw [htZeroOn i hi, map_zero]
          · rw [hY l]; simp [hl]
        obtain ⟨τ, hTauSupport, hτ⟩ :=
          exists_coeffs_of_mem_complexPrefixSpan (prefixSpan_le_of_triangular_change _ Y hDiffMemSpan j hu)
        have hTauSumEq : ∑ l, τ l • Y l = ∑ l, τ l • embedVector w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l]; simp [hl]
            · rw [hTauSupport l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, hTauSupport, ?_, ?_⟩
        · rw [← hTauSumEq, ← hτ]; exact huJacobian
        · rw [← hTauSumEq, ← hτ]; exact huBound
      choose τ hTauSupport hCoordZero hCoordBound using hExistsTau
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have hXiImZero : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ]; simp [hw]
      choose s hsint hApproxBound using fun l => hcov (ξ l) (hXiImZero l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have hSPrimeIntegral : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have hSPrimeZero : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l]; simp [not_lt.mpr hl]
      have hEmbeddingErrorLe : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l]; simp [hl, norm_sub_rev]; exact hApproxBound l w
        · have hXiZero : ξ l w = 0 := by
            rw [hξ, hTauSupport w l (not_lt.mp hl)]; simp
          rw [hSPrimeZero l (not_lt.mp hl), hXiZero, map_zero, sub_zero, norm_zero]; exact hE
      have hGMemSpan : ∀ l : Fin n, l.val < j → G l ∈ integralPrefixSpan x j := fun l hl => by
        have h1 := integralPrefixSpan_mono (show l.val + 1 ≤ j by omega) (self_mem_integralPrefixSpan_succ x l)
        have h2 := integralPrefixSpan_mono (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using add_mem_integralPrefixSpan h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have hgMem : g ∈ adelicLattice A a := by
        refine add_mem_adelicLattice (hx.2 J).1 (sum_mem_adelicLattice _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact smul_mem_adelicLattice (hSPrimeIntegral l) (hG l hl).1
        · rw [hSPrimeZero l (not_lt.mp hl), zero_smul]; exact zero_mem_adelicLattice A a
      have hgSubMemSpan : g - x J ∈ integralPrefixSpan x j := by
        rw [hg, add_sub_cancel_left]
        refine sum_mem_integralPrefixSpan _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact smul_mem_integralPrefixSpan (hSPrimeIntegral l) (hGMemSpan l hl)
        · rw [hSPrimeZero l (not_lt.mp hl), zero_smul]; exact zero_mem_integralPrefixSpan x j
      have hgMulVecNormLe : ∀ w i,
          ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector w g) (π w i)‖ ≤
            (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := weightedEmbeddingMatrix A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (hLamNonneg i) (hLamNonneg J)
        obtain ⟨B, hBEq⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [hBEq]; positivity
        have hy : ‖(M *ᵥ (embedVector w (x J) + ∑ l, ξ l w • embedVector w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle :
              ‖(M *ᵥ (embedVector w (x J) + ∑ l, ξ l w • embedVector w (G l))) (π w i)‖ ≤
                ‖(M *ᵥ (embedVector w (x J) + ∑ l, τ w l • embedVector w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, hw, ite_true]
              have hMulVecEstimate := mulVec_sum_real_parts (M := M) (Y := embedVector w (x J))
                (V := fun l => embedVector w (G l)) (τ w) (scaled_matrix_im_zero_of_isReal A b hw)
                (fun k => embedding_im_zero_of_isReal hw _)
                (fun l k => embedding_im_zero_of_isReal hw _) (π w i)
              beta_reduce at hMulVecEstimate
              rw [hMulVecEstimate, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, hw, ite_false, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [hCoordZero w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              successive_minima_monotone hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact hCoordBound w i
        have hsplit : embedVector w g = (embedVector w (x J) + ∑ l, ξ l w • embedVector w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • embedVector w (G l) := by
          rw [hg, embedVector_add, embedVector_sum_smul]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have hErrorTermNormLe : ∀ l,
            ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embedVector w (G l)) (π w i)‖ ≤ E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (hEmbeddingErrorLe l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← hBEq]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (successive_minima_monotone hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [hSPrimeZero l (not_lt.mp hl), map_zero, zero_sub, hξ, hTauSupport w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (embedVector w (x J) + ∑ l, ξ l w • embedVector w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embedVector w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => hErrorTermNormLe l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [hBEq]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ hOneLeNMulEAddOne)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [hBEq, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases hlEq : l = J
      · subst hlEq
        rw [Function.update_self]
        exact ⟨hgMem, hgSubMemSpan, hgMulVecNormLe⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => hlEq (Fin.ext h)
          omega
        rw [Function.update_of_ne hlEq]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (hLamNonneg i) (hLamNonneg l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeNMulEAddOne (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

private theorem one_le_abs_discr (K : Type) [Field K] [NumberField K] :
    (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private theorem covering_constant_le_exp (C : ℕ → ℕ) (n R d : ℕ) (K : Type)
    [Field K] [NumberField K] (h₁ : ℝ) (_hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (perturbedBasisConst C n R d * fieldHeightOverhead K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (one_le_abs_discr K)
  have hs1 : 1 ≤ fieldHeightOverhead K h₁ := by unfold fieldHeightOverhead; linarith
  have hLogDiscrBound : 1 + Real.log |(discr K : ℝ)| ≤ fieldHeightOverhead K h₁ := by
    unfold fieldHeightOverhead; linarith
  obtain ⟨D, hDEq⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← hDEq] at hD hLogDiscrBound ⊢
  obtain ⟨E, hEEq⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← hEEq]
  have hOneLeE : 1 ≤ E := by rw [hEEq]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← hEEq]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [perturbedBasisConst]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * fieldHeightOverhead K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * fieldHeightOverhead K h₁ :=
        mul_le_mul_of_nonneg_left hLogDiscrBound (by positivity)
      nlinarith [a1, a2]

end ReducedBasisHelpers

-- Project 11 · P.M71222 · lines 249–268
theorem perturbed_basis_bound {C : ℕ → ℕ} (hP : TriangularPermBound)
    (hC : IntegralApproximationBound C) :
    PerturbedBasisBound (perturbedBasisConst C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T fI fF hF a b x lam hx
  have hA : ∀ w, IsUnit ((AdelicFrame.ofLinearForms L T fI fF).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (weightedEmbeddingMatrix (AdelicFrame.ofLinearForms L T fI fF) b w)
      (fun l => embedVector w (x l))
  obtain ⟨g, hg⟩ := exists_reduced_basis_near_minima (AdelicFrame.ofLinearForms L T fI fF)
    a b x lam hx π hπ hA _ (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, htZeroOn, htEq⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => htZeroOn i (Fin.le_def.mp hi), by rw [← htEq]; abel⟩
  · rw [← norm_weighted_mulVec_apply]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact covering_constant_le_exp C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact weightedSupNorm_nonneg' _ _ _
    · rw [(hx.2 j).2.1]; exact weightedSupNorm_nonneg' _ _ _

end SuccessiveMinimaReducedBasisSection

/-! ## Exceptional Gap Criterion (`P.M19507`) -/

section ExceptionalGapCriterionSection

open BranchB1

private theorem affineHeight_nonneg_of_nonzero {K : Type} [Field K] [NumberField K] {m : ℕ}
    {ω : Fin m → K} (hω : ω ≠ 0) :
    0 ≤ affineHeight ω := by
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hω
  have h1 : (1 : ℝ) ≤ (∏ w : InfinitePlace K, w (ω c₀) ^ w.mult) * ∏ᶠ v : FinitePlace K, v (ω c₀) := by
    rw [prod_abs_eq_one hc₀]
  have hInf : ∏ w : InfinitePlace K, w (ω c₀) ^ w.mult ≤ ∏ w : InfinitePlace K, infiniteNorm w ω ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _)
      fun w _ => pow_le_pow_left₀ (apply_nonneg w _) (infinite_place_apply_le_infiniteNorm w ω c₀) _
  have hFin : ∏ᶠ v : FinitePlace K, v (ω c₀) ≤ ∏ᶠ v : FinitePlace K, finiteNorm v ω :=
    finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hc₀) (fun v => apply_nonneg v _)
      (finite_mul_support_finiteNorm hω) (fun v => finite_place_apply_le_finiteNorm v ω c₀)
  have hRel1 : 1 ≤ relativeLogHeight ω := by
    unfold relativeLogHeight
    exact h1.trans (mul_le_mul hInf hFin (finprod_nonneg fun v => apply_nonneg v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w ω) _))
  unfold affineHeight
  exact div_nonneg (Real.log_nonneg hRel1) (Nat.cast_nonneg _)

-- Project 11 · P.M19507 · lines 13–466
theorem exceptional_gap_criterion {C₃ : ℕ → ℕ → ℕ → ℕ}
    (h₃ : SuccessiveMinimaProductBound C₃) :
    ExceptionalGapCriterion (augmentedProductConst C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T fI fF hF a b x lam hMinima k hk hOneLeK hGapLe
  by_contra hNotSpan
  set ω := pluckerCoords (prefixVectors x k hk.le) with hExpDef
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hLiftEq
  set I₀ := initialSubsetIndex n k hk.le with hI₀
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hInfDetNeZero : ∀ w : InfinitePlace K,
      ((AdelicFrame.ofLinearForms L T fI fF).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (fI w i) j)).mp (hF.1 w))).ne_zero
  have hLamPos : ∀ j, 0 < lam j :=
    successive_minimum_pos (AdelicFrame.ofLinearForms L T fI fF) a b x lam hMinima hInfDetNeZero
  have hmono : Monotone lam := fun _ _ h => successive_minima_monotone hMinima h
  have hLogDiscrNonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hXIntegral : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (hMinima.2 j).1.1 i
  have hLIntegral : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have hMemIffIntegral : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have hDetNeZero : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp hMinima.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have hMulSingleEqOmega : compoundMatrix k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← pluckerCoords_initial_basis hk.le, ← (compound_matrix_action_laws K n k X X).2.2,
      hExpDef]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have hOmegaNeZero : ω ≠ 0 := by
    intro h
    have h2 := congrFun (eq_zero_of_compound_mulVec_eq_zero hDetNeZero (hMulSingleEqOmega.trans h)) I₀
    simp at h2
  have hOmegaMem : ω ∈ orthFrameMinorSubmodule L ω :=
    mem_iff_dot_product_vanishing.mpr fun J hBound => hBound
  obtain ⟨ω₁, hOmegaOneMem, hω₁⟩ :
      ∃ ω₁ ∈ orthFrameMinorSubmodule L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push Not at h
    exact hNotSpan (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hOmegaMem)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hOmegaNeZero
  let φ : ({g : Fin k → Fin R // frameMinorVector L g ⬝ᵥ ω = 0} ⊕ Unit) →
      Fin (n.choose k) → K :=
    Sum.elim (fun g => frameMinorVector L g.1) (fun _ => Pi.single c₀ 1)
  have hSpanRangeNeTop : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have hOmegaTwoMem : ω₂ ∈ orthFrameMinorSubmodule L ω :=
      Submodule.sub_mem _ hOmegaOneMem (Submodule.smul_mem _ _ hOmegaMem)
    have hOmegaCoordNeZero : ω c₀ ≠ 0 := hc₀
    have hOmegaTwoCoordZero : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hOmegaCoordNeZero, sub_self]
    have hOmegaTwoNeZero : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have hSpanDotOmegaTwoZero : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact mem_iff_dot_product_vanishing.mp hOmegaTwoMem g hg
        · simp [φ, single_dotProduct, hOmegaTwoCoordZero]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply hOmegaTwoNeZero
    funext l
    have := hSpanDotOmegaTwoZero (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have hFormCoordsMemS : ∀ (g : Fin k → Fin R) l, frameMinorVector L g l ∈ S := fun g l =>
    det_mem_subring_of_entries_mem S _ fun a b => (hMemIffIntegral _).mpr (hLIntegral _ _)
  have hPhiCoordsMemS : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact hFormCoordsMemS g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, h, S.zero_mem]
  have hInfiniteFormBound : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (frameMinorVector L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := abs_det_le_factorial_bound_mul_prod (sum_bound_card w.1)
      (Matrix.of fun a b => L (g b) (subsetEmb n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (infinite_place_le_house2 w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact hInfiniteFormBound w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, ite_false, map_zero]
        linarith
  obtain ⟨y, hy0, hyRelation, hyS, hyv⟩ :=
    exists_bounded_nonzero_annihilator (Nat.choose_pos hk.le) φ hSpanRangeNeTop
  have hDotZeroTransfer : ∀ g : Fin k → Fin R,
      frameMinorVector L g ⬝ᵥ ω = 0 → frameMinorVector L g ⬝ᵥ y = 0 :=
    fun g hg => hyRelation (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using hyRelation (Sum.inr ())
  have hyIntegral : ∀ l, IsIntegral ℤ (y l) := fun l => (hMemIffIntegral _).mp (hyS S hPhiCoordsMemS l)
  set coeffBound : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with hLamPos5
  have hCoeffBoundNonneg : 0 ≤ coeffBound := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ coeffBound := fun w l =>
    hyv w.1 _ (sum_bound_card w.1) _ hc1 (hφw w) l
  have : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := compoundMatrix k (adjugate X) *ᵥ y with hDeltaDef
  obtain ⟨I, hINeBase, hDeltaINeZero⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push Not at h
    have hDeltaSingleEq : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have hDetPowSmulEq : X.det ^ k • y = δ I₀ • ω := by
      have h1 : compoundMatrix k X *ᵥ δ = X.det ^ k • y := by
        have hAdjugateIdentity := compound_mul_compound_adjugate k X
        calc compoundMatrix k X *ᵥ δ =
              (compoundMatrix k X * compoundMatrix k (adjugate X)) *ᵥ y := by
                rw [hDeltaDef, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [hAdjugateIdentity, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = compoundMatrix k X *ᵥ δ := h1.symm
        _ = compoundMatrix k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ hDeltaSingleEq
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, hMulSingleEqOmega]
    have h2 := congrFun hDetPowSmulEq c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at hDetPowSmulEq
    exact hy0 ((smul_eq_zero.mp hDetPowSmulEq).resolve_left (pow_ne_zero _ hDetNeZero))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine det_mem_subring_of_entries_mem S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [hc, S.zero_mem]
    · exact (hMemIffIntegral _).mpr (hXIntegral c r)
  have hDeltaIIntegral : IsIntegral ℤ (δ I) := by
    rw [← hMemIffIntegral, hDeltaDef]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ =>
      S.mul_mem (det_mem_subring_of_entries_mem S _ fun a b => hadj _ _) (hyS S hPhiCoordsMemS J)
  have hOmegaIntegral : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (hMemIffIntegral _).mp
      (det_mem_subring_of_entries_mem S _ fun a b => (hMemIffIntegral _).mpr (hXIntegral _ _))
  have hInfiniteDetNeZero : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (fI w i) j).det ≠ 0 :=
    fun w => hInfDetNeZero w
  have hFiniteDetNeZero : ∀ v ∈ T, (Matrix.of fun i j => L (fF v i) j).det ≠ 0 :=
    fun v hv =>
      ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (fF v i) j)).mp (hF.2 v hv))).ne_zero
  have hPlaceBasePos : ∀ v : FinitePlace K, 0 < finitePlaceNorm v := fun v => by
    unfold finitePlaceNorm
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have hInfiniteMulVecBound : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (fI w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (fI w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(hMinima.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((AdelicFrame.ofLinearForms L T fI fF).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((AdelicFrame.ofLinearForms L T fI fF).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (fI w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hFiniteMulVecBound : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (fF v i) j) *ᵥ x j) i) ≤ finitePlaceNorm v ^ (-(a v i : ℤ)) * 1 := by
    intro v hv i j
    rw [mul_one]
    exact (hMinima.2 j).1.2 v hv i
  have hinf := fun w : InfinitePlace K => weighted_wedge_coordinate_bound (sum_bound_card w.1)
    (fun m => Nat.cast_nonneg m) L (fI w) (hInfiniteDetNeZero w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) hLamPos (hInfiniteMulVecBound w) (Real.exp_pos h₁).le
    (fun r l => (infinite_place_le_house2 w _).trans (hL r l).2) hk.le hOmegaNeZero y hDotZeroTransfer I
  choose wIndex hInfiniteMinorNe hInfiniteWedgeBound using hinf
  have hfin := fun (v : FinitePlace K) (hv : v ∈ T) => weighted_wedge_coordinate_bound
    (sum_bound_one_of_ultrametric v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (fF v)
    (hFiniteDetNeZero v hv) x (fun i => finitePlaceNorm v ^ (-(a v i : ℤ))) (fun _ => 1)
    (fun i => zpow_pos (hPlaceBasePos v) _) (fun _ => one_pos) (hFiniteMulVecBound v hv) zero_le_one
    (fun r l => finite_place_le_one_of_is_integral4 v (hLIntegral r l)) hk.le hOmegaNeZero y
    hDotZeroTransfer I
  choose! vIndex hFiniteMinorNe hFiniteWedgeBound using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => hLamPos j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (subsetEmb n k I b))⁻¹ with hρ
  have hRhoNonneg : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (hLamPos _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (hLamPos _).le))
  have hChooseCastPos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set factorialFactor : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with hDeltaPos6
  have hFactorialFactorPos : 0 < factorialFactor := by rw [hDeltaPos6]; positivity
  have hCoeffBoundPos : 0 < coeffBound := by rw [hLamPos5]; positivity
  have hInfiniteDetDeltaBound : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (fI w i) j).det ^ k * w (δ I) *
        w (frameMinorVector L (fun a => fI w (subsetEmb n k (wIndex w) a)) ⬝ᵥ ω) ≤
      factorialFactor * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * coeffBound * ρ := fun w =>
    (hInfiniteWedgeBound w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) hCoeffBoundNonneg) (mul_nonneg hFactorialFactorPos.le
        (pow_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _)))
      hRhoNonneg)
  have hFiniteDetDeltaBound : ∀ v ∈ T,
      v (Matrix.of fun i j => L (fF v i) j).det ^ k * v (δ I) *
        v (frameMinorVector L (fun a => fF v (subsetEmb n k (vIndex v) a)) ⬝ᵥ ω) ≤
      (∏ i, finitePlaceNorm v ^ (-(a v i : ℤ))) ^ k := by
    intro v hv
    have hFiniteSupYLeOne : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => finite_place_le_one_of_is_integral4 v (hyIntegral l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, finitePlaceNorm v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (hPlaceBasePos v) _).le) _
    refine (hFiniteWedgeBound v hv).trans ?_
    calc _ = (∏ i, finitePlaceNorm v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, finitePlaceNorm v ^ (-(a v i : ℤ))) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hFiniteSupYLeOne hP0
      _ = _ := mul_one _
  have hPlaceProdEstimate := place_product_le_of_local_bounds (k := k) T
    (fun w => w (Matrix.of fun i j => L (fI w i) j).det) (fun w => w (δ I))
    (fun w => w (frameMinorVector L (fun a => fI w (subsetEmb n k (wIndex w) a)) ⬝ᵥ ω))
    (fun w => factorialFactor * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * coeffBound * ρ)
    (fun v => v (Matrix.of fun i j => L (fF v i) j).det) (fun v => v (δ I))
    (fun v => v (frameMinorVector L (fun a => fF v (subsetEmb n k (vIndex v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, finitePlaceNorm v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    hInfiniteDetDeltaBound hFiniteDetDeltaBound
  have hU : (∏ w : InfinitePlace K,
        (factorialFactor * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * coeffBound * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, finitePlaceNorm v ^ (-(a v i : ℤ))) ^ k =
      factorialFactor ^ d * coeffBound ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (factorialFactor * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * coeffBound * ρ) ^ w.mult =
        (factorialFactor * coeffBound * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (factorialFactor * coeffBound * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, exp_filtration_eq_place_product]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T fI fF hF a b x lam hMinima
  have hLamProdExpBound :
      (∏ j, lam j) ^ d * Real.exp (adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * fieldHeightOverhead K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := one_le_partial_prod_of_integral hDeltaINeZero hDeltaIIntegral (house_nonneg (δ I))
      (fun w => infinite_place_le_house2 w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set detBound : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with hDenPos5
  have hOneLeDetBound : 1 ≤ detBound := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have hGroupedDetProd : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => fI w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => fF v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => fI w = γ),
          w (Matrix.of fun i j => L (fI w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => fF v = γ), v (Matrix.of fun i j => L (fF v i) j).det) *
        detBound ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have hFilteredProdNonneg : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => fI w = γ),
          w (Matrix.of fun i j => L (fI w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => fF v = γ), v (Matrix.of fun i j => L (fF v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases hFormOccurs : (Finset.univ.filter fun w => fI w = γ).Nonempty ∨
        (T.filter fun v => fF v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases hFormOccurs with ⟨w, hw⟩ | ⟨v, hv⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact hInfiniteDetNeZero w
        · rw [Finset.mem_filter] at hv
          rw [← hv.2]
          exact hFiniteDetNeZero v hv.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (hMemIffIntegral _).mp (det_mem_subring_of_entries_mem S _ fun i j =>
          (hMemIffIntegral _).mpr (hLIntegral _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ detBound := fun w =>
        (abs_det_le_factorial_bound_mul_prod (sum_bound_card w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (infinite_place_le_house2 w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [hDenPos5]))
      have h1 := one_le_partial_prod_of_integral hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => fI w = γ) (T.filter fun v => fF v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => fI w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => fI w = γ),
            w (Matrix.of fun i j => L (fI w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => fF v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => fF v = γ), v (Matrix.of fun i j => L (fF v i) j).det :=
        Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((prod_pow_mult_le_pow_finrank hOneLeDetBound _).trans_eq (by rw [hd])) hFilteredProdNonneg)
    · rw [not_or] at hFormOccurs
      rw [Finset.not_nonempty_iff_eq_empty.mp hFormOccurs.1,
        Finset.not_nonempty_iff_eq_empty.mp hFormOccurs.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ hOneLeDetBound
  have hDetProdGrouping := place_product_le_of_fiber_bounds fI T fF (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (fI w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (fF v i) j).det) hGroupedDetProd (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at hDetProdGrouping
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have hOneLeCTwo : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  have hPolyRel : 0 < relativeLogHeight ω := relativeLogHeight_pos hOmegaNeZero
  have hAffineHeightNonneg : 0 ≤ affineHeight ω :=
    affineHeight_nonneg_of_nonzero hOmegaNeZero
  have hdCastNeZero : (d : ℝ) ≠ 0 := hDPos.ne'
  have hLogHeightEq : Real.log (relativeLogHeight ω) = (d : ℝ) * affineHeight ω := by
    rw [affineHeight, hd]
    field_simp
  have hOneLeRelativeHeight : 1 ≤ relativeLogHeight ω := by
    have h0 : 0 ≤ Real.log (relativeLogHeight ω) := by
      rw [hLogHeightEq]; exact mul_nonneg hDPos.le hAffineHeightNonneg
    exact (Real.log_nonneg_iff hPolyRel).mp h0
  have hGroupedFormProd : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => fI w (subsetEmb n k (wIndex w) a)) = γ),
          infiniteNorm w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => fF v (subsetEmb n k (vIndex v) a)) = γ),
          finiteNorm v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => fI w (subsetEmb n k (wIndex w) a)) = γ),
          w (frameMinorVector L (fun a => fI w (subsetEmb n k (wIndex w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => fF v (subsetEmb n k (vIndex v) a)) = γ),
          v (frameMinorVector L (fun a => fF v (subsetEmb n k (vIndex v) a)) ⬝ᵥ ω)) *
        (c₂ ^ d * relativeLogHeight ω) := by
    intro γ
    by_cases hMinorOccurs : (Finset.univ.filter fun w =>
        (fun a => fI w (subsetEmb n k (wIndex w) a)) = γ).Nonempty ∨
        (T.filter fun v => (fun a => fF v (subsetEmb n k (vIndex v) a)) = γ).Nonempty
    · have hFormDotOmegaNeZero : frameMinorVector L γ ⬝ᵥ ω ≠ 0 := by
        rcases hMinorOccurs with ⟨w, hw⟩ | ⟨v, hv⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact hInfiniteMinorNe w
        · rw [Finset.mem_filter] at hv
          rw [← hv.2]
          exact hFiniteMinorNe v hv.1
      have hInfiniteDotBound : ∀ w : InfinitePlace K,
          w (frameMinorVector L γ ⬝ᵥ ω) ≤ c₂ * infiniteNorm w ω := by
        intro w
        have h := sum_bound_card w.1 (Fin (n.choose k)) (fun l => frameMinorVector L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * infiniteNorm w ω)
          (mul_nonneg (by positivity) (infinite_norm_nonneg w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (hInfiniteFormBound w γ l) (infinite_place_apply_le_infiniteNorm w ω l)
              (apply_nonneg _ _) (by positivity))
        calc w (frameMinorVector L γ ⬝ᵥ ω) = w.1 (∑ l, frameMinorVector L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * infiniteNorm w ω := by rw [Fintype.card_fin, hc₂]; ring
      have hFiniteDotBound : ∀ v : FinitePlace K,
          v (frameMinorVector L γ ⬝ᵥ ω) ≤ finiteNorm v ω := by
        intro v
        have h := sum_bound_one_of_ultrametric v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => frameMinorVector L γ l * ω l) (finiteNorm v ω) (finite_norm_nonneg v ω)
          (fun l => by
            rw [map_mul]
            calc v.1 (frameMinorVector L γ l) * v.1 (ω l) ≤ 1 * finiteNorm v ω :=
                  mul_le_mul (finite_place_le_one_of_is_integral4 v
                      ((hMemIffIntegral _).mp (hFormCoordsMemS γ l)))
                    (finite_place_apply_le_finiteNorm v ω l) (apply_nonneg _ _) zero_le_one
              _ = finiteNorm v ω := one_mul _)
        calc v (frameMinorVector L γ ⬝ᵥ ω) = v.1 (∑ l, frameMinorVector L γ l * ω l) := rfl
          _ ≤ 1 * finiteNorm v ω := h
          _ = finiteNorm v ω := one_mul _
      have h1 := partial_norm_prod_le_scalar_height hOmegaNeZero hFormDotOmegaNeZero (by linarith)
        hInfiniteDotBound hFiniteDotBound
        (Finset.univ.filter fun w => (fun a => fI w (subsetEmb n k (wIndex w) a)) = γ)
        (T.filter fun v => (fun a => fF v (subsetEmb n k (vIndex v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => fI w (subsetEmb n k (wIndex w) a)) = γ),
            w (frameMinorVector L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => fI w (subsetEmb n k (wIndex w) a)) = γ),
            w (frameMinorVector L (fun a => fI w (subsetEmb n k (wIndex w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => fF v (subsetEmb n k (vIndex v) a)) = γ),
            v (frameMinorVector L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => fF v (subsetEmb n k (vIndex v) a)) = γ),
            v (frameMinorVector L (fun a => fF v (subsetEmb n k (vIndex v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((prod_pow_mult_le_pow_finrank hOneLeCTwo _).trans_eq (by rw [hd])) hPolyRel.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at hMinorOccurs
      rw [Finset.not_nonempty_iff_eq_empty.mp hMinorOccurs.1,
        Finset.not_nonempty_iff_eq_empty.mp hMinorOccurs.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeCTwo) hOneLeRelativeHeight
  have hFormProdGrouping := place_product_le_of_fiber_bounds
    (fun w => fun a => fI w (subsetEmb n k (wIndex w) a)) T
    (fun v => fun a => fF v (subsetEmb n k (vIndex v) a)) (fun w => infiniteNorm w ω)
    (fun w => w (frameMinorVector L (fun a => fI w (subsetEmb n k (wIndex w) a)) ⬝ᵥ ω))
    (fun v => finiteNorm v ω)
    (fun v => v (frameMinorVector L (fun a => fF v (subsetEmb n k (vIndex v) a)) ⬝ᵥ ω))
    hGroupedFormProd (fun w => infinite_norm_nonneg w ω) (fun v => finite_norm_nonneg v ω)
  have hOmegaPlaceEstimate := height_le_partial_prod_of_integral hOmegaNeZero hOmegaIntegral T
  have hLamRatioPos : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (hLamPos _) (hLamPos _)
  have hRhoMulRatioLeOne : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have hSelectedLamProdPos : 0 < ∏ b, lam (subsetEmb n k I b) := Finset.prod_pos fun b _ => hLamPos _
    have hl := hLamPos ⟨k - 1, by omega⟩
    have h := initial_prod_gap_le_of_noninitial hLamPos hmono hk hOneLeK hINeBase
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (subsetEmb n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos hSelectedLamProdPos hl)).mpr h
  have hDotPlaceProdNonneg : 0 ≤ (∏ w : InfinitePlace K,
        w (frameMinorVector L (fun a => fI w (subsetEmb n k (wIndex w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (frameMinorVector L (fun a => fF v (subsetEmb n k (vIndex v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (fI w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (fF v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hLamProdExpNonneg :
      0 ≤ (∏ j, lam j) ^ d * Real.exp (adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b) := by
    positivity
  have hCombinedProdEstimate := log_bound_of_product_estimates hPolyRel hLamRatioPos
    hFactorialFactorPos hCoeffBoundPos hRhoNonneg hLamProdExpNonneg (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < detBound) hDotPlaceProdNonneg hD0
    hOmegaPlaceEstimate hFormProdGrouping hΔ hDetProdGrouping
    (hPlaceProdEstimate.trans_eq hU) hLamProdExpBound hRhoMulRatioLeOne
  rw [Real.log_exp] at hCombinedProdEstimate
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hCombinedProdEstimate
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (fI w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := filtration_log_terms_le hk.le hR1 hh₁
  rw [← hDeltaPos6, ← hLamPos5, ← hc₂, ← hDenPos5] at hconst
  have hs : 1 + h₁ ≤ fieldHeightOverhead K h₁ := by unfold fieldHeightOverhead; linarith
  have hConstNonneg : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have hdMulConstLe := mul_le_mul_of_nonneg_left hconst hDPos.le
  have hdMulScaledLe := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hConstNonneg) hDPos.le
  have hRPowKLeRPowN : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have hPowMulHeightLe := mul_le_mul_of_nonneg_right hRPowKLeRPowN (mul_nonneg hDPos.le hAffineHeightNonneg)
  have hCThreeHeightNonneg : 0 ≤ (C₃ n R d : ℝ) * fieldHeightOverhead K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold fieldHeightOverhead; linarith)
  have hOneLeDReal : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have hkLeDMulN : (k : ℝ) ≤ d * n := by
    have hkCastLeN : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := hkCastLeN
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right hOneLeDReal (Nat.cast_nonneg n)
  have hkMulHeightLe := mul_le_mul_of_nonneg_right hkLeDMulN hCThreeHeightNonneg
  have hGapCast := hGapLe
  push_cast [augmentedProductConst] at hGapCast
  have hdMulGapLt := mul_lt_mul_of_pos_left hGapCast hDPos
  have hdMulHeightNonneg := mul_nonneg hDPos.le hAffineHeightNonneg
  rw [hLogHeightEq] at hCombinedProdEstimate
  linarith [hCombinedProdEstimate, hdMulConstLe, hdMulScaledLe, hPowMulHeightLe, hkMulHeightLe,
    hdMulGapLt, hdMulHeightNonneg]

end ExceptionalGapCriterionSection

/-! ## Galois Closure Discriminant Bound (`P.M63685`) -/

section GaloisClosureDiscriminantBoundSection

section Discr

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M63685 · lines 18–60
private theorem abs_discr_le_of_integral_basis_entries (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) : |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let b₁ := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  have hint : ∀ i j, IsIntegral ℤ (b₁.toMatrix b i j) := by
    intro i j
    obtain ⟨y, hy⟩ : ∃ y : 𝓞 K, algebraMap (𝓞 K) K y = b j := ⟨⟨b j, hb j⟩, rfl⟩
    rw [Basis.toMatrix_apply, ← hy, Basis.repr_reindex_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det fun i j => hint i j)
  have heq : Algebra.discr ℚ b = (b₁.toMatrix b).det ^ 2 * (discr K : ℚ) := by
    conv_lhs => rw [← b₁.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [heq, ← hr, map_zero]
    ring
  rw [heq, ← hr, abs_mul, abs_pow]
  have h1 : (1 : ℚ) ≤ |algebraMap ℤ ℚ r| ^ 2 := by
    rw [eq_intCast, ← Int.cast_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hr0)
  nlinarith [abs_nonneg (discr K : ℚ)]

private theorem abs_discr_le_factorial_pow_bound (b : Basis ι ℚ K) {X : ℝ}
    (hX : ∀ (φ : K →ₐ[ℚ] ℂ) (i : ι), ‖φ (b i)‖ ≤ X) :
    |(Algebra.discr ℚ b : ℝ)| ≤ ((Fintype.card ι).factorial * X ^ Fintype.card ι) ^ 2 := by
  classical
  have hcard : Fintype.card ι = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, finrank_eq_card_basis b]
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  let abv : AbsoluteValue ℂ ℝ := IsAbsoluteValue.toAbsoluteValue (fun z : ℂ => ‖z‖)
  have hDetNormBound : ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ≤
      (Fintype.card ι).factorial • X ^ Fintype.card ι :=
    Matrix.det_le (abv := abv) fun i j => hX _ _
  have h2 : |(Algebra.discr ℚ b : ℝ)| = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ^ 2 := by
    rw [← norm_pow, ← h, eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h2]
  rw [nsmul_eq_mul] at hDetNormBound
  gcongr

end Discr

-- Project 11 · P.M63685 · lines 63–140
private def boundedMonomialSet (R : Finset ℂ) (n : ℕ) : Set ℂ :=
  {x | ∃ e : ℂ → ℕ, (∀ r ∈ R, e r < n) ∧ ∏ r ∈ R, r ^ e r = x}

private theorem pow_natDegree_mem_span_lower_powers {p : ℚ[X]} (hp : p.Monic) {r : ℂ}
    (hr : aeval r p = 0) :
    r ^ p.natDegree ∈ Submodule.span ℚ (Set.range fun i : Fin p.natDegree => r ^ (i : ℕ)) := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul,
    add_eq_zero_iff_eq_neg'] at hr
  rw [hr]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩))

private theorem mul_root_mem_span_bounded_monomials {p : ℚ[X]} (hp : p.Monic) {R : Finset ℂ}
    (hR : ∀ r ∈ R, aeval r p = 0) {r : ℂ} (hr : r ∈ R) {v : ℂ}
    (hWitness : v ∈ Submodule.span ℚ (boundedMonomialSet R p.natDegree)) :
    r * v ∈ Submodule.span ℚ (boundedMonomialSet R p.natDegree) := by
  classical
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    have key : ∀ k < p.natDegree,
        r ^ k * ∏ s ∈ R.erase r, s ^ e s ∈ boundedMonomialSet R p.natDegree := by
      intro k hk
      refine ⟨Function.update e r k, fun s hs => ?_, ?_⟩
      · by_cases h : s = r
        · subst h
          simpa using hk
        · rw [Function.update_of_ne h]
          exact he s hs
      · rw [← Finset.mul_prod_erase R _ hr, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun s hs => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [← Finset.mul_prod_erase R _ hr, ← mul_assoc, ← pow_succ']
    rcases (Nat.succ_le_of_lt (he r hr)).lt_or_eq with h | h
    · exact Submodule.subset_span (key _ h)
    · rw [Nat.succ_eq_add_one] at h
      rw [h]
      have hmem := Submodule.mem_map_of_mem
        (f := LinearMap.mulRight ℚ (∏ s ∈ R.erase r, s ^ e s))
        (pow_natDegree_mem_span_lower_powers hp (hR r hr))
      rw [← Submodule.span_image] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact key i i.2
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul q x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ q hx

private theorem adjoin_le_span_bounded_monomials {p : ℚ[X]} (hp : p.Monic) {R : Finset ℂ}
    (hR : ∀ r ∈ R, aeval r p = 0) {x : ℂ} (hx : x ∈ Algebra.adjoin ℚ (R : Set ℂ)) :
    x ∈ Submodule.span ℚ (boundedMonomialSet R p.natDegree) := by
  have h1 : (1 : ℂ) ∈ Submodule.span ℚ (boundedMonomialSet R p.natDegree) := by
    refine Submodule.subset_span ⟨fun _ => 0, fun r hr => ?_, by simp⟩
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := hR r hr
    rw [hp.natDegree_eq_zero.1 h0, map_one] at this
    exact one_ne_zero this
  suffices H : ∀ v ∈ Submodule.span ℚ (boundedMonomialSet R p.natDegree),
      x * v ∈ Submodule.span ℚ (boundedMonomialSet R p.natDegree) by
    simpa using H 1 h1
  induction hx using Algebra.adjoin_induction with
  | mem r hr => exact fun v hWitness => mul_root_mem_span_bounded_monomials hp hR hr hWitness
  | algebraMap q =>
    intro v hWitness
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ q hWitness
  | add x y _ _ hx hy =>
    intro v hWitness
    rw [add_mul]
    exact add_mem (hx v hWitness) (hy v hWitness)
  | mul x y _ _ hx hy =>
    intro v hWitness
    rw [mul_assoc]
    exact hx _ (hy v hWitness)

-- Project 11 · P.M63685 · lines 142–356
theorem galois_closure_bound : GaloisClosureBound galoisDiscrConst := by
  intro d F _ _ hd σ
  classical
  obtain ⟨a, hASpec, hH⟩ := exists_primitive_integral_element_bound (K := F)
  set H : ℝ := Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 with hHDef
  set p : ℚ[X] := minpoly ℚ (a : F) with hpDef
  have hPMonic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hpd : p.natDegree = d := hASpec.trans hd
  have hp0 : p ≠ 0 := hPMonic.ne_zero
  have hsep : p.Separable := Algebra.IsSeparable.isSeparable ℚ (a : F)
  have hsplit : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  set R : Finset ℂ := (p.aroots ℂ).toFinset with hRDef
  have hRootSetEq : p.rootSet ℂ = (R : Set ℂ) := by rw [rootSet_def]
  have hMemRootIff : ∀ z : ℂ, z ∈ R ↔ aeval z p = 0 := by
    intro z
    rw [← Finset.mem_coe, ← hRootSetEq, mem_rootSet]
    exact ⟨fun h => h.2, fun h => ⟨hp0, h⟩⟩
  have hAevalRootZero : ∀ r ∈ R, aeval r p = 0 := fun r hr => (hMemRootIff r).1 hr
  have hconj : ∀ r ∈ R, ∃ φ : F →+* ℂ, φ a = r := by
    intro r hr
    have h : r ∈ p.rootSet ℂ := by rw [hRootSetEq]; exact hr
    rw [hpDef, ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly] at h
    exact h
  have hOneLeH : (1 : ℝ) ≤ H := by
    have h0 : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F := by positivity
    linarith
  have hRootNormBound : ∀ r ∈ R, ‖r‖ ≤ H := by
    intro r hr
    obtain ⟨φ, rfl⟩ := hconj r hr
    have h := hH (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h
  have hRootIntegral : ∀ r ∈ R, IsIntegral ℤ r := by
    intro r hr
    obtain ⟨φ, rfl⟩ := hconj r hr
    exact a.isIntegral_coe.map φ.toIntAlgHom
  have hCardRLeD : R.card ≤ d := by
    rw [← hpd]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' (p.map (algebraMap ℚ ℂ))).trans natDegree_map_le)
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have hSplittingField : IsSplittingField ℚ M p := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M p
  have : NumberField M := NumberField.mk
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field hsep
  have hRootMemM : ∀ r ∈ R, r ∈ M := fun r hr =>
    IntermediateField.subset_adjoin ℚ _ (by rw [hRootSetEq]; exact hr)
  have hσ : ∀ x : F, σ x ∈ M := by
    intro x
    have hx : x ∈ ℚ⟮(a : F)⟯ := by
      rw [(Field.primitive_element_iff_minpoly_natDegree_eq (F := ℚ) (a : F)).2 hASpec]
      exact IntermediateField.mem_top
    have h2 : σ.toRatAlgHom x ∈ (ℚ⟮(a : F)⟯).map σ.toRatAlgHom :=
      (IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    refine (IntermediateField.adjoin_simple_le_iff.2 ?_) h2
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet]
    exact ⟨hp0, by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have hFinrankLeFactorial : finrank ℚ M ≤ d.factorial := by
    have : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨hsplit⟩
    rw [(IsSplittingField.algEquiv M p).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable hsep]
    calc Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet ℂ)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p ℂ)
      _ = (Nat.card (p.rootSet ℂ)).factorial := Nat.card_perm
      _ ≤ d.factorial := Nat.factorial_le (by
          rw [hRootSetEq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
          exact hCardRLeD)
  let ι : F →+* M := σ.codRestrict M hσ
  let τ : M →+* ℂ := (IntermediateField.val M).toRingHom
  refine ⟨M, inferInstance, inferInstance, inferInstance, ι, τ, ?_, hFinrankLeFactorial, ?_⟩
  · ext x
    rfl
  set S : Set M := {y | (y : ℂ) ∈ boundedMonomialSet R d} with hS4
  have hMonomialMemM : ∀ x ∈ boundedMonomialSet R d, x ∈ M := by
    rintro _ ⟨e, -, rfl⟩
    exact prod_mem fun r hr => pow_mem (hRootMemM r hr) _
  have hMemMonomialSpan : ∀ x : M, (x : ℂ) ∈ Submodule.span ℚ (boundedMonomialSet R d) := by
    intro x
    have hx : (x : ℂ) ∈ (IntermediateField.adjoin ℚ (p.rootSet ℂ)).toSubalgebra := x.2
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun r hr => ⟨p, hp0, (mem_rootSet.1 hr).2⟩), hRootSetEq] at hx
    have h := adjoin_le_span_bounded_monomials hPMonic hAevalRootZero hx
    rwa [hpd] at h
  have himage : ((IntermediateField.val M).toLinearMap) '' S = boundedMonomialSet R d := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hMonomialMemM y hy⟩, hy, rfl⟩
  have htop : Submodule.span ℚ S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hMemMonomialSpan x
    rw [← himage, Submodule.span_image] at hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx
    rwa [show y = x from Subtype.ext hyx] at hy
  obtain ⟨T, hTS, hTLinearIndependent, hTSpan⟩ := exists_linearIndependent ℚ S
  have hTopLeSpan : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : T → M)) := by
    rw [Subtype.range_coe, hTLinearIndependent, htop]
  let b := Basis.mk hTSpan hTopLeSpan
  have : Finite T := Module.Finite.finite_basis b
  let _ : Fintype T := Fintype.ofFinite T
  have hBasisMemMonomials : ∀ i, ((b i : M) : ℂ) ∈ boundedMonomialSet R d := by
    intro i
    rw [Basis.mk_apply]
    exact hTS i.2
  have hExistsExponents : ∀ t : M, (t : ℂ) ∈ boundedMonomialSet R d → ∃ e : ℂ → ℕ, (∀ r ∈ R, e r < d) ∧
      t = ∏ r ∈ R.attach, (⟨r.1, hRootMemM r.1 r.2⟩ : M) ^ e r.1 := by
    rintro t ⟨e, he, het⟩
    refine ⟨e, he, Subtype.val_injective ?_⟩
    change (t : ℂ) = (IntermediateField.val M) _
    rw [map_prod, ← het, ← Finset.prod_attach R]
    simp only [map_pow]
    rfl
  have hRootIntegralInM : ∀ r (hr : r ∈ R), IsIntegral ℤ (⟨r, hRootMemM r hr⟩ : M) := fun r hr =>
    (isIntegral_algHom_iff (x := (⟨r, hRootMemM r hr⟩ : M)) ((IntermediateField.val M).restrictScalars ℤ)
      Subtype.val_injective).1 (hRootIntegral r hr)
  have hEmbeddingRootMem : ∀ (φ : M →ₐ[ℚ] ℂ) (r : ℂ) (hr : r ∈ R), φ ⟨r, hRootMemM r hr⟩ ∈ R := by
    intro φ r hr
    have h0 : aeval (⟨r, hRootMemM r hr⟩ : M) p = 0 := by
      apply Subtype.val_injective
      change (IntermediateField.val M) (aeval _ p) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact hAevalRootZero r hr
    rw [hMemRootIff, Polynomial.aeval_algHom_apply, h0, map_zero]
  have hBasisIntegral : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    obtain ⟨e, -, he⟩ := hExistsExponents _ (hBasisMemMonomials i)
    rw [he]
    exact IsIntegral.prod _ fun r _ => (hRootIntegralInM r.1 r.2).pow _
  have hEmbeddingNormBound : ∀ (φ : M →ₐ[ℚ] ℂ) (i : T), ‖φ (b i)‖ ≤ H ^ (d * d) := by
    intro φ i
    obtain ⟨e, he, hbe⟩ := hExistsExponents _ (hBasisMemMonomials i)
    rw [hbe, map_prod, norm_prod]
    calc ∏ r ∈ R.attach, ‖φ ((⟨r.1, hRootMemM r.1 r.2⟩ : M) ^ e r.1)‖ ≤ ∏ _r ∈ R.attach, H ^ d := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
          rw [map_pow, norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg _) (hRootNormBound _ (hEmbeddingRootMem φ r.1 r.2)) _).trans
            (pow_le_pow_right₀ hOneLeH (he r.1 r.2).le)
      _ = H ^ (d * R.card) := by rw [Finset.prod_const, Finset.card_attach, ← pow_mul]
      _ ≤ H ^ (d * d) := pow_le_pow_right₀ hOneLeH (Nat.mul_le_mul_left d hCardRLeD)
  have hN : Fintype.card T ≤ d.factorial := by
    rw [← finrank_eq_card_basis b]
    exact hFinrankLeFactorial
  have hD : |(discr M : ℝ)| ≤
      ((Fintype.card T).factorial * (H ^ (d * d)) ^ Fintype.card T) ^ 2 := by
    have h1 : |(discr M : ℝ)| ≤ |(Algebra.discr ℚ b : ℝ)| := by
      have h := (Rat.cast_le (K := ℝ)).2 (abs_discr_le_of_integral_basis_entries b hBasisIntegral)
      simpa [Rat.cast_abs] using h
    exact h1.trans (abs_discr_le_factorial_pow_bound b hEmbeddingNormBound)
  set N := Fintype.card T with hNSpec
  set L := Real.log |(discr F : ℝ)| with hLDef
  have hOneLeAbsDiscrF : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ L := Real.log_nonneg hOneLeAbsDiscrF
  have hAbsDiscrMPos : 0 < |(discr M : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast discr_ne_zero M
  have hLogHBound : Real.log H ≤ (d + 2) * (1 + L) := by
    have hs : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hOneLeAbsDiscrF
    have hHBound : H ≤ 2 ^ (d + 2) * Real.sqrt |(discr F : ℝ)| := by
      rw [hHDef, hd, pow_add]
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
      nlinarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc Real.log H ≤ Real.log (2 ^ (d + 2) * Real.sqrt |(discr F : ℝ)|) :=
          Real.log_le_log (by linarith) hHBound
      _ = (d + 2) * Real.log 2 + L / 2 := by
          rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hs).ne', Real.log_pow,
            Real.log_sqrt (abs_nonneg _)]
          push_cast
          ring
      _ ≤ (d + 2) * (1 + L) := by nlinarith
  have hLogFactorialLeSq : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Real.log (N.factorial : ℝ) ≤ Real.log ((N : ℝ) ^ N) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hHNeZero : H ≠ 0 := (zero_lt_one.trans_le hOneLeH).ne'
  have hLogDiscrMBound : Real.log |(discr M : ℝ)| ≤
      2 * Real.log (N.factorial : ℝ) + 2 * ((N : ℝ) * (d * d)) * Real.log H := by
    calc Real.log |(discr M : ℝ)| ≤ Real.log (((N.factorial : ℝ) * (H ^ (d * d)) ^ N) ^ 2) :=
          Real.log_le_log hAbsDiscrMPos hD
      _ = _ := by
          rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ (pow_ne_zero _ hHNeZero)),
            Real.log_pow, Real.log_pow]
          push_cast
          ring
  have hNLeFactorial : (N : ℝ) ≤ d.factorial := by exact_mod_cast hN
  have hA : (N : ℝ) ^ 2 ≤ (d.factorial : ℝ) ^ 2 * (1 + L) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hNLeFactorial 2
    nlinarith [sq_nonneg (d.factorial : ℝ)]
  have hB : 2 * ((N : ℝ) * (d * d)) * Real.log H ≤
      2 * ((N : ℝ) * (d * d)) * ((d + 2) * (1 + L)) :=
    mul_le_mul_of_nonneg_left hLogHBound (by positivity)
  have hC : (N : ℝ) * (d * d) * ((d + 2) * (1 + L)) ≤
      (d.factorial : ℝ) * (d * d) * ((d + 2) * (1 + L)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNLeFactorial (by positivity))
      (mul_nonneg (by positivity) (by linarith))
  have hgoal : (galoisDiscrConst d : ℝ) * (1 + L) =
      2 * (d.factorial : ℝ) ^ 2 * (1 + L) +
        2 * ((d.factorial : ℝ) * (d * d) * ((d + 2) * (1 + L))) := by
    simp only [galoisDiscrConst]
    push_cast
    ring
  rw [hgoal]
  nlinarith

end GaloisClosureDiscriminantBoundSection

end EffectiveSubspaceReading
