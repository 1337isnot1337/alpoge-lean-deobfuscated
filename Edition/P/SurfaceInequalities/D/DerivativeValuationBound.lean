/- Reading edition
Shows ρ·ν(Dp) ≤ ν(p) for polynomials and elements of k(x) under a cone-metric valuation,
then assembles an integral scaling gradient bound from imported prerequisites.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.DerivativeValuationBound

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem radius_mul_valuation_deriv_aeval_le (hP : GaussNormProperties2) (X : Frame k K) (β : Valuation k ℝ≥0) (c : k) {ρ : ℝ} (hρ : 0 < ρ)
    (ν : Valuation K ℝ≥0) (hν : IsGaussValuationAt β X.x c ρ ν) (p : k[X]) :
    ρ * (ν (X.D (aeval X.x p)) : ℝ) ≤ ν (aeval X.x p) := by
  have h1 : X.D (aeval X.x p) = aeval X.x (derivative p) := by
    rw [Derivation.map_aeval, X.hD, smul_eq_mul, mul_one]
  rw [h1, hν (derivative p), hν p]
  have := (hP k β c ρ hρ).exists_dualising_nodal_derivation2 p
  linarith

theorem radius_mul_valuation_deriv_le_of_mem_adjoin (hP : GaussNormProperties2) (X : Frame k K) (β : Valuation k ℝ≥0) (c : k) {ρ : ℝ} (hρ : 0 < ρ)
    (ν : Valuation K ℝ≥0) (hν : IsGaussValuationAt β X.x c ρ ν) (a : K) (ha : a ∈ k⟮X.x⟯) :
    ρ * (ν (X.D a) : ℝ) ≤ ν a := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  set P := aeval X.x r
  set Q := aeval X.x s
  by_cases hQ : Q = 0
  · simp [hQ]
  have hNuQPos : (0 : ℝ) < ν Q := by
    have : ν Q ≠ 0 := (Valuation.ne_zero_iff ν).2 hQ
    exact_mod_cast pos_iff_ne_zero.2 this
  have hD : X.D (P / Q) * Q = X.D P - P / Q * X.D Q := by
    have h := X.D.leibniz (P / Q) Q
    rw [div_mul_cancel₀ P hQ] at h
    rw [h, smul_eq_mul, smul_eq_mul]
    ring
  have hPQ := radius_mul_valuation_deriv_aeval_le hP X β c hρ ν hν r
  have hDerivBound := radius_mul_valuation_deriv_aeval_le hP X β c hρ ν hν s
  have key : (ν (X.D (P / Q)) : ℝ) * ν Q ≤ max (ν (X.D P) : ℝ) ((ν (P / Q) : ℝ) * ν (X.D Q)) := by
    have := ν.map_sub (X.D P) (P / Q * X.D Q)
    rw [← hD, ν.map_mul, ν.map_mul] at this
    exact_mod_cast this
  have hNuPEq : (ν P : ℝ) = ν (P / Q) * ν Q := by
    rw [← NNReal.coe_mul, ← ν.map_mul, div_mul_cancel₀ P hQ]
  have h2 : ρ * (ν (X.D (P / Q)) : ℝ) * ν Q ≤ ν (P / Q) * ν Q := by
    calc ρ * (ν (X.D (P / Q)) : ℝ) * ν Q = ρ * ((ν (X.D (P / Q)) : ℝ) * ν Q) := by ring
      _ ≤ ρ * max (ν (X.D P) : ℝ) ((ν (P / Q) : ℝ) * ν (X.D Q)) :=
          mul_le_mul_of_nonneg_left key hρ.le
      _ = max (ρ * ν (X.D P)) ((ν (P / Q) : ℝ) * (ρ * ν (X.D Q))) := by
          rw [mul_max_of_nonneg _ _ hρ.le]
          congr 1
          ring
      _ ≤ ν (P / Q) * ν Q := by
          apply max_le
          · rw [← hNuPEq]
            exact hPQ
          · exact mul_le_mul_of_nonneg_left hDerivBound (by positivity)
  exact le_of_mul_le_mul_right h2 hNuQPos

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.DerivativeValuationBound

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal

theorem integral_scaling_gradient_holds : ShiftChainConditionReduction := by
  intro hC hE hP hO hW k K _ _ _ hKHyp X s b hb β N hN c ρ hρ ν hν u
  obtain ⟨_, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := hKHyp.charZero3
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨w, hw⟩ := hE K (AlgebraicClosure K) ν
  obtain ⟨A, hA, -⟩ := hC.setupA K (AlgebraicClosure K) (X.D.restrictScalars ℤ)
  let f : k⟮X.x⟯ →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp (algebraMap k⟮X.x⟯ K)
  have hf : ∀ y : k⟮X.x⟯, f y = algebraMap K (AlgebraicClosure K) (y : K) := fun _ => rfl
  have hu : IsIntegral k⟮X.x⟯ u := IsIntegral.of_finite k⟮X.x⟯ u
  let q : f.fieldRange[X] := (minpoly k⟮X.x⟯ u).map f.rangeRestrictField
  have hqm : q.Monic := (minpoly.monic hu).map _
  have hq : aeval (algebraMap K (AlgebraicClosure K) u) q = 0 := by
    rw [aeval_def, eval₂_map]
    have : (algebraMap f.fieldRange (AlgebraicClosure K)).comp f.rangeRestrictField = f := rfl
    rw [this, show f = (algebraMap K (AlgebraicClosure K)).comp (algebraMap k⟮X.x⟯ K) from rfl,
      ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hint : IsIntegral f.fieldRange (algebraMap K (AlgebraicClosure K) u) := ⟨q, hqm, hq⟩
  have hMinpolyDegLe : (minpoly f.fieldRange (algebraMap K (AlgebraicClosure K) u)).natDegree ≤ N := by
    calc _ ≤ q.natDegree := natDegree_le_natDegree (minpoly.min _ _ hqm hq)
      _ = (minpoly k⟮X.x⟯ u).natDegree := natDegree_map _
      _ ≤ finrank k⟮X.x⟯ K := minpoly.natDegree_le u
      _ ≤ N := hN
  have hWContract : ∀ a ∈ f.fieldRange, ρ.toNNReal * w (A a) ≤ w a := by
    intro a ha
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 ha
    rw [hf, hA, hw, hw, ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hρ.le]
    exact DerivativeValuationBound.radius_mul_valuation_deriv_le_of_mem_adjoin hP X β c hρ ν hν y y.2
  have key := hW (AlgebraicClosure K) w A f.fieldRange ρ.toNNReal N hWContract _ hint hMinpolyDegLe
  have hβ : w (N.factorial : AlgebraicClosure K) = β (N.factorial : k) := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)), hw, ← map_natCast (algebraMap k K)]
    have h1 := hν (C (N.factorial : k))
    rw [aeval_C, (hP k β c ρ hρ).const] at h1
    exact_mod_cast h1
  rw [hA, hw, hw, hβ, ← NNReal.coe_le_coe] at key
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ hρ.le,
    Derivation.restrictScalars_apply] at key
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
