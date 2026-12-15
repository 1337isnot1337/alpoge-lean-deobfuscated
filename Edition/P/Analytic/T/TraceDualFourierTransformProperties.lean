/- Reading edition
Shows that trace duals of nonzero fractional ideals are nonzero fractional ideals and that
normalized Fourier transforms preserve uniform bounds and the prescribed unit-sign
transformation law.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem exists_fractional_ideal_traceDual (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) :
    ∃ M' : FractionalIdeal (𝓞 K)⁰ K, M' ≠ 0 ∧ (M' : Set K) = traceDual2 (M : Set K) := by
  classical
  refine ⟨FractionalIdeal.dual ℤ ℚ M, FractionalIdeal.dual_ne_zero ℤ ℚ hM, ?_⟩
  ext x
  simp only [SetLike.mem_coe, FractionalIdeal.mem_dual hM, traceDual2, Set.mem_ofPred_eq,
    Algebra.traceForm_apply, RingHom.mem_range, eq_comm (a := (algebraMap ℤ ℚ _))]
  refine forall₂_congr fun a _ ↦ ?_
  simp [mul_comm x a, eq_comm]

private lemma norm_exp_two_pi_mul_rat (t : ℚ) : ‖exp (2 * Real.pi * I * ((t : ℚ) : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * I * ((t : ℚ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

omit [NumberField K] in
private lemma sign_product_mul_self (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    realPlaceSignProduct A x * realPlaceSignProduct A x = 1 := by
  unfold realPlaceSignProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  unfold complexSign
  split_ifs <;> norm_num

private def mulOnSubmodule (Λ : Submodule (𝓞 K) K) (u : 𝓞 K) : Λ.toAddSubgroup →+ Λ.toAddSubgroup where
  toFun x := ⟨(u : K) * x, by simpa [Algebra.smul_def] using Λ.smul_mem u x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

private def mulOnQuotient (Λ M : Submodule (𝓞 K) K) (u : 𝓞 K) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) →+
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
  QuotientAddGroup.map _ _ (mulOnSubmodule Λ u) (by
    intro x hx
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at hx ⊢
    simpa [mulOnSubmodule, Algebra.smul_def] using M.smul_mem u hx)

omit [NumberField K] in
private lemma coe_unit_inv_mul (ε : (𝓞 K)ˣ) : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 := by
  simp

omit [NumberField K] in
private lemma coe_unit_mul_inv (ε : (𝓞 K)ˣ) : ((ε : 𝓞 K) : K) * (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
  simp

private def unitMulQuotientEquiv (Λ M : Submodule (𝓞 K) K) (ε : (𝓞 K)ˣ) :
    (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) ≃
      (Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) where
  toFun := mulOnQuotient Λ M ε
  invFun := mulOnQuotient Λ M ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      simp only [mulOnQuotient, QuotientAddGroup.map_mk]
      congr 1
      ext
      simp [mulOnSubmodule, ← mul_assoc, coe_unit_inv_mul]
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      simp only [mulOnQuotient, QuotientAddGroup.map_mk]
      congr 1
      ext
      simp [mulOnSubmodule, ← mul_assoc, coe_unit_mul_inv]

private lemma fourier_summand_eq_of_quotient_eq (Λ M : Submodule (𝓞 K) K) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (b : K) (hb : b ∈ traceDual2 (M : Set K))
    (x y : Λ.toAddSubgroup)
    (h : (x : Λ.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) = y) :
    w (y : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((y : K) * b) : ℚ) : ℂ)) =
      w (x : K) * exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((x : K) * b) : ℚ) : ℂ)) := by
  have hm : ((y : K) - x) ∈ M := by
    have h' := (QuotientAddGroup.eq).1 h
    rw [AddSubgroup.mem_addSubgroupOf] at h'
    simpa [neg_add_eq_sub] using h'
  obtain ⟨z, hz⟩ := hb _ hm
  have hy : (y : K) = x + ((y : K) - x) := by ring
  have hx : (x : K) ∈ Λ := x.2
  have hExpOne : exp (2 * Real.pi * I * ((z : ℤ) : ℂ)) = 1 := by
    rw [show 2 * Real.pi * I * ((z : ℤ) : ℂ) = (z : ℂ) * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  rw [hy, hper _ hx _ hm, add_mul, map_add, hz]
  push_cast
  rw [mul_add, Complex.exp_add, hExpOne, mul_one]

theorem norm_fourier_transform_le (Λ M : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (b : K) :
    ‖normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := by
  classical
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  unfold normalizedFourierTransform
  rcases finite_or_infinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    with hfin | hinf
  · have := Fintype.ofFinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, norm_mul, norm_inv, Complex.norm_natCast]
    have hc : (0 : ℝ) < Fintype.card ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup) := by
      exact_mod_cast Fintype.card_pos
    calc _ ≤ (Fintype.card ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
            (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
              (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℝ)⁻¹ * ∑ _r, B := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          rw [norm_mul, norm_exp_two_pi_mul_rat, mul_one]
          exact hw _
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  · simp [Nat.card_eq_zero_of_infinite, hB]

theorem fourier_transform_unit_sign (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (hMLeLambda : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (ε : (𝓞 K)ˣ) (b : K) (hb : b ∈ traceDual2 (M : Set K)) :
    normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
        ((ε : K) * b) * realPlaceSignProduct A ((ε : 𝓞 K) : K) =
      normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w b := by
  classical
  unfold normalizedFourierTransform
  rcases finite_or_infinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    with hfin | hinf
  · have := Fintype.ofFinite ((Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
      (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup)
    simp only [finsum_eq_sum_of_fintype]
    conv_rhs => rw [← (unitMulQuotientEquiv (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) ε).sum_comp]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h : ((mulOnSubmodule (Λ : Submodule (𝓞 K) K) (ε : 𝓞 K) (Quotient.out r) :
        (Λ : Submodule (𝓞 K) K).toAddSubgroup) :
          (Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
            (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
              (Λ : Submodule (𝓞 K) K).toAddSubgroup) =
        (Quotient.out (unitMulQuotientEquiv (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) ε r) :
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) := by
      rw [QuotientAddGroup.out_eq']
      conv_rhs => rw [← QuotientAddGroup.out_eq' r]
      rfl
    rw [fourier_summand_eq_of_quotient_eq (Λ : Submodule (𝓞 K) K) (M : Submodule (𝓞 K) K) w hper b hb _ _ h]
    have hs := sign_product_mul_self A ((ε : 𝓞 K) : K)
    have hw' : w (((ε : 𝓞 K) : K) * ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K)) =
        w ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K) * realPlaceSignProduct A ((ε : 𝓞 K) : K) := by
      rw [← hunit ε ((Quotient.out r : (Λ : Submodule (𝓞 K) K).toAddSubgroup) : K), mul_assoc, hs,
        mul_one]
    simp only [mulOnSubmodule, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hw', show ∀ c x : K, c * x * b = x * (c * b) from fun c x ↦ by ring]
    ring
  · simp [Nat.card_eq_zero_of_infinite]

end HeckeAnalysis

end Deduction2
