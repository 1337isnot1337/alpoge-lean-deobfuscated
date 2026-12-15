/- Reading edition
Removes finitely many base points by adjoining linear factors to the defining polynomial
and verifies preservation of finite covering, regularity and cusp nonvanishing properties.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

variable {E : Type}

private def extendDiscriminant (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) : MvPolynomial (Fin 1) ℂ :=
  Δ * ∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b)

private def removeBasePoints (C : BranchedDomain E 1) (F : Finset ℂ) : BranchedDomain E 1 :=
  ⟨{x ∈ C.Ω | C.p x 0 ∉ (F : Set ℂ)}, C.p, extendDiscriminant C.Δ F⟩

private theorem eval_extendDiscriminant (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) (s : ComplexVec 1) :
    MvPolynomial.eval s (extendDiscriminant Δ F) = MvPolynomial.eval s Δ * ∏ b ∈ F, (s 0 - b) := by
  simp [extendDiscriminant, map_prod]

private theorem eval_extendDiscriminant_ne_zero_iff {Δ : MvPolynomial (Fin 1) ℂ} {F : Finset ℂ} {s : ComplexVec 1} :
    MvPolynomial.eval s (extendDiscriminant Δ F) ≠ 0 ↔ MvPolynomial.eval s Δ ≠ 0 ∧ s 0 ∉ (F : Set ℂ) := by
  rw [eval_extendDiscriminant, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [sub_eq_zero]

private theorem linear_factor_ne_zero2 (b : ℂ) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => b + 1) h
  simp at this

private theorem one_le_totalDegree_linear_factor (b : ℂ) :
    1 ≤ (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ).totalDegree := by
  by_contra h
  have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp (not_le.mp h))
  have h1 := congrArg (MvPolynomial.eval fun _ => b) h0
  have h2 := congrArg (MvPolynomial.eval fun _ => b + 1) h0
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self] at h1 h2
  rw [← h1] at h2
  simp at h2

private theorem linear_product_degree_and_ne_zero (F : Finset ℂ) :
    F.card ≤ (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree ∧
      (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb,
      MvPolynomial.totalDegree_mul_of_isDomain (linear_factor_ne_zero2 b) ih.2]
    exact ⟨by have := one_le_totalDegree_linear_factor b; omega, mul_ne_zero (linear_factor_ne_zero2 b) ih.2⟩

private def removedDomainHomeomorph (C : BranchedDomain E 1) (F : Finset ℂ) [TopologicalSpace E] :
    (removeBasePoints C F).Ω ≃ₜ (C.Ω.domRestrict C.p ⁻¹' {ξ : ComplexVec 1 | ξ 0 ∉ (F : Set ℂ)}) where
  toFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem fiber_removeBasePoints (C : BranchedDomain E 1) (F : Finset ℂ) {s : ComplexVec 1} (hs : s 0 ∉ (F : Set ℂ)) :
    (removeBasePoints C F).stableLead s = C.stableLead s := by
  ext x
  simp only [BranchedDomain.stableLead, removeBasePoints, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, -⟩, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨hx, hs⟩, rfl⟩

private theorem weight_condition_removeBasePoints_iff (C : BranchedDomain E 1) (F : Finset ℂ) (φ : E → ℝ) (δ : ℝ) :
    (removeBasePoints C F).HasLogarithmicFiberSumGrowth φ δ ↔ C.HasLogarithmicFiberSumGrowth φ δ := by
  constructor
  · rintro ⟨a, c, h⟩
    let v : ComplexVec 1 → ℝ := fun s => |∑ᶠ x ∈ C.stableLead s, φ x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + normSq2 s)|
    have hSumNonneg : 0 ≤ ∑ b ∈ F, v fun _ => b := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨a, |c| + ∑ b ∈ F, v fun _ => b, fun s hs hsa => ?_⟩
    by_cases hsF : s 0 ∈ (F : Set ℂ)
    · have hs' : s = fun _ => s 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have : v s ≤ ∑ b ∈ F, v fun _ => b := by
        rw [hs']
        exact Finset.single_le_sum (f := fun b => v fun _ => b) (fun _ _ => abs_nonneg _) hsF
      have hc := abs_nonneg c
      exact (le_add_of_nonneg_left hc).trans' this
    · have := h s (eval_extendDiscriminant_ne_zero_iff.mpr ⟨hs, hsF⟩) hsa
      rw [fiber_removeBasePoints C F hsF] at this
      linarith [le_abs_self c]
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, fun s hs hsa => ?_⟩
    obtain ⟨hs1, hS2⟩ := eval_extendDiscriminant_ne_zero_iff.mp hs
    rw [fiber_removeBasePoints C F hS2]
    exact h s hs1 hsa

variable [TopologicalSpace E]

private theorem finite_cover_removeBasePoints {C : BranchedDomain E 1} (hC : C.IsFiniteCover) (F : Finset ℂ) :
    (removeBasePoints C F).IsFiniteCover := by
  obtain ⟨hΔ, hDegree, hcov, hfin⟩ := hC
  refine ⟨mul_ne_zero hΔ (linear_product_degree_and_ne_zero F).2, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxF⟩
    exact eval_extendDiscriminant_ne_zero_iff.mpr ⟨hDegree x hx, hxF⟩
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := eval_extendDiscriminant_ne_zero_iff.mp hξ
    have hW : IsOpen {ξ : ComplexVec 1 | ξ 0 ∉ (F : Set ℂ)} :=
      (F.finite_toSet.isClosed.preimage (continuous_apply (0 : Fin 1) :
        Continuous fun ξ : ComplexVec 1 => ξ 0)).isOpen_compl
    exact ((((hcov ξ h1).restrictPreimage _ h2).subtypeVal_comp _ hW).comp_homeomorph
      (removedDomainHomeomorph C F)).to_isEvenlyCovered_preimage
  · intro ξ
    exact (hfin ξ).subset fun x hx => ⟨hx.1.1, hx.2⟩

private theorem norm_sub_le_quadratic_growth (t b : ℂ) : ‖t - b‖ ≤ (1 + ‖b‖) * (1 + ‖t‖ ^ 2) := by
  have h1 := norm_sub_le t b
  have h2 : ‖t‖ ≤ 1 + ‖t‖ ^ 2 := by nlinarith [sq_nonneg (‖t‖ - 1), norm_nonneg t]
  nlinarith [norm_nonneg b, norm_nonneg t, sq_nonneg ‖t‖]

private theorem regular_function_removeBasePoints {C : BranchedDomain E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {f : E → ℂ}
    (hf : C.IsRegularFunction f) : (removeBasePoints C F).IsRegularFunction f := by
  obtain ⟨hBound, a, K, hK⟩ := hf
  refine ⟨fun O σ hσ => hBound O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1.1, (hσ.2.2 ξ hξ).2⟩⟩, a,
    K * (∏ b ∈ F, (1 + ‖b‖)) ^ a, fun x hx => ?_⟩
  have hN : normSq2 (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [normSq2]
  have hP : 0 ≤ ∏ b ∈ F, (1 + ‖b‖) := Finset.prod_nonneg fun b _ => by positivity
  have hProdBound : ∏ b ∈ F, ‖C.p x 0 - b‖ ≤ (∏ b ∈ F, (1 + ‖b‖)) * (1 + normSq2 (C.p x)) ^ F.card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hN ▸ norm_sub_le_quadratic_growth _ _
  have hDegLe : a * (C.Δ.totalDegree + 1) + a * F.card ≤ a * ((removeBasePoints C F).Δ.totalDegree + 1) := by
    have : (removeBasePoints C F).Δ.totalDegree = C.Δ.totalDegree +
        (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hΔ (linear_product_degree_and_ne_zero F).2
    rw [← mul_add, this]
    exact Nat.mul_le_mul_left a (by have := (linear_product_degree_and_ne_zero F).1; omega)
  have h1 := hK x hx.1
  have hpos : 0 < 1 + normSq2 (C.p x) := by rw [hN]; positivity
  have hK0 : 0 ≤ K := by
    have := (mul_nonneg (pow_nonneg (norm_nonneg _) a) (norm_nonneg (f x))).trans h1
    exact nonneg_of_mul_nonneg_left this (pow_pos hpos _)
  calc ‖MvPolynomial.eval ((removeBasePoints C F).p x) (removeBasePoints C F).Δ‖ ^ a * ‖f x‖
      = (‖MvPolynomial.eval (C.p x) C.Δ‖ ^ a * ‖f x‖) * (∏ b ∈ F, ‖C.p x 0 - b‖) ^ a := by
        change ‖MvPolynomial.eval (C.p x) (extendDiscriminant C.Δ F)‖ ^ a * ‖f x‖ = _
        rw [eval_extendDiscriminant, norm_mul, norm_prod, mul_pow]
        ring
    _ ≤ (K * (1 + normSq2 (C.p x)) ^ (a * (C.Δ.totalDegree + 1))) *
          ((∏ b ∈ F, (1 + ‖b‖)) * (1 + normSq2 (C.p x)) ^ F.card) ^ a :=
        mul_le_mul h1 (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hProdBound a)
          (pow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) a) (mul_nonneg hK0 (pow_nonneg hpos.le _))
    _ = K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + normSq2 (C.p x)) ^ (a * (C.Δ.totalDegree + 1) + a * F.card) := by
        rw [mul_pow, ← pow_mul, pow_add]
        ring
    _ ≤ K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + normSq2 (C.p x)) ^ (a * ((removeBasePoints C F).Δ.totalDegree + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (le_add_of_nonneg_right (by rw [hN]; positivity)) hDegLe) (mul_nonneg hK0 (pow_nonneg hP a))

private theorem nonvanishing_removeBasePoints {C : BranchedDomain E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {φ : E → ℝ}
    (hφ : C.IsAdmissibleFunction φ) : (removeBasePoints C F).IsAdmissibleFunction φ :=
  Submodule.span_mono (fun _ hB => by
    obtain ⟨r, W, hW, hpos⟩ := hB
    exact ⟨r, W, fun i => regular_function_removeBasePoints hΔ F (hW i), fun x hx => hpos x hx.1⟩) hφ

theorem finite_fiber_removal_of_box_estimates : FiniteFiberRemovalFromBoxEstimates := by
  intro _ X _ C B hC hB
  obtain ⟨F, rfl⟩ := hB.exists_finset_coe
  exact ⟨extendDiscriminant C.Δ F, finite_cover_removeBasePoints hC F, fun f hf => regular_function_removeBasePoints hC.1 F hf,
    fun φ hφ => ⟨nonvanishing_removeBasePoints hC.1 F hφ, congrArg sSup (Set.ext fun δ => weight_condition_removeBasePoints_iff C F φ δ)⟩⟩

end ArithmeticCore.MilnorWood2.Order
