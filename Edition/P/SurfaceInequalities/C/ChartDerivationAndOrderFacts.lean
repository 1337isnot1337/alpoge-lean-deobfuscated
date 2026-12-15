/- Reading edition
Proves divisor degree scaling, order of zero and one, multiplicativity of order on powers,
and chain rule identities between frames. Uses these to transfer weighted section spaces
and their dimensions between frames.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

namespace chart_derivation_facts_holds

variable {K : Type} [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]

omit [IsCurveFunctionField Qbar K] in
theorem indexWeight_zsmul (n : ℤ) (D : Divisor2 Qbar K) : (n • D).indexWeight = n * D.indexWeight := by
  unfold Divisor2.indexWeight
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

omit [IsCurveFunctionField Qbar K] in
theorem order_zero_eq_zero (P : Place5 Qbar K) : P.order3 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.idealOrder2 0 = 0 := by
    unfold Place5.idealOrder2
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place5.order3, P.R.zero_mem, h0]

theorem order_one_eq_zero5 (L : FunctionFieldInputs) (P : Place5 Qbar K) : P.order3 1 = 0 := by
  have := L.existence3 Qbar K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem order_pow16 (L : FunctionFieldInputs) (P : Place5 Qbar K) (a : K) (ha : a ≠ 0) (i : ℕ) :
    P.order3 (a ^ i) = i * P.order3 a := by
  induction i with
  | zero => simp [order_one_eq_zero5 L P]
  | succ i ih =>
    rw [pow_succ, L.existence3 Qbar K P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem deriv_ne_zero_of_order_eq_one (L : FunctionFieldInputs) (X : Frame Qbar K) (P : Place5 Qbar K) (z : K)
    (hz : P.order3 z = 1) : X.D z ≠ 0 := by
  intro h0
  have hc : ∀ c : Qbar, z ≠ algebraMap Qbar K c := by
    intro c hc
    by_cases h : c = 0
    · rw [hc, h, map_zero, order_zero_eq_zero] at hz
      exact absurd hz (by norm_num)
    · rw [hc, L.valZero Qbar K P c h] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D, hD⟩ := L.valMul2 Qbar K z hc
  have h1 := L.valInv Qbar K D X.D z hD
  rw [h0, zero_smul] at h1
  have h2 : X.D X.x = 0 := by rw [h1]; exact Derivation.zero_apply _
  exact one_ne_zero (X.hD.symm.trans h2)

theorem derivation_change_frame (L : FunctionFieldInputs) (X Y : Frame Qbar K) (u : K) :
    Y.D u = Y.D X.x * X.D u := by
  have h := L.valInv Qbar K X.D Y.D X.x X.hD
  rw [DFunLike.congr_fun h u, Derivation.smul_apply, smul_eq_mul]

theorem scalar_ne_zero (L : FunctionFieldInputs) (X Y : Frame Qbar K) : Y.D X.x ≠ 0 := by
  intro h0
  have h := derivation_change_frame L X Y Y.x
  rw [h0, zero_mul, Y.hD] at h
  exact one_ne_zero h

theorem canonical_divisor_change_frame (L : FunctionFieldInputs) (X Y : Frame Qbar K) (P : Place5 Qbar K) :
    Y.K P = X.K P - P.order3 (Y.D X.x) := by
  obtain ⟨z, hz⟩ := L.valNeZero Qbar K P
  rw [L.valSub2 Qbar K Y P z hz, L.valSub2 Qbar K X P z hz, derivation_change_frame L X Y z,
    L.existence3 Qbar K P _ _ (scalar_ne_zero L X Y) (deriv_ne_zero_of_order_eq_one L X P z hz)]
  ring

theorem mem_weighted_sections_iff_order_ge (L : FunctionFieldInputs) (X : Frame Qbar K) (w : ℤ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : Place5 Qbar K, φ = 0 ∨ -(w * X.K P) ≤ P.order3 φ := by
  show φ ∈ riemannRochSpace2 Qbar (w • X.K + 0) ↔ _
  rw [L.spaceMono]
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, Place5.OrderAtLeast3]

theorem pow_mem_weighted_sections (L : FunctionFieldInputs) (X : Frame Qbar K) (w i : ℕ) (φ : K) (h : φ ∈ X.R w 0) :
    φ ^ i ∈ X.R (w * i : ℕ) 0 := by
  rw [mem_weighted_sections_iff_order_ge L] at h ⊢
  intro P
  rcases i.eq_zero_or_pos with rfl | hi
  · right
    simp [order_one_eq_zero5 L P]
  by_cases hφ : φ = 0
  · left
    rw [hφ]
    exact zero_pow hi.ne'
  rcases h P with h0 | h1
  · exact absurd h0 hφ
  right
  rw [order_pow16 L P φ hφ]
  push_cast
  have hi' : (0 : ℤ) ≤ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hi']

theorem mem_sections_iff_mul_deriv_pow (L : FunctionFieldInputs) (X Y : Frame Qbar K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0 := by
  rw [mem_weighted_sections_iff_order_ge L, mem_weighted_sections_iff_order_ge L]
  apply forall_congr'
  intro P
  have ht := scalar_ne_zero L X Y
  by_cases hφ : φ = 0
  · simp [hφ]
  have h1 : φ * Y.D X.x ^ w ≠ 0 := mul_ne_zero hφ (pow_ne_zero _ ht)
  rw [L.existence3 Qbar K P _ _ hφ (pow_ne_zero _ ht), order_pow16 L P _ ht, canonical_divisor_change_frame L X Y P]
  simp only [hφ, h1, false_or]
  constructor <;> intro h <;> linarith

theorem logDerivPower_change_frame (L : FunctionFieldInputs) (X Y : Frame Qbar K) (w : ℕ) (A : Set K) (φ : K)
    (h : IsScaledLogDerivativePower X A w φ) : IsScaledLogDerivativePower Y A w (φ * Y.D X.x ^ w) := by
  obtain ⟨c, hc, u, rfl⟩ := h
  refine ⟨c, hc, u, ?_⟩
  rw [derivation_change_frame L X Y u]
  ring

theorem span_weighted_sections_change_frame (L : FunctionFieldInputs) (X Y : Frame Qbar K) (w r : ℕ) (e : Fin r → K)
    (h : Submodule.span Qbar (.range e) = X.R w 0) :
    Submodule.span Qbar (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0 := by
  have hr : Set.range (fun j => e j * Y.D X.x ^ w) =
      (LinearMap.mulRight Qbar (Y.D X.x ^ w)) '' Set.range e := by
    rw [← Set.range_comp]
    congr 1
  rw [hr, Submodule.span_image, h]
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (mem_sections_iff_mul_deriv_pow L X Y w φ).1 hφ
  · intro hψ
    have ht := pow_ne_zero w (scalar_ne_zero L X Y)
    refine ⟨ψ / Y.D X.x ^ w, (mem_sections_iff_mul_deriv_pow L X Y w _).2 ?_, ?_⟩
    · rwa [div_mul_cancel₀ _ ht]
    · rw [LinearMap.mulRight_apply, div_mul_cancel₀ _ ht]

theorem finrank_and_independent_of_span (L : FunctionFieldInputs) (X : Frame Qbar K) (g w : ℕ) (hg : genus2 Qbar K = g)
    (g2 : 2 ≤ g) (hTwoLeW2 : 2 ≤ w) :
    finrank Qbar (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
      Submodule.span Qbar (.range e) = X.R w 0 → LinearIndependent Qbar e := by
  have hw : (2 : ℤ) ≤ w := by exact_mod_cast hTwoLeW2
  have hg2 : (2 : ℤ) ≤ g := by exact_mod_cast g2
  have hDegreeEq : ((w : ℤ) • X.K + 0).indexWeight = w * (2 * (g : ℤ) - 2) := by
    rw [add_zero, indexWeight_zsmul, L.degreeAdd Qbar K X, hg]
  have hlt : 2 * (genus2 Qbar K : ℤ) - 2 < ((w : ℤ) • X.K + 0).indexWeight := by
    rw [hDegreeEq, hg]
    nlinarith
  have hfr := L.weightData Qbar K _ hlt
  rw [hDegreeEq, hg] at hfr
  have hfin : finrank Qbar (X.R w 0) = dim g w := by
    have : (finrank Qbar (X.R w 0) : ℤ) = ((dim g w : ℕ) : ℤ) := by
      rw [show X.R (w : ℤ) 0 = riemannRochSpace2 Qbar ((w : ℤ) • X.K + 0) from rfl, hfr]
      simp only [dim]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * w by omega), Nat.cast_sub (show 1 ≤ g by omega)]
      ring
    exact_mod_cast this
  refine ⟨hfin, fun e he => ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, he, hfin]

end chart_derivation_facts_holds

theorem chart_derivation_facts_holds : WeightNormalizationAndRestrictionReduction := by
  intro L K _ _ _ X
  refine ⟨fun g w hg g2 hTwoLeW2 => chart_derivation_facts_holds.finrank_and_independent_of_span L X g w hg g2 hTwoLeW2,
    fun w i φ hφ => chart_derivation_facts_holds.pow_mem_weighted_sections L X w i φ hφ, fun Y => ?_⟩
  exact ⟨chart_derivation_facts_holds.scalar_ne_zero L X Y, fun u => chart_derivation_facts_holds.derivation_change_frame L X Y u,
    fun w => ⟨fun φ => chart_derivation_facts_holds.mem_sections_iff_mul_deriv_pow L X Y w φ,
      fun A φ h => chart_derivation_facts_holds.logDerivPower_change_frame L X Y w A φ h,
      fun r e h => chart_derivation_facts_holds.span_weighted_sections_change_frame L X Y w r e h⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
