/- Reading edition
Proves basic facts about local expansion coefficients at a place and derives how
compatible derivations shift orders of vanishing, giving the local derivation behaviour
from the closure hypothesis.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

namespace LocalDerivationBehavior

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : FunctionFieldInputs) (P : Place5 k F)
include hC

theorem val_zero2 : P.val (0 : F) = 0 :=
  P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (c := 0) (Or.inl (by simp))

theorem laurent_coeff_zero5 (z : F) (j : ℤ) : P.laurentCoeff z j 0 = 0 := by
  have hr : ∀ m, P.normalizedTail z 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [Place5.normalizedTail]
    | succ m ih => simp [Place5.normalizedTail, ih, val_zero2 hC P]
  unfold Place5.laurentCoeff
  split_ifs
  · rfl
  · rw [hr, val_zero2 hC P]

theorem order_ge_of_coeff_eq_zero {z g : F} {m : ℤ} (hz : P.order3 z = 1) (h : ∀ i < m, P.laurentCoeff z i g = 0) : P.OrderAtLeast3 m g := by
  by_cases hg : g = 0
  · exact Or.inl hg
  refine Or.inr ?_
  by_contra hlt
  push Not at hlt
  exact (hC.latticeWitness k F P z g hz hg).2 (h _ hlt)

theorem coeff_eq_zero_of_order_ge {z g : F} {m i : ℤ} (hz : P.order3 z = 1) (hg : P.OrderAtLeast3 m g) (hi : i < m) : P.laurentCoeff z i g = 0 := by
  by_cases h0 : g = 0
  · rw [h0]; exact laurent_coeff_zero5 hC P z i
  · exact (hC.latticeWitness k F P z g hz h0).1 i (lt_of_lt_of_le hi ((P.upperTail_iff_of_ne_zero h0).1 hg))

end LocalDerivationBehavior

open LocalDerivationBehavior in
theorem local_derivation_rules_of_closure : LocalDerivationStep := by
  intro hC k F _ _ _ _ X P z hz
  have hDerivProp : ∀ (d : Derivation ℤ k k) a, ExtendsDerivation d a →
      (∀ e ≤ (1 : ℤ), P.OrderAtLeast3 e (a z) → ∀ n f, P.OrderAtLeast3 n f → P.OrderAtLeast3 (n + e - 1) (a f)) ∧
      (P.OrderAtLeast3 0 (a z) → ∀ f, P.OrderAtLeast3 0 f → P.OrderAtLeast3 0 (a f)) ∧
      (a z ≠ 0 → P.order3 (a z) = 0 → ∀ f, P.order3 f ≠ 0 → a f ≠ 0 ∧ P.order3 (a f) = P.order3 f - 1) := by
    intro d a hl
    have hTail := hC.latticeFrame k F P z a d hz hl
    have hi : ∀ e ≤ (1 : ℤ), P.OrderAtLeast3 e (a z) → ∀ n f, P.OrderAtLeast3 n f → P.OrderAtLeast3 (n + e - 1) (a f) := by
      intro e he hae n f hf
      apply order_ge_of_coeff_eq_zero hC P hz
      intro i hi
      rw [hTail.2 f i, coeff_eq_zero_of_order_ge hC P hz hf (show i < n by omega), map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases hNeZero79 : a z = 0
      · rw [hNeZero79, laurent_coeff_zero5 hC P, zero_mul, zero_mul]
      · have hj' : e ≤ j := ((P.upperTail_iff_of_ne_zero hNeZero79).1 hae).trans hj.1
        rw [coeff_eq_zero_of_order_ge hC P hz hf (show i - j + 1 < n by omega), mul_zero]
    refine ⟨hi, ?_, ?_⟩
    · intro h0 f hf
      have := hTail.1.2 ((hC.hMemIff k F P _).2 h0)
      exact (hC.hMemIff k F P _).1 (this f ((hC.hMemIff k F P f).2 hf))
    · intro hNeZero79 hOrderEq15 f hf
      have hfNe : f ≠ 0 := fun h => hf (by rw [h, P.valuation_order_zero])
      have : CharZero k := IsCurveFunctionField.charZero3 (k := k) (F := F)
      have hc : P.laurentCoeff z (P.order3 f - 1) (a f) ≠ 0 := by
        rw [hTail.2 f (P.order3 f - 1), coeff_eq_zero_of_order_ge hC P hz ((P.upperTail_iff_of_ne_zero hfNe).2 le_rfl) (by omega), map_zero, zero_add,
          hOrderEq15, show P.order3 f - 1 + 1 - P.order3 f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
          show P.order3 f - 1 - 0 + 1 = P.order3 f by ring]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · have := (hC.latticeWitness k F P z (a z) hz hNeZero79).2
          rwa [hOrderEq15] at this
        · exact_mod_cast hf
        · exact (hC.latticeWitness k F P z f hz hfNe).2
      have hNonzero : a f ≠ 0 := fun h => hc (by rw [h, laurent_coeff_zero5 hC P])
      refine ⟨hNonzero, le_antisymm ?_ ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hc (coeff_eq_zero_of_order_ge hC P hz ((P.upperTail_iff_of_ne_zero hNonzero).2 le_rfl) hlt)
      · have h1 := hi 0 (by norm_num) (Or.inr (by rw [hOrderEq15])) (P.order3 f) f ((P.upperTail_iff_of_ne_zero hfNe).2 le_rfl)
        have := (P.upperTail_iff_of_ne_zero hNonzero).1 h1
        omega
  refine ⟨hDerivProp, fun f hf => ?_⟩
  set δ : Derivation k F F := (X.D z)⁻¹ • X.D with hDeltaDef
  have hDz := X.derivation_ne_zero_of_order_one3 hC.valZero hC.valMul2 hC.valInv P hz
  have hDeltaZ : δ z = 1 := by
    rw [hDeltaDef, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hDz]
  obtain ⟨h1, h2, h3⟩ := hDerivProp 0 _ (goodApprox_zero_restrictScalars δ)
  have hR : ∀ g, (δ.restrictScalars ℤ) g = δ g := fun _ => rfl
  simp only [hR] at h1 h2 h3
  have hTailDeltaZ : P.OrderAtLeast3 0 (δ z) := by rw [hDeltaZ]; exact Or.inr (by rw [P.order_one13 hC.existence3])
  have hreg : ∀ (j : ℕ) g, P.OrderAtLeast3 0 g → P.OrderAtLeast3 0 (δ^[j] g) := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact h2 hTailDeltaZ _ (ih g hg)
  have hTailDelta : ∀ (m : ℤ) g, P.OrderAtLeast3 m g → P.OrderAtLeast3 (m - 1) (δ g) := fun m g hg => by
    simpa using h1 0 (by norm_num) hTailDeltaZ m g hg
  have hJointDelta : ∀ g, P.order3 g ≠ 0 → δ g ≠ 0 ∧ P.order3 (δ g) = P.order3 g - 1 :=
    h3 (by rw [hDeltaZ]; exact one_ne_zero) (by rw [hDeltaZ, P.order_one13 hC.existence3])
  refine ⟨fun j => hreg j f hf, fun n => ⟨fun hn j hj => ?_, ?_⟩⟩
  · have hTailIter : ∀ j : ℕ, P.OrderAtLeast3 ((n : ℤ) - j) (δ^[j] f) := by
      intro j
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := hTailDelta _ _ ih
        push_cast
        rwa [sub_sub] at this
    apply P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
    rw [map_zero, sub_zero]
    exact P.bounded_mono232 (by omega) (hTailIter j)
  · induction n generalizing f with
    | zero => intro _; simpa using hf
    | succ n ih =>
      intro h
      have hn : P.OrderAtLeast3 n f := ih f hf (fun j hj => h j (by omega))
      by_cases hfNe : f = 0
      · exact Or.inl hfNe
      rw [P.upperTail_iff_of_ne_zero hfNe] at hn ⊢
      by_contra hlt
      push Not at hlt
      have heq : P.order3 f = n := by push_cast at hlt; omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have hValZero : P.val f = 0 := by simpa using h 0 (by omega)
        have := P.sub_val_upperTail hC.valMul      hf
        rw [hValZero, map_zero, sub_zero, P.upperTail_iff_of_ne_zero hfNe] at this
        omega
      · obtain ⟨hNonzero, hOrderEq15⟩ := hJointDelta f (by omega)
        have hInd := ih (δ f) (h2 hTailDeltaZ f hf) (fun j hj => by
          rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega))
        have := (P.upperTail_iff_of_ne_zero hNonzero).1 hInd
        omega

end ArithmeticCore.ValuedFunctionFields.riemannRoch
