/- Reading edition
Develops arithmetic of reduction modulo a valuation, closure under sums, products and
differences, uniqueness of reductions, and compatibility of normalized valuations of
n-differentials with reduction, plus orthonormal basis facts.
-/

import P.Arithmetic.V.VectorFieldLiftArithmetic

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} {b : NormalizedPlace L t}
  {c c' : Ω} {l l' : L}

theorem approx_self (l : L) : LocalCondition2 b.1 (algebraMap L Ω l) l := by simp [LocalCondition2]

theorem reduces_to_intCast (m : ℤ) : LocalCondition2 b.1 (m : Ω) (m : L) := by simp [LocalCondition2]

theorem LocalCondition2.le (h : LocalCondition2 b.1 c l) : b.1 c ≤ 1 := by
  simpa using b.1.map_add_le (le_of_lt h) (b.valuation_algebra_map_le_one12 l)

theorem LocalCondition2.add (h : LocalCondition2 b.1 c l) (h' : LocalCondition2 b.1 c' l') : LocalCondition2 b.1 (c + c') (l + l') := by
  convert b.1.map_add_lt h h' using 1
  rw [LocalCondition2, map_add, add_sub_add_comm]

theorem LocalCondition2.sub2 (h : LocalCondition2 b.1 c l) (h' : LocalCondition2 b.1 c' l') : LocalCondition2 b.1 (c - c') (l - l') := by
  convert b.1.map_sub_lt h h' using 1
  rw [LocalCondition2, (algebraMap L Ω).map_sub, sub_sub_sub_comm]

theorem LocalCondition2.mul (h : LocalCondition2 b.1 c l) (h' : LocalCondition2 b.1 c' l') : LocalCondition2 b.1 (c * c') (l * l') := by
  have e : c * c' - algebraMap L Ω (l * l') =
      c * (c' - algebraMap L Ω l') + algebraMap L Ω l' * (c - algebraMap L Ω l) := by
    rw [map_mul]
    ring
  rw [LocalCondition2, e]
  refine b.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right h.le (by simp) h'
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.valuation_algebra_map_le_one12 _) (by simp) h

theorem LocalCondition2.unique2 (h : LocalCondition2 b.1 c l) (h' : LocalCondition2 b.1 c l') : l = l' := by
  by_contra e
  have := h.sub2 h'
  rw [LocalCondition2, sub_self, zero_sub, Valuation.map_neg, b.valuation_algebra_map_eq_one15 (sub_ne_zero.2 e)] at this
  exact lt_irrefl _ this

theorem LocalCondition2.valuation_eq_one_of_residue_ne_zero (h : LocalCondition2 b.1 c l) (hl : l ≠ 0) : b.1 c = 1 :=
  h.le.antisymm (not_lt.1 fun e => hl (h.unique2 (by simpa [LocalCondition2] using e)))

theorem reduces_to_sum {κ : Type} (s : Finset κ) {f : κ → Ω} {g : κ → L} (h : ∀ x ∈ s, LocalCondition2 b.1 (f x) (g x)) :
    LocalCondition2 b.1 (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [LocalCondition2, map_sum, ← Finset.sum_sub_distrib]
  exact b.1.map_sum_lt one_ne_zero h

variable {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {X : Frame Ω F} (hM : IsAdaptedModel X b.1 M) {n : ℤ} {i : S.ι} {q q' : F}
include hM

theorem valuation_le_one_and_reduction_smul {f : F} (h : LocalCondition2 b.1 c l) (hf : M.v i f ≤ 1) :
    M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f := by
  refine ⟨by rw [hM.toIsReductionModel.val_smul3]; exact mul_le_one' h.le hf, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, hM.addLe i _ _ (by rw [hM.ext]; exact h.le) hf,
    hM.toIsReductionModel.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 l) h]

theorem normalizedVal_smul (c : Ω) (q : F) : M.differentialNorm X n i (c • q) = b.1 c * M.differentialNorm X n i q := by
  rw [GaussianRayAgreement.differentialNorm, smul_div_assoc, hM.toIsReductionModel.val_smul3, GaussianRayAgreement.differentialNorm]

theorem normalizedVal_smul_reduce (h : LocalCondition2 b.1 c l) (hq : M.differentialNorm X n i q ≤ 1) :
    M.differentialNorm X n i (c • q) ≤ 1 ∧ M.reduceQuotientByDerivPow X n (c • q) i = l • M.reduceQuotientByDerivPow X n q i := by
  simpa only [GaussianRayAgreement.differentialNorm, GaussianRayAgreement.reduceQuotientByDerivPow, smul_div_assoc] using valuation_le_one_and_reduction_smul hM h hq

theorem normalizedVal_add_reduce (hq : M.differentialNorm X n i q ≤ 1) (hq' : M.differentialNorm X n i q' ≤ 1) :
    M.differentialNorm X n i (q + q') ≤ 1 ∧ M.reduceQuotientByDerivPow X n (q + q') i = M.reduceQuotientByDerivPow X n q i + M.reduceQuotientByDerivPow X n q' i := by
  simp only [GaussianRayAgreement.differentialNorm, GaussianRayAgreement.reduceQuotientByDerivPow, add_div] at *
  exact ⟨(M.v i).map_add_le hq hq', hM.mulLe i _ _ hq hq'⟩

theorem normalizedVal_sub_reduce (hq : M.differentialNorm X n i q ≤ 1) (hq' : M.differentialNorm X n i q' ≤ 1) :
    M.differentialNorm X n i (q - q') ≤ 1 ∧ M.reduceQuotientByDerivPow X n (q - q') i = M.reduceQuotientByDerivPow X n q i - M.reduceQuotientByDerivPow X n q' i := by
  simp only [GaussianRayAgreement.differentialNorm, GaussianRayAgreement.reduceQuotientByDerivPow, sub_div] at *
  exact ⟨(M.v i).map_sub_le hq hq', hM.toIsReductionModel.red_sub hq hq'⟩

theorem normalizedVal_sum_reduce {κ : Type} (s : Finset κ) {f : κ → F} {g : κ → S.K i}
    (h : ∀ x ∈ s, M.differentialNorm X n i (f x) ≤ 1 ∧ M.reduceQuotientByDerivPow X n (f x) i = g x) :
    M.differentialNorm X n i (∑ x ∈ s, f x) ≤ 1 ∧ M.reduceQuotientByDerivPow X n (∑ x ∈ s, f x) i = ∑ x ∈ s, g x := by
  simp only [GaussianRayAgreement.differentialNorm, GaussianRayAgreement.reduceQuotientByDerivPow, Finset.sum_div] at *
  have := hM.toIsReductionModel.red_sum s _ fun x hx => (h x hx).1
  exact ⟨this.2, this.1.trans (Finset.sum_congr rfl fun x hx => (h x hx).2)⟩

omit hM in
theorem orthonormal_unit_norm_and_coeff_le {V : Type} [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (h : IsOrthonormal2 b ν e) : (∀ j, ν (e j) = 1) ∧ ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := by
  have h2 : ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := fun a j => by
    rw [h a]
    exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  refine ⟨fun j => le_antisymm ?_ (by simpa [Pi.single_apply] using h2 (Pi.single j 1) j), h2⟩
  have := h (Pi.single j 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  exact Finset.sup_le fun i _ => by split_ifs <;> simp

theorem norm_le_iff_component_norms_le [IsCurveFunctionField Ω F] (main_statement : Approximation3) (ht : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) (hn : 1 ≤ n)
    (hq : q ∈ X.R n 0) (s : ℝ≥0) : gaussSupNorm X n b.1 q ≤ s ↔ ∀ i, M.differentialNorm X n i q ≤ s := by
  simp [(main_statement L Ω F t ht hg X b S M hM).2.2.2.1 n hn q hq]

end ArithmeticCore.ValuedFunctionFields.Conjugation
