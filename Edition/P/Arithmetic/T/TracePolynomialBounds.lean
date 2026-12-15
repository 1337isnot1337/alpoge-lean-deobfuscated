/- Reading edition
Derives bounds from trace orthogonal polynomial estimates under the curve, phase and
coefficient hypotheses at a given index and point.
-/

import P.Arithmetic.C.CoefficientFunctionalsAtPlaces
import P.Arithmetic.D.DivisorPushforwardToNodalComponents
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical NNReal

theorem trace_polynomial_bounds : DualBasisLiftStep := by
  intro cl hZeroAddShift hFiniteOrder rr co progression rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn x hx
  obtain ⟨hFirst, -, -, -, -, hLast⟩ := rc L Ω F t ht hg X b S M hM x hx
  have hE : ∀ (j : ℤ) y, Finsupp.single x j y ≠ 0 → M.sp y ∉ S.nodeSupport2 := fun j y hy => by
    rwa [(Finsupp.single_apply_ne_zero.1 hy).1]
  have hPushLe : ∀ (j : ℤ), ∀ q ∈ X.R n (Finsupp.single x j), (∀ i, M.differentialNorm X n i q ≤ 1) → ∀ i, _ := fun j q hq hWitness =>
    hLast n q (hWitness _) fun y hy _ => by simpa [Finsupp.single_eq_of_ne hy] using (mem_graded_piece_iff_order_bounds cl).1 hq y
  have g2 : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
  have hNonneg := fun (j : ℤ) (hj : 0 ≤ j) =>
    have h0 : ∀ i, 0 ≤ (M.push (Finsupp.single x j) i).indexWeight := fun i => by
      rw [push_degree_eq, Finsupp.sum_single_index (by simp)]
      split_ifs <;> omega
    finrank_formula_and_bounded_lifts cl hZeroAddShift hFiniteOrder rr ht hg hM n (Finsupp.single x j) {i | S.d i = 0} (hE j) (fun i hi => ⟨hi, (hB.1 i).2 hi, h0 i⟩)
      (fun β hβ h => ((hB.2 β hβ).1 h).ne')
      (fun i hi => add_pos_of_pos_of_nonneg (mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)) (h0 i))
      (add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (by simpa [Divisor2.indexWeight] using hj))
  have top : ∀ j : ℕ, ∃ q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)), (∀ i, M.differentialNorm X n i q ≤ 1) ∧
      differentialCoeff X n (centeredParameter2 M x) x (negativeSucc j) q = 1 := fun j => by
    obtain ⟨d0, -⟩ := hNonneg j (by omega)
    obtain ⟨d1, on⟩ := hNonneg (j + 1) (by omega)
    simp only [Divisor2.indexWeight, Finsupp.sum_single_index] at d0 d1
    have : Module.Finite L (S.gluedDifferentials n (M.push (Finsupp.single x j))) := finite_of_finrank_pos (by
      have := mul_pos (show 0 < 2 * n - 1 by omega) (show (0 : ℤ) < genus2 Ω F - 1 by omega)
      omega)
    obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun h : S.gluedDifferentials n (M.push (Finsupp.single x ((j : ℤ) + 1))) ≤
        S.gluedDifferentials n (M.push (Finsupp.single x j)) => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨q, hq, hWitness, rfl⟩ := on y hy
    have c1 := (hPushLe _ q hq hWitness (negativeSucc j)).valuation_eq_one_of_residue_ne_zero fun h0 => hy' (by
      obtain ⟨s1, s2⟩ := ((hZeroAddShift.skel L S).2.2.2.2.2.1 n _ _ fun β hβ => push_eq_zero_on_nodes M (hE _) hβ).1 hy
      refine Submodule.subset_span ⟨fun i => (mem_graded_piece_iff_order_bounds cl).2 fun P => ?_, s2⟩
      have hPar2 := (mem_graded_piece_iff_order_bounds cl).1 (s1 i) P
      rw [Finsupp.add_apply, push_single, component_single_apply _ ⟨i, P⟩] at hPar2 ⊢
      split_ifs at hPar2 ⊢ with e
      · have hPar := (hM.par (M.sp x)).2.1
        rw [e] at hPar h0 hx
        rw [Finsupp.smul_apply, (hZeroAddShift.skel L S).2.1, if_neg hx, smul_zero, zero_add, orderGe_iff_coeffs_vanish _ co hPar] at hPar2 ⊢
        intro l hl
        exact (lt_or_eq_of_le (show l ≤ negativeSucc j by rw [negativeSucc]; omega)).elim (hPar2 l) fun h => h ▸ h0
      · exact hPar2)
    refine ⟨(differentialCoeff X n (centeredParameter2 M x) x (negativeSucc j) q)⁻¹ • q, Submodule.smul_mem _ _ hq, fun i => ?_, ?_⟩
    · simpa [normalizedVal_smul hM, c1] using hWitness i
    · rw [← coeffLinear_apply X co hFirst n _ (_ • q), map_smul, coeffLinear_apply, smul_eq_mul, inv_mul_cancel₀ fun h => by simp [h] at c1]
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)) ∧ (∀ i, M.differentialNorm X n i q ≤ 1) ∧
      ∀ i, differentialCoeff X n (centeredParameter2 M x) x (negativeSucc i) q = if i = j then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 hProp17 using ih
    obtain ⟨q, hq, hWitness, h1⟩ := top j
    refine ⟨q - ∑ l ∈ Finset.range j, differentialCoeff X n (centeredParameter2 M x) x (negativeSucc l) q • e l, sub_mem hq (Submodule.sum_mem _
      fun l hl => Submodule.smul_mem _ _ (graded_piece_mono X cl n (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl)))),
      fun i => (normalizedVal_sub_reduce hM (hWitness i) (normalizedVal_sum_reduce hM _ fun l hl =>
        normalizedVal_smul_reduce hM (hPushLe _ q hq hWitness _) (e2 l (by simpa using hl) i)).1).1, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · rw [← coeffLinear_apply X co hFirst, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, coeffLinear_apply, hProp17 l (by simpa using hl)], coeffLinear_apply]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [h1]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero]
        exact (orderGe_iff_coeffs_vanish X co hFirst n _ q).1 ((mem_graded_piece_iff_order_bounds cl).1 hq x) _ (by rw [Finsupp.single_eq_same, negativeSucc]; omega)
  choose e e1 e2 hProp17 using ex
  refine ⟨e, fun j => ⟨e1 j, hProp17 j⟩, e2, fun j => ⟨?_, fun i => (hPushLe _ _ (e1 j) (e2 j) _).unique2 ?_⟩⟩
  · rw [← push_single]
    exact ((hFiniteOrder L Ω F t ht hg X b S M hM).2.2.2.2 n _ (hE _)).1 _ (e1 j) (e2 j)
  · rw [hProp17]
    split_ifs <;> simp [LocalCondition2]

end ArithmeticCore.ValuedFunctionFields.Conjugation
