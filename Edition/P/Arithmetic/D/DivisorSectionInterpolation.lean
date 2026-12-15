/- Reading edition
Shows Riemann–Roch sections with exact order at one point and prescribed leading values at
points of a reduced divisor exist when the degree exceeds twice the genus.
-/

import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

namespace ArithmeticCore.ValuedFunctionFields.Height.NodalGluing

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
theorem degree_single6 (P : Place5 k F) (n : ℤ) : Divisor2.indexWeight (Finsupp.single P n) = n := by
  simp [Divisor2.indexWeight, Finsupp.sum_single_index]

theorem order_nonneg_mul_of_mem_riemann_roch_space (hC : FunctionFieldInputs) {E : Divisor2 k F} {f g : F} {P : Place5 k F} (hf : f ∈ riemannRochSpace2 k E)
    (hg : P.order3 g = E P) : P.OrderAtLeast3 0 (f * g) := by
  have h1 := (hC.spaceMono k F E f).mp hf P
  have h2 : P.OrderAtLeast3 (E P) g := Or.inr hg.ge
  have := P.bounded_mul67 hC.existence3 h1 h2
  rwa [neg_add_cancel] at this

theorem exists_section_of_genus_zero_degree_zero (hC : FunctionFieldInputs) (E : Divisor2 k F) (hg : genus2 k F = 0) (hE : E.indexWeight = 0) :
    ∃ s ∈ riemannRochSpace2 k E, s ≠ 0 ∧ ∀ P : Place5 k F, P.order3 s = -E P := by
  have h1 := hC.weightData k F E (by rw [hg, hE]; norm_num)
  rw [hg, hE] at h1
  have hNonzero : riemannRochSpace2 k E ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    norm_num at h1
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
  refine ⟨s, hs, hs0, fun P => ?_⟩
  have hP := hC.weightGluing k F (E - Finsupp.single P 1) (by rw [Divisor2.degree_sub, hE, degree_single6]; norm_num)
  have hsP : s ∉ riemannRochSpace2 k (E - Finsupp.single P 1) := by rw [hP]; simpa using hs0
  rw [hC.spaceMono] at hs hsP
  push Not at hsP
  obtain ⟨Q, hQ⟩ := hsP
  by_cases hQP : Q = P
  · subst hQP
    have a := (Q.upperTail_iff_of_ne_zero hs0).mp (hs Q)
    have b : ¬ (-(E Q - 1) ≤ Q.order3 s) := fun h => hQ ((Q.upperTail_iff_of_ne_zero hs0).mpr (by simpa using h))
    omega
  · exact absurd (by simpa [Finsupp.single_apply, Ne.symm hQP] using hs Q) hQ

theorem exists_section_exact_order_at_point (hC : FunctionFieldInputs) (E B : Divisor2 k F) (hB : ∀ P ∈ B.support, B P = 1)
    (hGenusLe5 : 2 * (genus2 k F : ℤ) ≤ (E - B).indexWeight + 1) (P : Place5 k F) (hP : P ∈ B.support) :
    ∃ f ∈ riemannRochSpace2 k E, f ≠ 0 ∧ P.order3 f = -E P ∧ ∀ Q ∈ B.support, Q ≠ P → Q.OrderAtLeast3 (-(E Q) + 1) f := by
  have hnb := hC.weightSpec2 k F (E - B + Finsupp.single P 1) P (by rw [Divisor2.degree_add3, degree_single6]; exact hGenusLe5)
  rw [add_sub_cancel_right] at hnb
  have hle : riemannRochSpace2 k (E - B) ≤ riemannRochSpace2 k (E - B + Finsupp.single P 1) :=
    riemann_roch_space_mono hC.spaceMono (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
  have hlt : riemannRochSpace2 k (E - B) < riemannRochSpace2 k (E - B + Finsupp.single P 1) :=
    lt_of_le_of_ne hle fun h => by rw [h] at hnb; omega
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  have hfNe : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
  have hBP := hB P hP
  have hB0 : ∀ Q, 0 ≤ B Q := fun Q => by
    by_cases hQ : Q ∈ B.support
    · rw [hB Q hQ]; norm_num
    · rw [Finsupp.notMem_support_iff.mp hQ]
  rw [hC.spaceMono] at hf hf'
  push Not at hf'
  obtain ⟨pointQ, hSpec⟩ := hf'
  have hEqP : pointQ = P := by
    by_contra hNonzero
    exact hSpec (by simpa [Finsupp.single_apply, Ne.symm hNonzero] using hf pointQ)
  subst hEqP
  have a := (pointQ.upperTail_iff_of_ne_zero hfNe).mp (hf pointQ)
  have b : ¬ (-(E pointQ - B pointQ) ≤ pointQ.order3 f) := fun h => hSpec ((pointQ.upperTail_iff_of_ne_zero hfNe).mpr (by simpa using h))
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same, hBP] at a b
  refine ⟨f, ?_, hfNe, by omega, fun Q hQ hQP => ?_⟩
  · rw [hC.spaceMono]
    intro Q
    refine Q.bounded_mono232 ?_ (hf Q)
    by_cases hQP : Q = pointQ
    · subst hQP; simp [hBP]
    · simp [Ne.symm hQP, hB0 Q]
  · have h := hf Q
    simp [Ne.symm hQP, hB Q hQ] at h
    exact Q.bounded_mono232 (by omega) h

theorem val_zero2 (hC : FunctionFieldInputs) (P : Place5 k F) : P.val (0 : F) = 0 := by
  simpa using P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul (0 : k)

theorem exists_section_interpolating_values (hC : FunctionFieldInputs) (E B : Divisor2 k F) (hB : ∀ P ∈ B.support, B P = 1)
    (hGenusLe5 : 2 * (genus2 k F : ℤ) ≤ (E - B).indexWeight + 1) (g : Place5 k F → F)
    (hg : ∀ P ∈ B.support, g P ≠ 0 ∧ P.order3 (g P) = E P) (c : Place5 k F → k) :
    ∃ f ∈ riemannRochSpace2 k E, ∀ P ∈ B.support, P.OrderAtLeast3 0 (f * g P) ∧ P.val (f * g P) = c P := by
  have hb : ∀ P ∈ B.support, ∃ f ∈ riemannRochSpace2 k E, f ≠ 0 ∧ P.order3 f = -E P ∧
      ∀ Q ∈ B.support, Q ≠ P → Q.OrderAtLeast3 (-(E Q) + 1) f := fun P hP => exists_section_exact_order_at_point hC E B hB hGenusLe5 P hP
  choose! e he using hb
  have hM := hC.existence3
  have hA := hC.dualSpan
  have hunit : ∀ P ∈ B.support, P.order3 (e P * g P) = 0 := fun P hP => by
    rw [hM k F P _ _ (he P hP).2.1 (hg P hP).1, (he P hP).2.2.1, (hg P hP).2]; ring
  have hDisjoint : ∀ P ∈ B.support, ∀ Q ∈ B.support, Q ≠ P → Q.OrderAtLeast3 1 (e P * g Q) := fun P hP Q hQ hQP => by
    have := Q.bounded_mul67 hM ((he P hP).2.2.2 Q hQ hQP) (Or.inr (hg Q hQ).2.ge : Q.OrderAtLeast3 (E Q) (g Q))
    exact Q.bounded_mono232 (by omega) this
  set a : Place5 k F → k := fun P => P.val (e P * g P) with haDef
  have ha : ∀ P ∈ B.support, a P ≠ 0 := fun P hP => by
    have h0 : e P * g P ≠ 0 := mul_ne_zero (he P hP).2.1 (hg P hP).1
    exact (P.val_ne_zero_iff2 hC h0 (Or.inr (hunit P hP).ge)).mpr (hunit P hP)
  refine ⟨∑ P ∈ B.support, (c P * (a P)⁻¹) • e P,
    Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ (he P hP).1, fun Q hQ => ?_⟩
  have key : Q.OrderAtLeast3 1 ((∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q)) := by
    have hsplit : (∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q) =
        (∑ P ∈ B.support.erase Q, algebraMap k F (c P * (a P)⁻¹) * (e P * g Q)) +
          algebraMap k F (c Q * (a Q)⁻¹) * (e Q * g Q - algebraMap k F (a Q)) := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hQ]
      have hc : algebraMap k F (c Q) = algebraMap k F (c Q * (a Q)⁻¹) * algebraMap k F (a Q) := by
        rw [← map_mul, inv_mul_cancel_right₀ (ha Q hQ)]
      rw [hc]
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [hsplit]
    refine hA k F Q 1 _ _ (Q.bounded_sum27 hA _ 1 _ fun P hP => ?_) ?_
    · obtain ⟨hPQ, hP'⟩ := Finset.mem_erase.mp hP
      simpa using Q.bounded_mul67 hM (Q.ordGe_zero_algebraMap hC.valZero (c P * (a P)⁻¹)) (hDisjoint P hP' Q hQ (Ne.symm hPQ))
    · simpa using Q.bounded_mul67 hM (Q.ordGe_zero_algebraMap hC.valZero (c Q * (a Q)⁻¹))
        (Q.sub_val_upperTail_one hC (Or.inr (hunit Q hQ).ge))
  refine ⟨?_, Q.val_eq_measure hM hA hC.valZero hC.valMul key⟩
  have h2 := hA k F Q 0 _ _ (Q.bounded_mono232 (by norm_num) key) (Q.ordGe_zero_algebraMap hC.valZero (c Q))
  rwa [sub_add_cancel] at h2

end ArithmeticCore.ValuedFunctionFields.Height.NodalGluing
