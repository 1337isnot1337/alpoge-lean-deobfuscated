/- Reading edition
Uses Riemann–Roch style existence of sections with prescribed order for divisors of large
degree to construct sections at a single vertex with nonzero value or exact order one.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

namespace SingleVertexStep

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem exists_section_ord_eq_neg_coeff (hC : FunctionFieldInputs) (E : Divisor2 k F) (P : Place5 k F)
    (h : 2 * (genus2 k F : ℤ) ≤ E.indexWeight) : ∃ f ∈ riemannRochSpace2 k E, f ≠ 0 ∧ P.order3 f = -E P := by
  have hn := hC.weightSpec2 k F E P h
  have := hC.finiteDim k F (E - Finsupp.single P 1)
  have hnot : ¬ riemannRochSpace2 k E ≤ riemannRochSpace2 k (E - Finsupp.single P 1) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp hnot
  have hfNeZero2 : f ≠ 0 := fun h0 => hf' (h0 ▸ Submodule.zero_mem _)
  have hI := hC.spaceMono
  have hE := (hI k F E f).mp hf
  have hNotAll : ¬ ∀ Q : Place5 k F, Q.OrderAtLeast3 (-((E - Finsupp.single P 1 : Divisor2 k F) Q)) f :=
    fun h' => hf' ((hI k F _ f).mpr h')
  push Not at hNotAll
  obtain ⟨Q, hQ⟩ := hNotAll
  have hQP : Q = P := by
    by_contra hNonzero
    apply hQ
    have hs : (E - Finsupp.single P 1 : Divisor2 k F) Q = E Q := by
      have hPQ : P ≠ Q := fun h => hNonzero h.symm
      simp [hPQ]
    rw [hs]
    exact hE Q
  subst hQP
  refine ⟨f, hf, hfNeZero2, ?_⟩
  have h1 := (Q.upperTail_iff_of_ne_zero hfNeZero2).mp (hE Q)
  have h2 : ¬ (-((E - Finsupp.single Q 1 : Divisor2 k F) Q) ≤ Q.order3 f) := fun h' => hQ (Or.inr h')
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
  omega

theorem val_eq_zero_of_order_pos2 (hC : FunctionFieldInputs) (Q : Place5 k F) {a : F} (h : Q.OrderAtLeast3 1 a) : Q.val a = 0 :=
  Q.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (by simpa using h)

theorem val_ne_zero_of_ord_eq_zero (hC : FunctionFieldInputs) (Q : Place5 k F) {a : F} (ha : a ≠ 0) (h : Q.order3 a = 0) :
    Q.val a ≠ 0 := by
  intro hWitness
  have h1 := Q.sub_val_upperTail hC.valMul ((Q.upperTail_iff_of_ne_zero ha).mpr h.ge)
  rw [hWitness, map_zero, sub_zero, Q.upperTail_iff_of_ne_zero ha] at h1
  omega

omit [IsCurveFunctionField k F] in
theorem degree_single2 (P : Place5 k F) (a : ℤ) : Divisor2.indexWeight (Finsupp.single P a : Divisor2 k F) = a := by
  unfold Divisor2.indexWeight
  simp [Finsupp.sum_single_index]

end SingleVertexStep

open SingleVertexStep in
theorem single_vertex_section_exists : SingleVertexStep := by
  intro T L _ S γ n hd
  have hC := T.point_bound_inputs.saturated_of_lift_base
  obtain ⟨-, hSkelAux, hgen, -, -, hSkelProp, -⟩ := T.loc.skel L S
  obtain ⟨i, P⟩ := γ
  set G : Divisor2 L (S.K i) := n • (S.X i).K + n • S.indicatorDivisor i with hG
  have hGEval : ∀ Q, G Q = n * (S.X i).K Q + n * S.indicatorDivisor i Q := fun Q => by simp [hG]
  have hc : ∀ Q, S.indicatorDivisor i Q = if (⟨i, Q⟩ : S.ComponentPlace) ∈ S.nodeSupport2 then 1 else 0 := hSkelAux i
  have hPlaceValue : ∀ (Q : Place5 L (S.K i)) (f : S.K i), f ≠ 0 →
      Q.order3 (f * S.gen ⟨i, Q⟩ ^ n) = Q.order3 f + G Q := by
    intro Q f hf
    have hg := hgen ⟨i, Q⟩
    rw [hC.existence3 _ _ Q f _ hf (zpow_ne_zero n hg.1), Q.order_zpow2 hC.existence3 hg.1, hg.2, hGEval]
    ring
  have hSpaceValue : ∀ (E : Divisor2 L (S.K i)) (f : S.K i), f ∈ riemannRochSpace2 L E → f ≠ 0 → ∀ Q,
      -E Q ≤ Q.order3 f := fun E f hf hfNeZero2 Q => (Q.upperTail_iff_of_ne_zero hfNeZero2).mp ((hC.spaceMono _ _ E f).mp hf Q)
  have build : ∀ f : S.K i, f ∈ riemannRochSpace2 L (n • (S.X i).K + (n • S.indicatorDivisor i + 0)) →
      (∀ Q : Place5 L (S.K i), (⟨i, Q⟩ : S.ComponentPlace) ∈ S.nodeSupport2 → Q.OrderAtLeast3 1 (f * S.gen ⟨i, Q⟩ ^ n)) →
      (Pi.single i f : ∀ j, S.K j) ∈ S.gluedDifferentials n 0 := by
    intro f hf hWitness
    have hVanish : ∀ β ∈ S.nodeSupport2,
        β.2.val ((Pi.single i f : ∀ j, S.K j) β.1 * S.gen β ^ n) = 0 := by
      rintro ⟨j, Q⟩ hβ
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact val_eq_zero_of_order_pos2 hC Q (hWitness Q hβ)
      · simp only [Pi.single_eq_of_ne hj, zero_mul]
        exact val_eq_zero_of_order_pos2 hC Q (Or.inl rfl)
    rw [hSkelProp n 0 _ (fun _ _ => rfl)]
    refine ⟨fun j => ?_, fun β hβ => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact hf
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · rw [hVanish β hβ, hVanish (S.other4 β) (S.swap_mem_branches_iff.mpr hβ), mul_zero]
  have hK := hC.degreeAdd L (S.K i) (S.X i)
  have hdi : S.d i = (S.X i).K.indexWeight + (S.indicatorDivisor i).indexWeight := Divisor2.degree_add3 _ _
  have hGWeight : G.indexWeight = n * (S.X i).K.indexWeight + n * (S.indicatorDivisor i).indexWeight := by
    rw [hG, Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_zsmul]
  have hd' : 0 < S.d i := hd
  have hNodeDivBounds : ∀ Q, 0 ≤ S.indicatorDivisor i Q ∧ S.indicatorDivisor i Q ≤ 1 := fun Q => by rw [hc Q]; split_ifs <;> simp
  refine ⟨fun h3 hP => ?_, fun h7 => ?_⟩
  ·
    obtain ⟨f, hfE, hfNeZero2, hfP⟩ := exists_section_ord_eq_neg_coeff hC (G - S.indicatorDivisor i) P (by
      rw [Divisor2.degree_sub, hGWeight]
      nlinarith)
    have hNodeDivP : S.indicatorDivisor i P = 0 := by simp [hc P, hP]
    have hSpaceF := hSpaceValue _ f hfE hfNeZero2
    refine ⟨Pi.single i f, build f ?_ ?_, ?_⟩
    · rw [hC.spaceMono]
      intro Q
      rw [Q.upperTail_iff_of_ne_zero hfNeZero2]
      have h1 : -(G Q - S.indicatorDivisor i Q) ≤ Q.order3 f := by simpa using hSpaceF Q
      have h2 := (hNodeDivBounds Q).1
      have h4 : (n • (S.X i).K + (n • S.indicatorDivisor i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      linarith
    · intro Q hQ
      rw [Q.upperTail_iff_of_ne_zero (mul_ne_zero hfNeZero2 (zpow_ne_zero n (hgen ⟨i, Q⟩).1)), hPlaceValue Q f hfNeZero2]
      have h1 := hSpaceF Q
      have h2 : S.indicatorDivisor i Q = 1 := by simp [hc Q, hQ]
      simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
      linarith
    · show P.val ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) ≠ 0
      rw [Pi.single_eq_same]
      apply val_ne_zero_of_ord_eq_zero hC P (mul_ne_zero hfNeZero2 (zpow_ne_zero n (hgen ⟨i, P⟩).1))
      rw [hPlaceValue P f hfNeZero2, hfP]
      simp [hNodeDivP]
  ·
    set E : Divisor2 L (S.K i) := G - (2 : ℤ) • S.indicatorDivisor i + Finsupp.single P (2 * S.indicatorDivisor i P - 1)
      with hE
    have hEEval : ∀ Q, E Q = G Q - 2 * S.indicatorDivisor i Q + if P = Q then 2 * S.indicatorDivisor i P - 1 else 0 :=
      fun Q => by by_cases h : P = Q <;> simp [hE, h]
    obtain ⟨f, hfE, hfNeZero2, hfP⟩ := exists_section_ord_eq_neg_coeff hC E P (by
      rw [hE, Divisor2.degree_add3, Divisor2.degree_sub, Divisor2.degree_zsmul, degree_single2, hGWeight]
      have := (hNodeDivBounds P).1
      have hSevenLe : 7 * S.d i ≤ n * S.d i := by nlinarith
      nlinarith)
    have hSpaceF := hSpaceValue _ f hfE hfNeZero2
    have hValMul : ∀ Q, Q.order3 (f * S.gen ⟨i, Q⟩ ^ n) = Q.order3 f + G Q := fun Q => hPlaceValue Q f hfNeZero2
    have hValP : P.order3 (f * S.gen ⟨i, P⟩ ^ n) = 1 := by
      rw [hValMul, hfP, hEEval]
      simp only [↓reduceIte]
      ring
    have hValGeTwo : ∀ Q, (⟨i, Q⟩ : S.ComponentPlace) ∈ S.nodeSupport2 → Q ≠ P → 2 ≤ Q.order3 (f * S.gen ⟨i, Q⟩ ^ n) := by
      intro Q hQ hNonzero
      have h1 := hSpaceF Q
      have hPQ : P ≠ Q := fun h => hNonzero h.symm
      rw [hEEval] at h1
      simp only [hPQ, ↓reduceIte, add_zero] at h1
      have h2 : S.indicatorDivisor i Q = 1 := by simp [hc Q, hQ]
      rw [hValMul]
      linarith
    have hg0 : ∀ Q, f * S.gen ⟨i, Q⟩ ^ n ≠ 0 := fun Q => mul_ne_zero hfNeZero2 (zpow_ne_zero n (hgen ⟨i, Q⟩).1)
    refine ⟨Pi.single i f, build f ?_ ?_, ?_, ?_⟩
    · rw [hC.spaceMono]
      intro Q
      rw [Q.upperTail_iff_of_ne_zero hfNeZero2]
      have h1 := hSpaceF Q
      have h2 := hNodeDivBounds Q
      have h3 := hNodeDivBounds P
      rw [hEEval] at h1
      have h4 : (n • (S.X i).K + (n • S.indicatorDivisor i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      split_ifs at h1 with hPQ
      · subst hPQ
        linarith
      · linarith
    · intro Q hQ
      rw [Q.upperTail_iff_of_ne_zero (hg0 Q)]
      by_cases hQP : Q = P
      · subst hQP
        rw [hValP]
      · linarith [hValGeTwo Q hQ hQP]
    · show P.order3 ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) = 1
      rw [Pi.single_eq_same]
      exact hValP
    · rintro ⟨j, Q⟩ hβ hNonzero
      by_cases hj : j = i
      · subst hj
        have hQP : Q ≠ P := fun h => hNonzero (by rw [h])
        show Q.OrderAtLeast3 2 ((Pi.single j f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_same, Q.upperTail_iff_of_ne_zero (hg0 Q)]
        exact hValGeTwo Q hβ hQP
      · show Q.OrderAtLeast3 2 ((Pi.single i f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_of_ne hj, zero_mul]
        exact Or.inl rfl

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
