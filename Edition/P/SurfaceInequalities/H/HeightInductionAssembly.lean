/- Reading edition
Shows adding a unit vector raises a real coordinate sum by one, then combines uniformity,
arithmetic, local and height hypotheses to prove a statement by induction on total degree.
-/

import P.SurfaceInequalities.S.SpanNormLatticeRestriction
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem real_sum_add_single {J : Type} [Fintype J] (α : J →₀ ℕ) (j : J) :
    ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

theorem height_induction_assembly : VolumeUpperBoundReduction := by
  intro _ hSerreUniformity hArithmetic hLocal hFixedDegree hOriginBound hHeightBound L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S R hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := hLocal L Ω K t x ht hx B hB F y hy
  choose hFirst23 hSecond19 q hFirstProduct hSecondProduct using hW
  have n0 := (hFirst23 j₀).1
  obtain ⟨T, hT⟩ : ∃ T : J ⊕ J → Finset F, T = Sum.elim S R := ⟨_, rfl⟩
  have hW : ∀ j, IsAdmissible9 Ω S₀ (T j) := by rintro (j | j) <;> simp [hT, hFirst23, hSecond19]
  have hTBounded : ∀ j, HasNonzero2 (T j) := fun j => (hW j).2.1
  obtain ⟨C, hKeyIneq⟩ := hFixedDegree L Ω K t x ht hx B hB F y hy _ S₀ T hW
  have up : ∀ β a, HasWitness L t y B (boundedElements F (level2 K S₀ T β)) (fun _ : Unit => level2 K S₀ T β) a → ∀ γ,
      HasWitness L t y B (boundedElements F (level2 K S₀ T (β + γ))) (fun _ : Unit => level2 K S₀ T (β + γ)) (a + C * ∑ i, (γ i : ℝ)) := by
    intro β a h γ
    induction γ using finsupp_induction_add_single with
    | h0 => simpa using h
    | h γ j ih =>
      obtain ⟨ν, U, h1, h2, h3⟩ := ih
      obtain ⟨c, s, hs, k⟩ := hKeyIneq j
      rw [← add_assoc]
      obtain ⟨ν', U', a1, a2, a3, hMulBound⟩ := hSerreUniformity L Ω t ht F ν U (LinearMap.mulLeft Ω s)
        (productSet2 S₀ T (β + γ + Finsupp.single j 1)) h1.1
      have hI : NormBallContained (boundedElements F (level2 K S₀ T (β + γ + Finsupp.single j 1))) ν' U' := ⟨a1, fun b V hV ψ hψ hn => by
        obtain ⟨φ, m1, hPhiMem, e, hESpec, rfl⟩ := hMulBound b ψ hψ hn
        refine (valuationLevelSet_closed (Ω := Ω) _ V).2.1 _ ?_ _
          ((valuationLevelSet_closed _).sum2 hV hESpec fun s hs => mem_joinedRays_of_mem_prods n0 hTBounded _ hV.over hs)
        have hValPhiLe : V.valuation (algebraMap F K φ) ≤ divisorValue (level2 K S₀ T (β + γ)) V := h1.2 b V hV φ m1 hPhiMem
        have hValSLe : V.valuation (algebraMap F K s) ≤ divisorValue (finsetDivisor K (T j)) V := by
          rw [hs, map_sum]
          refine V.valuation.map_sum_le fun r _ => ?_
          rw [map_mul, map_mul, mapConstant, ← IsScalarTower.algebraMap_apply]
          exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hV.over _))).trans (valuation_le_budget_valClosure (hTBounded j) V r.2)
        change V.valuation (algebraMap F K (s * φ)) ≤ divisorValue _ V
        rw [productDivisor_add_single, divisorValue_add, map_mul, map_mul, mul_comm]
        exact mul_le_mul' hValPhiLe hValSLe⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3
      obtain ⟨hFirst24, hCardBound22⟩ := k _ _ rfl ν ν' U U' h1 h2 hI a2 a3
      refine ⟨ν', U', hI, by simpa using hFirst24, ?_⟩
      rw [real_sum_add_single]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linarith
  obtain ⟨n, hn⟩ := (Set.finite_range fun j => ((q j).length : ℝ)).bddAbove
  have ex : ∀ α : J →₀ ℕ, ∃ (β γ : J ⊕ J →₀ ℕ) (z : List F), level2 K S₀ T β = level2 K S₀ S α ∧
      ∑ i, (γ i : ℝ) = ∑ i, (α i : ℝ) ∧ AllNonconstant Ω z ∧ (z.length : ℝ) ≤ n * ∑ i, (α i : ℝ) ∧
      MutuallyComparable L Ω (level2 K S₀ T (β + γ)) (finsetDivisor K S₀ + (0 + listPoleDivisor K z)) := fun α => by
    induction α using finsupp_induction_add_single with
    | h0 => exact ⟨0, 0, [], by simp [level2, mono], by simp, by simp [AllNonconstant], by simp, fun V _ => by
        simp [level2, mono, listPoleDivisor_nil]⟩
    | h α j ih =>
      obtain ⟨β, γ, z, e1, e2, hProp16, hHeight29, hEq94⟩ := ih
      refine ⟨β + Finsupp.single (.inl j) 1, γ + Finsupp.single (.inr j) 1, z ++ q j, ?_, ?_, fun u hu => ?_, ?_,
        fun V hV => ?_⟩
      · rw [productDivisor_add_single, productDivisor_add_single, e1, hT]; rfl
      · rw [real_sum_add_single, real_sum_add_single, e2]
      · exact (List.mem_append.mp hu).elim (hProp16 u) (hFirstProduct j u)
      · rw [real_sum_add_single, List.length_append]
        push_cast
        linarith [hn ⟨j, rfl⟩]
      · rw [← add_assoc, add_right_comm β, productDivisor_add_single, productDivisor_add_single, add_assoc, divisorValue_add, hEq94 V hV, listPoleDivisor_append, hT,
          Sum.elim_inl, Sum.elim_inr, ← hSecondProduct j V hV, ← divisorValue_add]
        congr 1; abel
  have hP : IsHighDegreeRepresentable L t y B (finsetDivisor K S₀ + 0) := by simpa [level2, mono] using slotIndex_of_congruence hArithmetic hL hW (.inl j₀) 0
  obtain ⟨C', hC'⟩ := hHeightBound L Ω K t x ht hx B hB F y hy _ y hP (nonconstant_singleton_of_map_eq hx hy)
  refine ⟨max (C + n) (C' - scaledIntersection Ω y B (finsetDivisor K S₀) (finsetDivisor K S₀) / 2), fun α ν U hI hr => ?_⟩
  obtain ⟨β, γ, z, e1, e2, hProp16, hHeight29, hEq94⟩ := ex α
  obtain ⟨ν₁, U₁, h1, h2, h3⟩ := up β (scaledIntersection Ω y B (level2 K S₀ S α) (level2 K S₀ S α) / 2 - avgLogCovolume ν U)
    ⟨ν, U, e1 ▸ hI, by simpa [e1] using hr, by simp [e1]⟩ γ
  obtain ⟨ν₂, U₂, hFirst24, hCardBound22, hBound⟩ := hOriginBound L Ω K t x ht hx B hB F y hy F Unit _ _ (valuationLevelSet_localData (finsetDivisor K S₀)) z 0 _ trivial hProp16
    (fun _ => hP) ⟨ν₁, U₁, h1.of_mutually_comparable hEq94, by simpa only [hEq94.toMvPolynomial3.fiberEulerCharacteristic hB] using h2, by
      simpa only [hEq94.toMvPolynomial3.scaledIntersection hB hEq94.toMvPolynomial3] using h3⟩
  have hC0 := hC' 0 ν₂ U₂ (by simpa using hFirst24) (by simpa using hCardBound22)
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero, e2, Nat.cast_zero, zero_mul, zero_add] at hBound hC0
  have s0 : 0 ≤ ∑ i, (α i : ℝ) := by positivity
  nlinarith [le_max_right (C + n) (C' - scaledIntersection Ω y B (finsetDivisor K S₀) (finsetDivisor K S₀) / 2),
    mul_le_mul_of_nonneg_right (le_max_left (C + n) (C' - scaledIntersection Ω y B (finsetDivisor K S₀) (finsetDivisor K S₀) / 2)) s0]

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
