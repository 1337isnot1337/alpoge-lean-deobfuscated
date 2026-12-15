/- Reading edition
Combines valuation estimates, reduction to residue fields and the divergence identity to
show the diagonal determinant sum and scaled wedge evaluations of a form lie in the
valuation ring.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace local_wedge_boundedness_reduction

open ArithmeticCore.V.SchemeSetting2

variable {K : Type} [Field K]

theorem det_mem_valuation_subring5 {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact prod_mem fun i _ => h _ _
  · rw [Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun i _ => h _ _)

theorem valuation_mul_lt_one_of_mem2 (O : ValuationSubring K) {a r : K} (ha : O.valuation a < 1) (hr : r ∈ O) :
    O.valuation (a * r) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hr)) ha

variable [Algebra ℂ K]

theorem diagonal_and_scaled_evaluation_mem (hValuation17 : ModelDivisorHasUniformizerAndConstants) (hLocalReduction : wedgeDivergenceIdentity) (hAuxReduction2 : logFormEvaluationIntegrality) (hReduction62 : WedgeDerivativeIntegralityOfClosedness)
    {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (hclosed : ∀ p', p = p' + 1 → logFormClosedInDegree p') (hData31 : HasTrdeg2 ℂ K (p + 1))
    (hDivisorial7 : IsGlobalLogForm (wedgeSum ℂ c y)) (X : ImportedModel ℂ K) (O : ValuationSubring K)
    (hO : IsModelCenter X O) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
    (hD : IsDualDifferentialBasis D z) (hzMem30 : ∀ l, z l ∈ O) (hDerivMem27 : ∀ a, ∀ w ∈ O, D a w ∈ O)
    (hT : (∀ i, O.valuation (z i) = 1) → (∀ a, c a ∈ O) ∧ ∀ a j, y a j ∈ O) :
    wedgeDerivativeEvaluation D c y ∈ O ∧ ∀ l, wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
  classical
  obtain ⟨hconst, π, hπ⟩ := hValuation17 ℂ K X O hO
  by_cases hUnit28 : ∀ i, O.valuation (z i) = 1
  · obtain ⟨hc, hy⟩ := hT hUnit28
    have hcons : ∀ r : K, r ∈ O → ∀ a, jacobianDet7 D (Fin.cons r (y a)) ∈ O := by
      intro r hr a
      unfold jacobianDet7
      refine det_mem_valuation_subring5 O _ fun k j => ?_
      rw [Matrix.of_apply]
      refine hDerivMem27 k _ ?_
      exact Fin.cases (by simpa using hr) (fun j => by simpa using hy a j) j
    refine ⟨?_, fun l => mul_mem ?_ (prod_mem fun i _ => hzMem30 i)⟩
    · unfold wedgeDerivativeEvaluation; exact sum_mem fun a _ => hcons _ (hc a) a
    · unfold wedgeEvaluation; exact sum_mem fun a _ => mul_mem (hc a) (hcons _ (hzMem30 l) a)
  push Not at hUnit28
  obtain ⟨i, hi⟩ := hUnit28
  have hilt : O.valuation (z i) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hzMem30 i)) hi
  have hDz : D i (z i) = 1 := by simpa using hD.1 i i
  have hPiNe : π ≠ 0 := hπ.1.1
  have hPiMem : π ∈ O := (O.valuation_le_one_iff _).mp ((hπ.1.2 π).mpr le_rfl).le
  have hValPiLt : O.valuation π < 1 := (hπ.1.2 π).mpr le_rfl
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm ((hπ.1.2 _).mp hilt) (not_lt.mp fun hlt => ?_)
    have hvw : O.valuation (z i / π) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hPiNe))]
      exact hlt
    have hQuotMem : z i / π ∈ O := (O.valuation_le_one_iff _).mp hvw.le
    have hzi : z i = π * (z i / π) := by rw [mul_div_cancel₀ _ hPiNe]
    have hValDzLt : O.valuation (D i (z i)) < 1 := by
      rw [hzi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem2 O hValPiLt (hDerivMem27 i _ hQuotMem))
        (valuation_mul_lt_one_of_mem2 O hvw (hDerivMem27 i _ hPiMem))
    rw [hDz, map_one] at hValDzLt
    exact lt_irrefl _ hValDzLt
  have hdisc : IsDiscreteUniformizer O (z i) := by
    refine ⟨⟨fun h0 => by simp [h0] at hDz, fun a => ?_⟩, fun a ha => ?_⟩
    · rw [heq]; exact hπ.1.2 a
    · rw [heq]; exact hπ.2 a ha
  obtain ⟨hfi, hfl⟩ := hAuxReduction2 ℂ K p t O D z c y i hD hDerivMem27 hdisc (hDivisorial7 O hconst)
  have hProdMem : ∀ l, wedgeEvaluation D c y (z l) * ∏ k ∈ Finset.univ.erase l, z k ∈ O := by
    intro l
    by_cases hl : l = i
    · subst hl; exact mul_mem hfi (prod_mem fun k _ => hzMem30 k)
    · rw [← Finset.mul_prod_erase (Finset.univ.erase l) z
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩), ← mul_assoc,
        mul_comm (wedgeEvaluation D c y (z l)) (z i)]
      exact mul_mem (hfl l) (prod_mem fun k _ => hzMem30 k)
  refine ⟨?_, hProdMem⟩
  obtain _ | p' := p
  · rw [← hLocalReduction ℂ K 0 t D z c y hD]
    refine sum_mem fun l _ => hDerivMem27 l _ ?_
    rw [Subsingleton.elim (α := Fin 1) l i]; exact hfi
  · exact hReduction62 K X p' t O D z c y i (hclosed p' rfl) hData31 hO hD hzMem30 hDerivMem27 hdisc.1 hDivisorial7

end local_wedge_boundedness_reduction

theorem local_wedge_boundedness_reduction : LocalWedgeBoundednessReduction := by
  intro hBase hValuation17 hAux hDual hLocalReduction hAuxReduction2 hReduction62 K _ _ p t c y hclosed minConjHeight hData31 hDivisorial7
  classical
  obtain ⟨X, hX, hXm⟩ := hBase ℂ K (p + 1)
    (Finset.univ.image c ∪ Finset.univ.image fun idx : Fin t × Fin p => y idx.1 idx.2) minConjHeight hData31
  refine ⟨X, hX, fun b q hq => ?_⟩
  obtain ⟨z, hz, hzBound, hT⟩ := hXm b q hq
  obtain ⟨D, hD, hDSpec⟩ := (hDual ℂ K (p + 1) z).2 X b q hData31 hzBound
  have key : ∀ (O : ValuationSubring K) (r : PrimeSpectrum (X.chart2 b)), O ≠ ⊤ → r ≤ q →
      (O : Set K) = X.localRing2 b r →
      wedgeDerivativeEvaluation D c y ∈ O ∧ ∀ l, wedgeEvaluation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
    intro O r hO hr hEq92
    have hsub : X.localRing2 b q ⊆ O := by rw [hEq92]; exact local_ring_antitone hr
    refine local_wedge_boundedness_reduction.diagonal_and_scaled_evaluation_mem hValuation17 hLocalReduction hAuxReduction2 hReduction62 c y hclosed hData31 hDivisorial7 X O
      ⟨hO, b, r, hEq92⟩ D z hD (fun l => hsub (hz l)) (fun a w hw => ?_) (fun h => ?_)
    · have hw' : w ∈ (O : Set K) := hw
      rw [hEq92] at hw'
      have h2 := hDSpec r hr a w hw'
      rw [← hEq92] at h2
      exact h2
    · have h2 := hT O hsub h
      refine ⟨fun a => h2 _ (by simp), fun a j => h2 _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩
  refine ⟨z, D, hD, fun l => ⟨hz l, hDSpec q le_rfl l⟩, ?_, fun l => ?_⟩
  · exact hAux ℂ K X (p + 1) b q _ hData31 hX fun O r hO hr hEq92 => (key O r hO hr hEq92).1
  · exact hAux ℂ K X (p + 1) b q _ hData31 hX fun O r hO hr hEq92 => (key O r hO hr hEq92).2 l

end ArithmeticCore.imports
