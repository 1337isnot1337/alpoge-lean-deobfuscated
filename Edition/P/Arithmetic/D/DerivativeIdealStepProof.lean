/- Reading edition
Proves the derivative ideal step by expanding a derivation applied to a polynomial
evaluation into the derivative term plus derivations of the coefficients.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem derivation_aeval_eq2 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {K : IntermediateField Ω F}
    (a : Derivation ℤ F F) (e : F) (q : Polynomial K) :
    a (aeval e q) = aeval e (derivative q) * a e + q.sum (fun k c => e ^ k * a (c : F)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, derivative_add, map_add, hp, hq, Polynomial.sum_add_index]
    · ring
    · intro i; simp
    · intro i c c'; simp [mul_add]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow]
    have hn : ((n : K) : F) = (n : F) := map_natCast (algebraMap K F) n
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, IntermediateField.coe_mul, hn]
    ring

theorem derivative_ideal_step_holds : DerivativeIdealStep := by
  intro hG hGLePow hAMem hGEstimate hSubMem hSE hDAux L Ω F _ _ _ _ _ b hb w z a hw hfin hc hz
  have : FiniteDimensional Ω⟮z⟯ F := hfin
  have hDLe : ∀ r : Ω⟮z⟯, w (a r) ≤ w r := hDAux L Ω F b hb w z a hw hc hz
  have hTranscendental : Transcendental Ω z := ((hG L Ω F b hb) w z hw).2.1
  obtain ⟨n, v, hNonzero, hEvalEq⟩ := hGEstimate L Ω F b hb z hTranscendental hfin
  obtain ⟨i0, hEval⟩ := (hEvalEq w).1 hw
  obtain ⟨r, e, hSpan, hBasisNorm⟩ := hSubMem L Ω F b hb z (Fin (n + 1)) v i0 hfin hEvalEq
  have hSupSum : ∀ c : Fin r → Ω⟮z⟯, supValuation3 v (∑ i, c i • e i) = Finset.univ.sup fun i => w (c i : F) := by
    intro c
    rw [hBasisNorm c]
    simp only [Valuation.comap_apply, IntermediateField.algebraMap_apply, hEval]
  have he1 : ∀ k, supValuation3 v (e k) = 1 := by
    intro k
    have h := hSupSum (Pi.single k 1)
    have hs : ∑ i, (Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i • e i = e k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · have := Finset.le_sup (f := fun i => w ((Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i : F))
        (Finset.mem_univ k)
      simpa using this
  have hLeSup : ∀ f, w f ≤ supValuation3 v f := fun f => hEval ▸ le_supValuation2 v f i0
  have hbound : ∀ C : ℝ≥0, 1 ≤ C → (∀ j, w (a (e j)) ≤ C) → ∀ f, w (a f) ≤ C * supValuation3 v f := by
    intro C hCoeffBound hDerivBound f
    have hf : f ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [hSpan]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).1 hf
    rw [hSupSum, map_sum]
    apply Valuation.map_sum_le
    intro k _
    have hCoeffLeSup : w (c k : F) ≤ Finset.univ.sup fun i => w (c i : F) :=
      Finset.le_sup (f := fun i => w (c i : F)) (Finset.mem_univ k)
    have hBasisLeOne : w (e k) ≤ 1 := (hLeSup (e k)).trans (he1 k).le
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply Valuation.map_add_le
    · rw [map_mul, mul_comm C]
      exact mul_le_mul' hCoeffLeSup (hDerivBound k)
    · rw [map_mul]
      calc w (e k) * w (a (c k : F)) ≤ 1 * w (c k : F) := mul_le_mul' hBasisLeOne (hDLe (c k))
        _ ≤ C * Finset.univ.sup fun i => w (c i : F) := by
          rw [one_mul]; exact hCoeffLeSup.trans (le_mul_of_one_le_left (by positivity) hCoeffBound)
  have hDerivLeOne : ∀ j, w (a (e j)) ≤ 1 := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨witnessIndex, hj1⟩ := hcon
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => w (a (e j))) ⟨witnessIndex, Finset.mem_univ _⟩
    have hOneLt : 1 < w (a (e j)) := lt_of_lt_of_le hj1 (hj witnessIndex (Finset.mem_univ _))
    have hBoundApplied := hbound (w (a (e j))) hOneLt.le (fun k => hj k (Finset.mem_univ _))
    have hValLeOne : ∀ i, v i (e j) ≤ 1 := fun i => (le_supValuation2 v (e j) i).trans (he1 j).le
    obtain ⟨q, hq⟩ := hSE L Ω F b hb z (Fin (n + 1)) v hfin hEvalEq (e j) hValLeOne
    obtain ⟨hqc, -, hDerivZero⟩ := hq i0
    rw [hEval] at hqc hDerivZero
    have hsum : w (q.sum fun k c => e j ^ k * a (c : F)) ≤ 1 := by
      rw [Polynomial.sum_def]
      apply Valuation.map_sum_le
      intro k _
      rw [map_mul, map_pow]
      have hValELeOne : w (e j) ≤ 1 := hEval ▸ hValLeOne i0
      calc w (e j) ^ k * w (a (q.coeff k : F)) ≤ 1 * 1 :=
            mul_le_mul' (pow_le_one₀ (by positivity) hValELeOne) ((hDLe _).trans (hqc k))
        _ = 1 := one_mul 1
    have hEqDeriv : w (aeval (e j) (derivative q) * a (e j)) = w (a (e j)) := by
      rw [map_mul, hDerivZero, one_mul]
    have heq : w (a (aeval (e j) q)) = w (a (e j)) := by
      rw [derivation_aeval_eq2, w.map_add_eq_of_lt_left (by rw [hEqDeriv]; exact lt_of_le_of_lt hsum hOneLt), hEqDeriv]
    have hEvalLtOne : supValuation3 v (aeval (e j) q) < 1 := (supValuation_lt_iff one_pos).2 fun i => (hq i).2.1
    have h := hBoundApplied (aeval (e j) q)
    rw [heq] at h
    exact absurd h (not_le.2 (mul_lt_of_lt_one_right (lt_trans one_pos hOneLt) hEvalLtOne))
  have hsup : ∀ f, w (a f) ≤ supValuation3 v f := fun f => by
    simpa using hbound 1 le_rfl hDerivLeOne f
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hwf : 0 < w f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hf)
  have hSupPos : 0 < supValuation3 v f := lt_of_lt_of_le hwf (hLeSup f)
  have hs0 : 0 < w f / supValuation3 v f := div_pos hwf hSupPos
  have hs1 : w f / supValuation3 v f ≤ 1 := div_le_one_of_le₀ (hLeSup f) (by positivity)
  have hValuation : ∀ i, IsValueGroupPreservingExtension b (v i) := fun i =>
    (hGLePow L Ω F b hb (v i) z ((hEvalEq (v i)).2 ⟨i, rfl⟩)).2.2 inferInstance
  obtain ⟨u, hu⟩ := hAMem L Ω F b hb (Fin (n + 1)) v hNonzero hValuation (fun i => if i = i0 then 1 else 0)
    (w f / supValuation3 v f) hs0
  have hu0 : w (u - 1) < 1 := by
    have := hu i0
    simp only [hEval, ↓reduceIte] at this
    exact lt_of_lt_of_le this hs1
  have hwu : w u = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := 1) (y := u) (by rw [map_one]; exact hu0)
    rwa [map_one] at this
  have hLtRatio : ∀ i, i ≠ i0 → v i u < w f / supValuation3 v f := by
    intro i hi
    have := hu i
    simpa [hi] using this
  have hSupLeOne : supValuation3 v u ≤ 1 := supValuation_le_iff.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, hEval, hwu]
    · exact (hLtRatio i hi).le.trans hs1
  have hSupMulLe : supValuation3 v (u * f) ≤ w f := supValuation_le_iff.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, hEval, map_mul, hwu, one_mul]
    · rw [map_mul]
      calc v i u * v i f ≤ (w f / supValuation3 v f) * supValuation3 v f := mul_le_mul' (hLtRatio i hi).le (le_supValuation2 v f i)
        _ = w f := div_mul_cancel₀ _ (ne_of_gt hSupPos)
  have hLeibniz : u * a f = a (u * f) - f * a u := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h1 : w (a (u * f)) ≤ w f := (hsup _).trans hSupMulLe
  have h2 : w (f * a u) ≤ w f := by
    rw [map_mul]; exact mul_le_of_le_one_right (by positivity) ((hsup u).trans hSupLeOne)
  calc w (a f) = w (u * a f) := by rw [map_mul, hwu, one_mul]
    _ = w (a (u * f) - f * a u) := by rw [hLeibniz]
    _ ≤ max (w (a (u * f))) (w (f * a u)) := Valuation.map_sub _ _ _
    _ ≤ w f := max_le h1 h2

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
