/- Reading edition
Uses monomials in algebraically independent generic combinations, multiplied into a
filtration of bounded function spans, to establish the lower dimension bound for multiples
of a logarithmic size.
-/

import P.Arithmetic.A.AlgebraicIndependenceExtensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

namespace MonomialFiltration

theorem linear_independent_monomial_mul_smul {K E κ τ : Type} [Field K] [Field E] [Algebra K E] {m : ℕ} {y : Fin m → E}
    (hy : AlgebraicIndependent K y) {α : κ → Fin m →₀ ℕ} (hα : Function.Injective α) {e : τ → E}
    (hl : LinearIndependent (adjoin K (range y)) e) {f : E} (hfNe9 : f ≠ 0) :
    LinearIndependent K fun p : κ × τ => (∏ j, y j ^ α p.1 j) * (f * e p.2) := by
  let b : κ → adjoin K (range y) := fun k =>
    ⟨∏ j, y j ^ α k j, prod_mem fun j _ => pow_mem (subset_adjoin K (range y) ⟨j, rfl⟩) _⟩
  have hb : LinearIndependent K b := by
    refine .of_comp (adjoin K (range y)).val.toLinearMap ?_
    convert ((MvPolynomial.basisMonomials (Fin m) K).linearIndependent.map' (MvPolynomial.aeval y).toLinearMap
      (LinearMap.ker_eq_bot.2 hy)).comp α hα using 1
    funext k
    simp [b, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  exact linearIndependent_smul (c := fun i => f * e i) hb (hl.map' (LinearMap.mulLeft (adjoin K (range y)) f)
    (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hfNe9)))

variable (F K E : Type) {M : Type} [Field F] [Field M] [Field K] [Field E] [Algebra F M] [Algebra M E] [Algebra K E]

def U (A : Finset M) (k : ℕ) : Submodule K E := Submodule.span K (algebraMap M E '' boundedSections F (k • logSize id A))

variable {F K E} {A : Finset M}

theorem mul {k l : ℕ} {z z' : E} (hz : z ∈ U F K E A k) (hz' : z' ∈ U F K E A l) : z * z' ∈ U F K E A (k + l) := by
  have := Submodule.mul_mem_mul hz hz'
  rw [U, U, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, by rw [add_nsmul]; exact boundedSections.mul ha hb, map_mul _ _ _⟩

theorem one_mem4 (k : ℕ) : (1 : E) ∈ U F K E A k :=
  Submodule.subset_span ⟨1, boundedSections.mono (nsmul_nonneg (logSize_nonneg _ _) k) boundedSections.one_mem4, map_one _⟩

theorem prod_mem_sum {σ : Type} {y : σ → E} (hy : ∀ j, y j ∈ U F K E A 1) (β : σ → ℕ) (s : Finset σ) :
    ∏ j ∈ s, y j ^ β j ∈ U F K E A (∑ j ∈ s, β j) := by
  classical
  have hPowMem : ∀ j (k : ℕ), y j ^ k ∈ U F K E A k := fun j k => by
    induction k with
    | zero => simpa using one_mem4 0
    | succ k h => rw [pow_succ]; exact mul h (hy j)
  induction s using Finset.induction_on with
  | empty => simpa using one_mem4 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul (hPowMem _ _) ih

end MonomialFiltration

open MonomialFiltration in
theorem model_linear_combination_reduction : LowerBoundStep := by
  intro hD hI hM F M E _ _ _ _ _ _ _ m W A hW hA hF
  classical
  let y : Fin m → E := fun j => ∑ i ∈ A, W (j, i) * algebraMap M E i
  have hy : AlgebraicIndependent (adjoin F (range W)) y := by
    have := algebraic_independent_over_disjoint_adjoin hF.free (range .inl) .inr Sum.inr_injective (by simp)
    rwa [← range_comp] at this
  have hr : range (point2 W id fun _ => A) = range W ∪ range y := Sum.elim_range _ _
  obtain ⟨e, he, hl⟩ := (hI F M E _).1 (range W)
    (fun z hz => subset_adjoin _ _ (by rw [hr]; exact .inl hz)) hW.top hF.fin
  have hl' : LinearIndependent (adjoin (adjoin F (range W)) (range y)) e := by
    have : ∀ N : IntermediateField F E, N = adjoin F (range (point2 W id fun _ => A)) → LinearIndependent N e := by
      rintro _ rfl
      exact hl
    exact this ((adjoin (adjoin F (range W)) (range y)).restrictScalars F) (by rw [adjoin_adjoin_left, hr])
  choose e₀ he₀ using he
  obtain ⟨c, f, hfNe9, hf⟩ := hD F M A (Finset.univ.image e₀) hA
  refine ⟨c, fun n => (hI F M E (adjoin F (range W))).2 _ _ ?_⟩
  obtain ⟨α, hα, hn⟩ := hM m n
  have hyU : ∀ j, y j ∈ U F (adjoin F (range W)) E A 1 := fun j => sum_mem fun i hi =>
    (U F (adjoin F (range W)) E A 1).smul_mem ⟨W (j, i), subset_adjoin F (range W) ⟨_, rfl⟩⟩
      (Submodule.subset_span ⟨i, by simpa using boundedSections.logSize id hi, rfl⟩)
  refine HasIndependentFamily.of_card_le _ (fun p => ?_) (linear_independent_monomial_mul_smul hy hα hl' ((map_ne_zero (algebraMap M E)).2 hfNe9))
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, indexWeight])
  have h1 : algebraMap M E f * e p.2 ∈ U F (adjoin F (range W)) E A c := Submodule.subset_span
    ⟨_, ((boundedSections.mem_sub_logSize_iff _ _).1 hf).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p.2)), by rw [map_mul, ← he₀, id]⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hn p.1)
  have := mul (mul (prod_mem_sum hyU (α p.1) .univ) (one_mem4 k)) h1
  rw [mul_one] at this
  have h2 : ∀ n', n' = ∑ j, α p.1 j + k → _ ∈ U F (adjoin F (range W)) E A (n' + c) := fun _ e => e ▸ this
  exact h2 n hk

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
