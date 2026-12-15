/- Reading edition
Proves the automorphism lift statement, algebraic transfer under conjugation, independence
of generic combinations, permutation invariance of their index, and the generic sum value
formula.
-/

import P.Arithmetic.A.AlgebraicIndependenceExtensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

theorem exists_rational_function_field : LiftStatement2 := by
  intro M σ _
  refine ⟨⟨FractionRing (MvPolynomial σ M), inferInstance, inferInstance,
    algebraMap (MvPolynomial σ M) _ ∘ .X, (MvPolynomial.algebraicIndependent_X σ M).map'
      (f := IsScalarTower.toAlgHom M _ _) (IsFractionRing.injective _ _), eq_top_iff.2 fun z _ => ?_⟩, ?_⟩
  · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ M) z
    refine (mem_adjoin_range_iff _ _ _).2 ⟨a, b, ?_⟩
    simp only [MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_X_left_apply]
  intro E _ _ W W' h h'
  have key : ∀ W : σ → E, IsRationalFunctionBasis M W → ∃ e : FractionRing (MvPolynomial σ M) ≃ₐ[M] E,
      ∀ p, e (algebraMap (MvPolynomial σ M) _ (.X p)) = W p := fun W h =>
    ⟨h.free.aevalEquivField.trans ((equivOfEq h.top).trans topEquiv), fun p =>
      (h.free.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)⟩
  obtain ⟨e, he⟩ := key W h
  obtain ⟨e', hEquivEq⟩ := key W' h'
  exact ⟨e.symm.trans e', fun p => by rw [← he, ← hEquivEq]; simp⟩

theorem conjugation_algebraic_transfer : ConjugationStep := by
  intro hL F M E _ _ _ _ _ _ _ ι m W a A j hW hy i hi
  classical
  let δ : Fin m × ι → M := fun p => if p = (j, i) then 1 else 0
  obtain ⟨τ, hτ⟩ := (hL M _).2 E W (fun p => W p + algebraMap M E (δ p)) hW ⟨by
    simpa using hW.free.polynomial_aeval_of_transcendental (f := fun p => .X + .C (δ p))
      fun p => Polynomial.transcendental _ (by simp) (by simp), by
    rw [eq_top_iff, ← hW.top, adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    simpa using sub_mem (subset_adjoin M (range fun p => W p + algebraMap M E (δ p)) ⟨p, rfl⟩)
      (IntermediateField.algebraMap_mem _ (δ p))⟩
  have hTauEq : ∀ j', τ (point2 W a A (.inr j')) = point2 W a A (.inr j') + if j' = j then algebraMap M E (a i) else 0 :=
    fun j' => by
      simp only [point2, Sum.elim_inr, map_sum, map_mul, hτ, AlgEquiv.commutes, add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases h : j' = j
      · simp [δ, h, apply_ite, hi]
      · simp [δ, h]
  have h1 : IsAlgebraic (adjoin F (point2 W a A '' {.inr j}ᶜ)) (τ (point2 W a A (.inr j))) := by
    refine isAlgebraic_of_adjoin_algebraic (fun c => is_algebraic_of_mem_intermediate_field (IntermediateField.algebraMap_mem _ c)) ?_
      (is_algebraic_map_adjoin_image ((τ : E →ₐ[M] E).restrictScalars F) hy)
    rintro _ ⟨_, ⟨p | j', hp, rfl⟩, rfl⟩
    · refine is_algebraic_of_mem_intermediate_field ?_
      change τ (W p) ∈ _
      rw [hτ]
      refine add_mem (subset_adjoin _ _ ⟨.inl p, hp, rfl⟩) ?_
      by_cases h : p = (j, i) <;> simp [δ, h]
    · refine is_algebraic_of_mem_intermediate_field ?_
      change τ _ ∈ _
      rw [hTauEq, if_neg (by simpa using hp), add_zero]
      exact subset_adjoin _ _ ⟨_, hp, rfl⟩
  simpa [hTauEq] using h1.sub hy

theorem algebraic_independence_of_model : ModelIndependenceReduction := by
  intro hE hR hS F M E _ _ _ _ _ _ _ m x W A hx hW hA
  refine algebraicIndependent_of_finite_type' (RingHom.injective _) fun t _ _ j hj h => ?_
  rw [← isAlgebraic_adjoin_iff, isAlgebraic_adjoin_adjoin_iff] at h
  have h1 := hS F M E M m W id A j hW (is_algebraic_adjoin_mono2 (by
    rintro _ (⟨p, rfl⟩ | ⟨j', hj', rfl⟩)
    · exact ⟨.inl p, by simp, rfl⟩
    · exact ⟨.inr j', fun e => hj (Sum.inr_injective e ▸ hj'), rfl⟩) h)
  refine absurd (hE _ E _ _ _ (fun j' : {j' // j' ≠ j} => point2 W id A (.inr j')) (hR F M E _ _ x W hx hW).free
    fun i => ?_) (not_le.2 (Fintype.card_subtype_lt (x := j) (by simp)))
  rw [isAlgebraic_adjoin_adjoin_iff]
  refine is_algebraic_adjoin_mono2 (S := point2 W id A '' {.inr j}ᶜ) ?_ (isAlgebraic_of_adjoin_algebraic
    (fun c => is_algebraic_of_mem_intermediate_field (IntermediateField.algebraMap_mem _ c)) ?_
      (is_algebraic_map_adjoin_image (IsScalarTower.toAlgHom F M E) ((hA j).1 (x i))))
  · rintro _ ⟨p | j', hp, rfl⟩
    · exact .inl ⟨p, rfl⟩
    · exact .inr ⟨⟨j', by simpa using hp⟩, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact h1 c hc

theorem reindex_model_by_permutation : liftReduction := by
  intro hL F M E _ _ _ _ _ _ _ ι m W a A σ hW
  let e := σ.prodCongr (Equiv.refl ι)
  obtain ⟨τ, hτ⟩ := (hL M _).2 E W (W ∘ e) hW ⟨hW.free.comp _ e.injective, by
    rw [e.surjective.range_comp, hW.top]⟩
  have h1 : τ ∘ point2 W a (A ∘ σ) = point2 W a A ∘ e.sumCongr σ := by
    funext p
    cases p <;> simp [point2, hτ, e]
  have h2 : adjoin F (range (point2 W a A)) =
      (adjoin F (range (point2 W a (A ∘ σ)))).map (τ.restrictScalars F : E →ₐ[F] E) := by
    rw [adjoin_map, ← (e.sumCongr σ).surjective.range_comp, ← h1, range_comp]
    rfl
  rw [indexWeight, indexWeight, h2]
  exact Algebra.finrank_eq_of_equiv_equiv (intermediateFieldMap (τ.restrictScalars F) _).toRingEquiv
    τ.toRingEquiv rfl

theorem generic_sum_value_formula : GenericSumStep := by
  intro hG hO F M E _ _ _ _ _ _ _ r x W A v hx hp hW2
  let g : Fin r × M → Fin (r + 1) × M ⊕ Fin (r + 1) := fun p => .inl (p.1.succ, p.2)
  let h : Fin r → Fin (r + 1) × M ⊕ Fin (r + 1) := fun j => .inr j.succ
  have hw := algebraic_independent_over_disjoint_adjoin hp (range g ∪ range h) (fun i => .inl (0, i)) (fun i j e => by simpa using e)
    (by simp [g, h, Fin.succ_ne_zero])
  rw [image_union, ← range_comp _ h] at hw
  refine hG _ E M (algebraMap M E) _ (A 0) v hw (hO F M E r x _ _ hx
    (algebraic_independent_over_disjoint_adjoin hp _ h (fun i j e => by simpa [h] using e) (by simp [g, h])) fun j => sum_mem fun i _ =>
      mul_mem (subset_adjoin _ _ ⟨_, ⟨(j, i), rfl⟩, rfl⟩) (IntermediateField.algebraMap_mem _ _)) (hW2.of_constants_range_subset ?_)
  rintro _ ⟨c, rfl⟩
  refine ⟨⟨c, adjoin.mono F _ _ ?_ ((mem_adjoin_adjoin_iff_union _ _ _).1 c.2)⟩, rfl⟩
  rintro _ ((⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩)
  · exact ⟨_, by simp [g], rfl⟩
  · exact ⟨_, by simp [h, Fin.succ_ne_zero], rfl⟩
  · exact ⟨.inl (0, i), by simp, rfl⟩

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
