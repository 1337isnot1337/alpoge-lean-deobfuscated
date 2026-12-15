/- Reading edition
Proves that generator families with equal span and homogeneous degree preserve the nice
system property, then combines several structural hypotheses into a determinant-based
equivalence for complex homogeneous families.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.N.NonzeroMinorFromInjectivity

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.E.NiceSystemSpan
variable {N n d a b : ℕ} {k J J' : Type} [Field k] [Fintype J] [Fintype J'] {G : J → Poly2 N k} {G' : J' → Poly2 N k}
omit [Fintype J] [Fintype J'] in
theorem span_le_of_submodule_span_le (e : Submodule.span k (Set.range G') ≤ Submodule.span k (Set.range G)) : gen G' ≤ gen G :=
  Ideal.span_le.2 fun _ hf => Submodule.span_subset_span k (Poly2 N k) _ (e (Submodule.subset_span hf))
theorem isNiceSystem_of_span_eq (o : DirectionsIncluded) (e : Submodule.span k (Set.range G') = Submodule.span k (Set.range G)) (hG : ∀ j, (G' j).IsHomogeneous d) (h : IsNiceSystem n d a b G) : IsNiceSystem n d a b G' := by
  have g : gen G' = gen G := le_antisymm (span_le_of_submodule_span_le e.le) (span_le_of_submodule_span_le e.ge)
  refine ⟨⟨hG, (o.smooth N _ k J J' G G' 1 (g.trans (o.move N k _ 1).1.symm)).2 h.1.2.1, ?_⟩, ?_⟩
  · rw [g]
    exact h.1.2.2
  · rw [g, e]
    exact h.2
end ProjectiveVarieties2.E.NiceSystemSpan

namespace ProjectiveVarieties2.E
open NiceSystemSpan
theorem determinant_criterion_assembly : DirectionsIncluded → ArithmeticToolkit → Irred2 → CanonicalFormExistence → SmoothnessJacobianCriterion → LinearNormalityCriterion → CanonicalFormCriterion → EffectiveDataCriterion := by
  intro o _ hExistsTorsion congSubgroup chooseInv scale_chain_iff scale_step_iff s N n d a b G hG
  obtain ⟨p1, p2, hp1, hp2, -⟩ := o.determinantForm s N d ℂ G hG
  have le : Submodule.span ℂ (Set.range (components3 d (determinantForm G))) ≤ Submodule.span ℂ (Set.range G) := Submodule.span_le.2 (Set.range_subset_iff.2 hp1)
  have eq : determinantForm G ≠ 0 → Submodule.span ℂ (Set.range (components3 d (determinantForm G))) = Submodule.span ℂ (Set.range G) := fun h => by
    obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h
    exact le_antisymm le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff _ hα).1 (hp2 α j)))
  have hGen := (o.linearSubst4 s N ℂ (determinantForm G)).2.2.2.2.2.2.1
  constructor
  · intro hObj e
    obtain ⟨⟨-, hHomogeneous19, e₀, γ, cn⟩, nm⟩ := isNiceSystem_of_span_eq o (eq hObj.ne).symm hG hObj.nice
    have hTorsion := hExistsTorsion s N n d a b ℂ _ hObj
    rw [defectIdeal, le_antisymm (span_le_of_submodule_span_le le) (span_le_of_submodule_span_le (eq hObj.ne).ge)] at hTorsion
    obtain ⟨x, hx⟩ : ∃ x, On2 (gen G) (RingHom.id ℂ) x := by
      by_contra hn
      obtain ⟨α, hα⟩ := support_nonempty.2 hObj.ne
      have := (Finset.mem_filter.1 (hObj.isMultihomogeneous_action hα)).2 0
      obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne hObj.pos.ne')
      exact one_ne_zero (congrFun (nm.1 ℂ (RingHom.id ℂ) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
    obtain ⟨w, -, li, -⟩ := cn.2 ℂ _ x hx.1 hx.2
    have nN : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
    refine ⟨⟨hObj.pos, nN⟩, hG, fun Y z => ?_, (chooseInv N d ℂ _ G hG _).1 hHomogeneous19 e, (scale_chain_iff N d ℂ _ G hG _ hHomogeneous19).2 nm e,
      fun h => (scale_step_iff N d ℂ _ G hG n a b e nN hHomogeneous19).2 (congSubgroup N n d a b ℂ _ G hG hTorsion e fun l => ?_)⟩
    · obtain ⟨I, hI⟩ := hObj.trans
      have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => Y r.1 r.2) (funext fun q => (hGen Y I q).symm.trans (by rw [z]; rfl))
      exact Matrix.ext fun i j => congrFun this (i, j)
    · obtain ⟨q, -, hq⟩ := h l
      rw [hq]
      exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h
    obtain ⟨⟨d0, nN⟩, -, inj, -⟩ := h 0
    have ne : determinantForm G ≠ 0 := fun z => by
      have := congrFun (congrFun (inj 1 (by rw [z]; simp [matrixAction2])) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this
    have hHomogeneous19 := (chooseInv N d ℂ _ G hG _).2 fun e => (h e).2.2.2.1
    have hs : ∀ j, (withJacobianMinors (N - (n + 1)) G j).IsHomogeneous (Sum.elim (fun _ => d) (fun _ => (N - (n + 1)) * (d - 1)) j) :=
      Sum.forall.2 ⟨hG, fun u => (o.gen N ℂ _ G).2.2.1 d _ hG u.1 u.2⟩
    obtain ⟨u, e, u0, hu⟩ := o.hSolutions N ℂ _ ℂ (withJacobianMinors (N - (n + 1)) G) _ (RingHom.id ℂ) hs fun K _ ψ x hx => by
      have z := (((o.gen N ℂ _ (withJacobianMinors (N - (n + 1)) G)).1 K _ x).1.1 hx).2
      obtain ⟨ι, κ, g, -, g2⟩ := hHomogeneous19 K _ x (((o.gen N ℂ _ G).1 K _ x).1.2 ⟨hx.1, fun j => z (.inl j)⟩)
      exact g2 ((eval₂_mul _ _).trans (mul_eq_zero_of_right _ (z (.inr (ι, κ)))))
    have cn := (scale_step_iff N d ℂ _ G hG n a b e nN hHomogeneous19).1 ((h e).2.2.2.2.2 fun l => by
      have m := Ideal.mul_mem_left _ (C u⁻¹) (hu l)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (show u ≠ 0 from u0), map_one, one_mul] at m
      obtain ⟨q, hBoundedDef, hScalarsFormula⟩ := ((o.gen N ℂ _ (withJacobianMinors (N - (n + 1)) G)).2.1 _ hs).2.2 _ m e (isHomogeneous_X_pow l e)
      exact ⟨q, fun j => ⟨(hBoundedDef j).1.totalDegree_le.trans (Nat.sub_le _ _), fun _ => trivial⟩, hScalarsFormula⟩)
    refine ⟨d0, ne, p1, p2, ?_, isNiceSystem_of_span_eq o (eq ne) (((o.components3 s N d).2 ℂ _ p1).1) ⟨⟨hG, hHomogeneous19, e, cn⟩, (scale_chain_iff N d ℂ _ G hG _ hHomogeneous19).1 fun e => (h e).2.2.2.2.1⟩, ?_⟩
    · rw [eq ne]
      exact (finrank_range_le_card G).trans_eq (Fintype.card_fin _)
    · refine exists_det_ne_zero_of_injective (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) (determinantForm G)).coeff α) fun y hy => funext fun r => ?_
      exact congrFun (congrFun (inj (.of fun i j => y (i, j)) (MvPolynomial.ext _ _ fun α => (hGen _ (fun _ => α) r).trans (hy α))) r.1) r.2
end ProjectiveVarieties2.E
