/- Reading edition
Derives a definability statement for relations over sigma-indexed parameter families by
combining definable logic, height hypotheses and a thinness condition on the indexed
spaces.
-/

import P.Vojta.D.DefinableRelationsAndCoordinateImages

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial Module Coordinates4 BogomolovMiyaokaYauTheory DefinableRelations
open scoped Classical

theorem sigma_relation_definability_holds : AlgebraicMapImplication := by
  intro hP hLiftMap D T hR hH P _ V κ _ a R hThinSet hIndexBound thin I _ S hS
  have d : IsDefinableRelation (fun p : Σ π, I π => V p.1 ⊕ Unit) fun p y => R p.1 (y ∘ .inl) ∧
      y (.inr ()) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    D.and (definable_relation_reindex (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) hIndexBound (.sigma2 .id') fun _ => Sum.inl)
      (definable_coordinate_graph D T (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) hS.2 (fun _ => Sum.inl) fun _ => Sum.inr ())
  obtain ⟨c₀, hcZeroSpec2, hc₀⟩ := hR (Σ π, I π) _ (fun p => κ p.1) (fun p j => Sum.inl (a p.1 j)) _ (hThinSet.comp (.sigma2 .id')) d
  obtain ⟨c, hConstSpec, hc⟩ := hcZeroSpec2.exists_uniform_sigma_size_bound
  have hSizeSecond := hS.1.2
  refine ⟨fun π => Nat.card (I π) * (c π + 1) ^ 2 + c π, by fun_prop, fun π σ y v hy => ?_⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  let s : I π → Qbar := S π ⟨Qbar, y, v⟩
  have key : ∀ i, ht ![s i] ≤ (c π + 1) ^ 2 * (ht (y ∘ a π) + 1) ∧ TangentFrame.ForallNumberField fun F _ _ _ =>
      (∀ j, IsInBaseField F (y (a π j))) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (s i) q = 0 := by
    intro i
    obtain ⟨p, hp, hz, t, ht⟩ := hc₀ ⟨π, i⟩ (Sum.elim (σ ∘ y) fun _ => σ (s i)) (.inr ())
      ⟨hy, (DefinableRelations.map hS π σ y v _ i).symm⟩ (by
        refine ((thin π (σ ∘ y ∘ a π)).image fun x => (S π ⟨ℂ, x, .trivial⟩ i : ℂ)).mono ?_
        rintro _ ⟨y', ⟨h1, h2⟩, h3, rfl⟩
        exact ⟨y' ∘ .inl, ⟨h1, h3⟩, h2.symm⟩)
    have hp' : polynomialSize3 p ≤ c π := hp.trans (hc π i)
    have hz' : aeval (fun o : Option (κ π) => o.elim (s i) (y ∘ a π)) p = 0 := by
      apply σ.injective
      rw [map_zero, ← hz]
      refine (comp_aeval_apply (φ := σ.toIntAlgHom) _ p).trans ?_
      congr 2
      funext o
      cases o <;> rfl
    obtain ⟨h1, h2⟩ := hH (κ π) p σ (y ∘ a π) (s i) t hz' ht
    refine ⟨h1.trans (by gcongr), fun F _ _ _ hF => ?_⟩
    obtain ⟨q, q0, hDegLe94, hProperty4⟩ := h2 F hF
    exact ⟨q, q0, hDegLe94.trans hp', hProperty4⟩
  have := Fintype.ofFinite (I π)
  refine ⟨(hLiftMap (I π) s _ fun i => (key i).1).trans ?_, fun F _ _ _ hF i => ?_⟩
  · rw [← mul_assoc, ← Nat.card_eq_fintype_card]
    gcongr
    push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain ⟨q, q0, hDegLe94, hProperty4⟩ := (key i).2 F hF
    exact ⟨q, q0, hDegLe94.trans (Nat.le_add_left _ _), hProperty4⟩

end ArithmeticCore.Vojta
