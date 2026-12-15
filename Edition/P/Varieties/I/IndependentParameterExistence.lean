/- Reading edition
Combines the foundations, invariance of parameter counts under base change and a valuation
domination principle to produce algebraically independent rational parameters over the
algebraic closure.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.A.AlgebraicOverGeneratedSubring
set_option autoImplicit false
open IntermediateField Set
namespace ProjectiveVarieties2.B
open substNorm

theorem independent_params_of_domination : ImportedFoundations → ParamCountBaseChangeInvariance → TranscendenceDescent → IndependentParamsExist := fun o hPremise de n K R R' _ _ _ _ _ _ j fg ge hn li => by
  classical
  have : CharZero R' := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure K) R').injective
  let _ : Algebra K R' := ((algebraMap (AlgebraicClosure K) R').comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[K] R' := ⟨j, li.1⟩
  have hn' := li.2.2.trans hn
  have ex : ∃ q, ∃ τ : Fin q → AlgebraicClosure K, IsAlgebraicOverParams n R' τ := by
    obtain ⟨s, hs⟩ := fg
    obtain ⟨m, g, e⟩ := s.finite_toSet.fin_embedding
    obtain ⟨q, τ, η, h⟩ := exists_algebraic_over_finite_and_basis hn' (j ∘ g)
    refine ⟨q, τ, m, j ∘ g, η, top_unique (li.2.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun r => ?_))), h⟩
    refine (adjoin_le_iff (T := ((adjoin (AlgebraicClosure K) (range (j ∘ g))).restrictScalars K).comap j')).2 (fun u m => ?_) (hs.ge (mem_top (x := r)))
    obtain ⟨l, rfl⟩ := e.ge m
    exact subset_adjoin (AlgebraicClosure K) _ ⟨l, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec ex
  have le : IsMinimalParamCount n (Nat.find ex) (AlgebraicClosure K) R' := fun q τ h => Nat.find_min' ex ⟨τ, h⟩
  have := closure_field_isAlgClosed (S := range t)
  obtain ⟨R₀, _, _, j₀, f₀, l₀, -⟩ := de n _ (kerFixedField (range t)) _ R' (fun a => ⟨t a, algebraic_of_mem2 ⟨a, rfl⟩⟩) hn' ht
  obtain ⟨d1, d2⟩ := hPremise (kerFixedField (range t)) _ R₀ R' j₀ f₀ l₀ n (Nat.find ex)
  obtain ⟨m, w, η, top, al⟩ := ht
  obtain ⟨q, qp, τ, i, h⟩ := exists_algIndep_base_of_conj_algebraic (K := K) t fun s a => by
    obtain ⟨α, a1, a2⟩ := (o.toTensor2.1 K _ R' R j' fg ge li.2).2.2 _ R' j' s li.2
    have mp : ∀ y, α y ∈ adjoin (AlgebraicClosure K) (range (α ∘ w)) := fun y => by
      induction top.ge (mem_top (x := y)) using adjoin_induction with
      | mem _ m =>
        obtain ⟨l, rfl⟩ := m
        exact subset_adjoin _ _ ⟨l, rfl⟩
      | algebraMap c =>
        rw [a2]
        exact IntermediateField.algebraMap_mem _ _
      | add _ _ _ _ p q =>
        rw [map_add]
        exact add_mem p q
      | mul _ _ _ _ p q =>
        rw [map_mul]
        exact mul_mem p q
      | inv _ _ p =>
        rw [map_inv₀]
        exact inv_mem p
    refine algebraic_of_algebraic_over_closure (d2 (s ∘ t) (d1.2 le) ⟨m, α ∘ w, α ∘ η, top_unique (li.2.1.ge.trans (adjoin_le_iff.2
      (range_subset_iff.2 fun r => ?_))), fun l => (isAlgebraicOverClosure_map α.toRingHom (al l)).trans ?_⟩ a)
    · have := mp (j' r)
      rwa [a1] at this
    · rintro _ ⟨_, ⟨b, rfl⟩ | ⟨b, rfl⟩, rfl⟩
      exacts [algebraic_of_mem2 (.inl ⟨b, (a2 _).symm⟩), algebraic_of_mem2 (.inr ⟨b, rfl⟩)]
  refine ⟨q, τ, i, ⟨m, w, η, top, fun l => IsAlgebraicOverClosure.trans (al l) ?_⟩, fun r u d => qp.trans (le r u d)⟩
  rintro _ (⟨b, rfl⟩ | y)
  · refine (isAlgebraicOverClosure_map (algebraMap (AlgebraicClosure K) R') (h b)).trans ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact algebraic_of_mem2 (.inl ⟨c, rfl⟩)
  · exact algebraic_of_mem2 (.inr y)

end ProjectiveVarieties2.B
