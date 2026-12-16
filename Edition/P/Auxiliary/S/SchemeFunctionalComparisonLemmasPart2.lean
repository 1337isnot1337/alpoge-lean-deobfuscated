/- Reading edition
Collects comparison lemmas showing monotone scheme functionals respect translation bounds
between classes under basis changes and unions, and transfers local axioms to the
functional induced by an additive map on classes.
-/

module

public import P.Auxiliary.S.SchemeClassMonoidModuloBasisChangePart2
public import P.Auxiliary.T.TranslationBoundInfimalRegularization
public import P.Auxiliary.L.LocalPredicateClosurePart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ConeCover

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {q J : Functional BinaryIndex} {ℓ : ℕ}

private theorem IsSchemeEquiv.valid [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop}
    {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (hI : IsSchemeEquiv s s') (hs : s.IsStandard Q) : s'.IsStandard Q := by
  obtain ⟨e, g, h⟩ := hI
  refine ⟨fun i => by simpa [h.x] using hs.1 (g.symm i), fun j => ?_⟩
  obtain ⟨i, hi⟩ := hs.2 (e.symm j)
  exact ⟨g i, fun j' => by simpa [h.v] using hi (e.symm j')⟩

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'}

theorem translation_bound_of_sum_le (hq : IsSchemeMonotone I E q) (hs : s.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : PathScheme BinaryIndex ρ₁ κ₁), t.IsStandard (Local2 I E) → q (s.directSum t) ≤ q (s'.directSum t) + c) :
    IsTranslationBound (classFunctional q) (weightLevelSet hs) (weightLevelSet hs') c := fun u => SchemeClass.indicator2 u fun ht => by
  rw [class_add_class, class_add_class, class_functional_mk hq, class_functional_mk hq]
  exact h _ ht

theorem exists_nat_cutoff_of_le_atTop (hs : s.IsStandard (Local2 I E)) : ∃ (x : ρ → PartitionPath BinaryIndex) (β : ρ → ℝ)
    (hx : ∀ j, Local2 I E (x j)),
    ∀ q : Functional BinaryIndex, IsSchemeMonotone I E q → IsTranslationBound (classFunctional q) (weightLevelSet (is_standard_diagonal hx β)) (weightLevelSet hs) 0 := by
  choose g hg using hs.2
  have hA : PreservesSchemeData (PathScheme.diagonal (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => ((hg i j).trans Matrix.one_apply.symm).symm, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 (g j),
    fun q hq => translation_bound_of_sum_le hq _ hs fun t ht => ?_⟩
  rw [add_zero]
  exact PreservesSchemeData.le (e := .sumCongr (.refl _) (.refl _)) hq
    (is_standard_sum4 (is_standard_diagonal (fun j => hs.1 (g j)) _) ht) (is_standard_sum4 hs ht) (hA.directSum (.refl2 t))

theorem rel_mono_antitone (hq : IsSchemeMonotone I E q) (hs : s.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E))
    {p : Matrix ρ' ρ ℤ} {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1)
    (h₂ : p' * p = 1) (hWitness : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) :
    IsTranslationBound (classFunctional q) (weightLevelSet hs') (weightLevelSet hs) 0 := by
  refine translation_bound_of_sum_le hq hs' hs fun t ht => ?_
  classical
  rw [add_zero]
  refine hq _ _ (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1)
    (Matrix.fromBlocks m 0 0 1) (is_standard_sum4 hs ht) (is_standard_sum4 hs' ht) ?_ ?_ ?_ ?_
  iterate 3 simp [Matrix.fromBlocks_multiply, h₁, h₂, PathScheme.directSum, PathScheme.glueWith, hWitness]
  · rintro (i | i) (i' | i') h
    · exact hm i i' h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain rfl : i = i' := by by_contra hNonzero; exact h (Matrix.one_apply_ne hNonzero)
      exact ⟨rfl, le_rfl⟩

theorem translation_bound_sum_glue (hq : IsSchemeMonotone I E q) (hCompat32 : IsGlueMonotone I E q) (hs : s.IsStandard (Local2 I E))
    (hs' : s'.IsStandard (Local2 I E)) {u : Matrix ρ κ' ℤ} (hu : (s.glueWith u s').IsStandard (Local2 I E)) :
    IsTranslationBound (classFunctional q) (weightLevelSet (is_standard_sum4 hs hs')) (weightLevelSet hu) 0 := by
  refine translation_bound_of_sum_le hq _ hu fun t ht => ?_
  have hA : IsSchemeEquiv ((s.glueWith u s').directSum t) (s.glueWith (Matrix.fromCols u 0) (s'.directSum t)) :=
    ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
  have hB := hA.valid (is_standard_sum4 hu ht)
  rw [add_zero, IsSchemeEquiv.eq hq (is_standard_sum4 (is_standard_sum4 hs hs') ht) (is_standard_sum4 hs (is_standard_sum4 hs' ht))
    (sum_assoc_equiv s s' t), IsSchemeEquiv.eq hq (is_standard_sum4 hu ht) hB hA]
  exact hCompat32 _ _ _ hs (is_standard_sum4 hs' ht) hB

theorem scale_column_sum_eq [DecidableEq κ] (hprime : IsColumnScaleInvariant I E q ℓ) (hs : s.IsStandard (Local2 I E))
    (hs' : s'.IsStandard (Local2 I E)) {i : κ} (hi : (s.scaleColumn i ℓ 1).IsStandard (Local2 I E)) :
    q ((s.scaleColumn i ℓ 1).directSum s') = q (s.directSum s') := by
  classical
  have e : (s.scaleColumn i ℓ 1).directSum s' = (s.directSum s').scaleColumn (.inl i) ℓ 1 := by
    simp only [PathScheme.directSum, PathScheme.glueWith, PathScheme.scaleColumn]
    congr 1 <;> funext j <;> rcases j with j | j <;> try (funext k; rcases k with k | k)
    all_goals simp [Matrix.fromBlocks]
  rw [e]
  exact hprime _ _ (is_standard_sum4 hs hs') (e ▸ is_standard_sum4 hi hs')

end rel

variable {Δ : SchemeClass I E →+ ℝ} (hΔ : ∀ a b c, IsTranslationBound (classFunctional q) a b c → Δ a ≤ Δ b + c)

theorem scheme_functional_sum_additive (Δ : SchemeClass I E →+ ℝ) : IsSumAdditive I E (schemeFunctional Δ) := by
  intro _ _ _ _ _ _ _ _ _ _ s s' hs hs'
  beta_reduce
  rw [scheme_functional_apply _ hs, scheme_functional_apply _ hs', scheme_functional_apply _ (is_standard_sum4 hs hs'),
    ← map_add, class_add_class]

include hΔ

theorem scheme_functional_eq_of_sum_eq (hq : IsSchemeMonotone I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : PathScheme BinaryIndex ρ κ} (h₁ : s₁.IsStandard (Local2 I E)) (h₂ : s₂.IsStandard (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : PathScheme BinaryIndex ρ₁ κ₁),
      t.IsStandard (Local2 I E) → q (s₁.directSum t) = q (s₂.directSum t) + c) :
    schemeFunctional Δ s₁ = schemeFunctional Δ s₂ + c := by
  rw [scheme_functional_apply _ h₁, scheme_functional_apply _ h₂]
  refine le_antisymm (hΔ _ _ _ (translation_bound_of_sum_le hq h₁ h₂ fun t ht => (h t ht).le)) ?_
  have := hΔ _ _ _ (translation_bound_of_sum_le hq h₂ h₁ (c := -c) fun t ht => by linarith [h t ht])
  linarith

theorem scheme_functional_sum_eq_of_sum_eq (hq : IsSchemeMonotone I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s₁ s₂ : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'}
    (h₁ : s₁.IsStandard (Local2 I E)) (h₂ : s₂.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : PathScheme BinaryIndex ρ₁ κ₁), t.IsStandard (Local2 I E) → q (s₁.directSum t) = q (s₂.directSum t) + c) :
    schemeFunctional Δ (s₁.directSum s') = schemeFunctional Δ (s₂.directSum s') + c := by
  linarith [scheme_functional_sum_additive Δ _ _ h₁ hs', scheme_functional_sum_additive Δ _ _ h₂ hs', scheme_functional_eq_of_sum_eq hΔ hq h₁ h₂ h]

theorem scheme_functional_le_of_subadditive (hq : IsSchemeMonotone I E q) (hsub : IsSumSubadditive I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) : schemeFunctional Δ s ≤ q s := by
  have h := hΔ (weightLevelSet hs) 0 (q s) fun u => SchemeClass.indicator2 u fun ht => by
    rw [class_add_class, SchemeClass.zero_add2, class_functional_mk hq, class_functional_mk hq, add_comm]
    exact hsub _ _ hs ht
  rw [scheme_functional_apply _ hs]
  simpa using h

theorem localPrimeAxioms_of (hq : LocalPrimeAxioms I E q J ℓ) (hsub : IsSumSubadditive I E q) : LocalPrimeAxioms I E (schemeFunctional Δ) J ℓ where
  mono := by
    intro _ _ _ _ _ _ _ _ _ _ s s' p p' m hs hs' h₁ h₂ hWitness hm
    simpa [scheme_functional_apply _ hs, scheme_functional_apply _ hs'] using hΔ _ _ _ (rel_mono_antitone hq.mono hs hs' h₁ h₂ hWitness hm)
  degree_blockSum_ge := by
    intro _ _ _ _ _ _ _ _ _ _ s u s' hs hs' hu
    simpa [scheme_functional_apply _ hu, scheme_functional_apply _ (is_standard_sum4 hs hs')] using
      hΔ _ _ _ (translation_bound_sum_glue hq.mono hq.degree_blockSum_ge hs hs' hu)
  prime := by
    intro _ _ _ _ _ _ s i hs hi
    exact (scheme_functional_eq_of_sum_eq hΔ hq.mono hi hs fun t ht =>
      (scale_column_sum_eq hq.prime hs ht hi).trans (add_zero _).symm).trans (add_zero _)
  move := by
    intro _ _ _ _ _ _ _ _ _ _ s s' g hs hs' hg
    refine (scheme_functional_sum_eq_of_sum_eq hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm).trans (add_zero _)
    exact ⟨fun i => local_move (hs.1 i) hg, hs.2⟩
  context := by
    intro _ _ _ _ _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂
    refine (scheme_functional_sum_eq_of_sum_eq hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht h₁ hx' h₂ hI hI₁ hI₂).trans (add_zero _).symm).trans
      (add_zero _)
    exact ⟨fun i => local_add (hs.1 i) hx', hs.2⟩
  raise := by
    intro _ _ _ _ _ _ _ _ _ _ s s' c hs hs'
    refine scheme_functional_sum_eq_of_sum_eq hΔ hq.mono ?_ hs hs' fun t ht => hq.raise s t c hs ht
    exact hs
  le := by
    intro _ _ _ _ _ s hs
    exact (scheme_functional_le_of_subadditive hΔ hq.mono hsub hs).trans (hq.le s hs)

end AuxiliaryTheory.PlanarValuation.ConeCover
