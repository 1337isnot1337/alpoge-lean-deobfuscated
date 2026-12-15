/- Reading edition
Proves reindexing lemmas for algebraic independence and algebraicity of function families,
adjoins non-algebraic functions while keeping independence, and extends any independent
family to one over which every given coordinate function is algebraic.
-/

import Mathlib
import P.Siegel.A.AlgebraicFunctionClosureFramework

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private lemma indep_of_surjective_reindex {E κ κ' : Type} {D : Set E} {b : E → κ → ℂ} {b' : E → κ' → ℂ}
    (τ : κ' → κ) (hτ : Function.Surjective τ) (hb : ∀ w o, b' w o = b w (τ o))
    (h : isZariskiDenseOn D b') : isZariskiDenseOn D b := by
  intro P hP
  have hσ : Function.Injective (Function.surjInv hτ) := Function.injective_surjInv hτ
  apply MvPolynomial.rename_injective _ hσ
  rw [map_zero]
  apply h
  intro w hw
  rw [MvPolynomial.eval_rename]
  have hc : b' w ∘ Function.surjInv hτ = b w := by
    funext x
    simp [hb, Function.surjInv_eq hτ]
  rw [hc]
  exact hP w hw

private lemma algebraic_of_injective_reindex {E κ κ' : Type} {D : Set E} {b : E → κ → ℂ} {b' : E → κ' → ℂ}
    {φ : E → ℂ} (σ : κ → κ') (hσ : Function.Injective σ) (hb : ∀ w i, b w i = b' w (σ i))
    (h : isAlgebraicOver D b φ) : isAlgebraicOver D b' φ := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename σ).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective σ hσ)).2 hP0
  · have hc : (MvPolynomial.eval (b' w)).comp (MvPolynomial.rename σ).toRingHom =
        MvPolynomial.eval (b w) := by
      ext p <;> simp [hb]
    have := hP w hw
    simp only [polyEvalAt, Polynomial.map_map] at this ⊢
    rwa [← hc] at this

private lemma indep_option_of_not_algebraic {E κ : Type} {D : Set E} {b : E → κ → ℂ} {φ : E → ℂ}
    (hφ : ¬ isAlgebraicOver D b φ) :
    isZariskiDenseOn D (fun w (o : Option κ) => Option.elim o (φ w) (b w)) := by
  intro P hP
  by_contra hNonzero
  apply hφ
  refine ⟨MvPolynomial.optionEquivLeft ℂ κ P, ?_, fun w hw => ?_⟩
  · exact fun h0 => hNonzero ((MvPolynomial.optionEquivLeft ℂ κ).injective (by rw [h0, map_zero]))
  · rw [polyEvalAt, ← MvPolynomial.optionEquivLeft_elim_eval]
    exact hP w hw

private lemma algebraic_coord2 {E κ : Type} (D : Set E) (b : E → κ → ℂ) (i : κ) :
    isAlgebraicOver D b fun w => b w i :=
  ⟨Polynomial.X - Polynomial.C (MvPolynomial.X i), Polynomial.X_sub_C_ne_zero _,
    fun w _ => by simp [polyEvalAt]⟩

private lemma exists_finset_extension_algebraic {E ι d : Type} [Fintype ι] (D : Set E) (f : E → ι → ℂ) (a : E → d → ℂ)
    (ha : isZariskiDenseOn D a) : ∃ s : Finset ι,
      isZariskiDenseOn D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
        ∀ j, isAlgebraicOver D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j := by
  classical
  let S := Finset.univ.powerset.filter
    fun s : Finset ι => isZariskiDenseOn D (fun w => Sum.elim (a w) fun i : s => f w i.1)
  have h0 : (∅ : Finset ι) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ?_⟩
    refine indep_of_surjective_reindex (b' := a) (fun x => Sum.inl x) (fun o => ?_) (fun _ _ => rfl) ha
    rcases o with x | ⟨i, hi⟩
    · exact ⟨x, rfl⟩
    · exact absurd hi (Finset.notMem_empty i)
  obtain ⟨s, hsS, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, h0⟩
  have hs := (Finset.mem_filter.1 hsS).2
  refine ⟨s, hs, fun j => ?_⟩
  by_cases hj : j ∈ s
  · exact algebraic_coord2 D (fun w => Sum.elim (a w) fun i : s => f w i.1) (Sum.inr ⟨j, hj⟩)
  by_contra hφ
  let τ : Option (d ⊕ s) → d ⊕ (insert j s : Finset ι) := fun o =>
    Option.elim o (Sum.inr ⟨j, Finset.mem_insert_self j s⟩)
      (Sum.elim Sum.inl fun i => Sum.inr ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  have hτ : Function.Surjective τ := by
    rintro (x | ⟨i, hi⟩)
    · exact ⟨some (Sum.inl x), rfl⟩
    · by_cases hij : i = j
      · subst hij
        exact ⟨none, rfl⟩
      · exact ⟨some (Sum.inr ⟨i, (Finset.mem_insert.1 hi).resolve_left hij⟩), rfl⟩
  have hInsertMem : insert j s ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
    refine indep_of_surjective_reindex τ hτ (fun w o => ?_) (indep_option_of_not_algebraic hφ)
    rcases o with _ | x | i <;> rfl
  have := hmax _ hInsertMem
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem transcendence_basis_exists : existsTranscendenceBasis := by
  intro E ι _ D f
  refine ⟨fun hD => ?_, fun d a ha => exists_finset_extension_algebraic D f a ha⟩
  obtain ⟨weight, hw0⟩ := hD
  have ha : isZariskiDenseOn D (fun (_ : E) (x : Empty) => x.elim) := by
    intro P hP
    apply (MvPolynomial.aeval_injective_iff_of_isEmpty (R := ℂ)
      (f := fun x : Empty => x.elim)).2 (algebraMap ℂ ℂ).injective
    rw [map_zero]
    exact hP weight hw0
  obtain ⟨s, hind, halg⟩ := exists_finset_extension_algebraic D f _ ha
  refine ⟨s, indep_of_surjective_reindex (Sum.elim (fun x : Empty => x.elim) id)
    (fun i => ⟨Sum.inr i, rfl⟩) (fun w o => ?_) hind,
    fun j => algebraic_of_injective_reindex (b := fun w => Sum.elim (fun x : Empty => x.elim) _) (Sum.elim
      (fun x : Empty => x.elim) id) ?_ (fun w o => ?_) (halg j)⟩
  · rcases o with x | i
    · exact x.elim
    · rfl
  · rintro (x | x) (y | y) h
    · exact x.elim
    · exact x.elim
    · exact y.elim
    · exact congrArg Sum.inr h
  · rcases o with x | i
    · exact x.elim
    · rfl

end Siegel2.AnalyticUniformization
