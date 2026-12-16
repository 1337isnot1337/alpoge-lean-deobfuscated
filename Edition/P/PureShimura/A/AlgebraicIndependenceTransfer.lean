/- Reading edition
Shows algebraically independent elements integral over a family force an independent
subfamily, and transfers homogeneous independence of coordinates to integral coordinate
subfamilies on an irreducible set.
-/

import P.PureShimura.I.IntegralityOverHomogeneousCoordinates

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.HodgeDecomposition
open MvPolynomial
open scoped Polynomial

theorem exists_algIndep_subfamily {F τ : Type} [CommRing F] [IsDomain F] [Algebra ℂ F] {a : ℕ} {x : Fin a → F} {y : τ → F}
    (hx : AlgebraicIndependent ℂ x) (h : ∀ i, IsIntegralOverEval y (x i)) : ∃ I : Fin a → τ, AlgebraicIndependent ℂ (y ∘ I) := by
  have := (AlgebraicIndependent.matroid_indep_iff.2 hx.to_subtype_range).encard_le_eRk_of_subset
    (X := (AlgebraicIndependent.matroid ℂ F).closure (Set.range y)) (Set.range_subset_iff.2 fun i => by
      rw [AlgebraicIndependent.matroid_closure_eq, Algebra.adjoin_range_eq_range_aeval]
      obtain ⟨p, m, e⟩ := h i
      exact IsIntegral.isAlgebraic ⟨p.map (aeval (R := ℂ) y).rangeRestrict.toRingHom, m.map _, (Polynomial.eval₂_map _ _ _).trans e⟩)
  rw [Matroid.eRk_closure_eq, Matroid.le_eRk_iff] at this
  obtain ⟨J, hJCondition, hSum, hEncardEq⟩ := this
  obtain ⟨f, hf⟩ := (Set.finite_range x).exists_bijOn_of_encard_eq hEncardEq.symm
  choose I hI using fun i => hJCondition (hf.mapsTo ⟨i, rfl⟩)
  exact ⟨I, (funext hI : y ∘ I = _) ▸ (AlgebraicIndependent.matroid_indep_iff.1 hSum).comp (fun i => ⟨_, hf.mapsTo ⟨i, rfl⟩⟩)
    fun _ _ e => hx.injective (hf.injOn ⟨_, rfl⟩ ⟨_, rfl⟩ (congrArg Subtype.val e))⟩
theorem exists_indep_subcoords_of_integral {A ι : Type} {𝓕 : ℕ → Set (A → ℂ)} {Z : Set A} {e u w : ℕ} {π : A → Fin e → ℂ} {z : A → ι → ℂ} (G : IsGradedFunctionAlgebra 𝓕)
    (ir : IsIntegralZeroSet 𝓕 Z) (u0 : 0 < u) (w0 : 0 < w) (hπ : ∀ i, (π · i) ∈ 𝓕 u) (ind : IsHomogeneouslyDense Z π)
    (int : ∀ f ∈ 𝓕 (w * u), ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧
      (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * u)) ∧ ∀ y ∈ Z, P.eval₂ (eval (z y)) (f y) = 0) :
    ∃ I : Fin e → ι, IsHomogeneouslyDense Z fun y => z y ∘ I := by
  obtain ⟨F, _, _, Γ, t, T, v1, v2⟩ := gen G ir
  refine (exists_algIndep_subfamily (x := fun i => Γ (π · i) * t ^ u) (y := fun j => Γ (z · j) * t ^ w) (algebraicIndependent_iff.2 fun P h => ?_)
    fun i => ?_).imp fun I h d P a b => h.eq_zero_of_aeval_eq_zero P ((aeval_homogeneous_mul_pow Γ (t ^ w) (fun i => (z · (I i))) a).trans
      (mul_eq_zero_of_left (v1 _ fun y m => (ev (fun i => (z · (I i))) P y).trans (b y m)) _))
  · rw [← sum_homogeneousComponent P]
    refine Finset.sum_eq_zero fun d _ => ind d _ (homogeneousComponent_isHomogeneous _ _) fun y m =>
      (ev (fun i => (π · i)) _ y).symm.trans (v2 _ _ (mem_hom_iff_intertwines G hπ (homogeneousComponent_isHomogeneous _ _)) ?_ y m)
    rw [← co, ← Polynomial.coeff_expand_mul u0]
    refine (T _).1 (.trans ?_ h) _
    exact (comp_aeval_apply (fun i => Polynomial.C (π · i) * Polynomial.X) ((Polynomial.aevalTower Γ t).comp
      ((Polynomial.expand (A → ℂ) u).restrictScalars ℂ)) P).trans (congrArg (aeval · P) (funext fun i => by rw [map_mul]; simp))
  let _ := (aeval (R := ℂ) fun j => Γ (z · j) * t ^ w).toRingHom.toAlgebra
  obtain ⟨P, a, b, c⟩ := int _ (mul_comm u w ▸ scale2 G (hπ i) w)
  refine IsIntegral.of_pow w0 ⟨P, a, .trans ?_ (mul_eq_zero_of_left (v1 (P.eval₂ (aeval fun j => (z · j)).toRingHom ((π · i) ^ w))
    fun y m => (exists_aux_bound_of_ack_estimates (Pi.evalAlgHom ℂ (fun _ => ℂ) y) _ _ P).trans (c y m)) ((t ^ w) ^ (P.natDegree * u)))⟩
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l m => (congrArg (· * _) (aeval_homogeneous_mul_pow Γ (t ^ w) (fun j => (z · j)) (b l))).trans ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 m)
  rw [hd, Nat.add_sub_cancel_left, map_mul, map_pow, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

end PureShimura2.GeometricPointStabilizers.HodgeDecomposition
