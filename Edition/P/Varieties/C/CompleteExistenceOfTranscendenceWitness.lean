/- Reading edition
Proves that for every Gaussian filtration datum a witness index exists with transcendental
parameters τ, splitting on whether the approximation condition holds for all exponents and
using embedding invariance.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.E.EventualBoundedFormRepresentations

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta
open Filter hiding map

namespace ProjectiveVarieties2.E
theorem transcendence_witness_complete : DirectionsIncluded → ArithmeticToolkit → EffectiveDataCriterion → GoodDataTransferAndReduction → EventualFrameDataExists → FrameDataEmbeddingInvariant → logTensorOfPotentialGoodReduction → HasEventualBound BoundedFrameCase := by
  rintro o hOptionElim gi hEqualityExp hThreeBall tr fib ⟨s, N, n, d, a, b, e, T, G, y, g₀⟩
  by_cases h : ∀ e, GoodHomogeneousSystem n d a b e G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ u => (hk (u k le_rfl)).elim⟩
  by_cases hData25 : 0 < a ∧ 0 < b
  swap
  · exact ⟨0, fun _ u => (hData25 u).elim⟩
  by_cases gc : HasIntegralGoodData (rangeWithZero y) (N - (n + 1)) e (determinantForm G)
  swap
  · exact ⟨0, fun _ _ _ u => (gc u).elim⟩
  have hGen := (gi s N n d a b G (h 0).2.1).2 h
  obtain ⟨K, _, _, _, z, rfl, top⟩ := EventualFormRepresentation.gen y
  have en : ∀ S : Set K, 0 ∈ S → Set.range z ⊆ S → rangeWithZero (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' S := by
    rintro S s0 l _ (rfl | ⟨i, rfl⟩)
    · exact ⟨0, s0, map_zero _⟩
    · exact ⟨z i, l ⟨i, rfl⟩, rfl⟩
  obtain ⟨F, hFMap⟩ : ∃ F : MultiForm s N K, map (algebraMap K ℂ) F = determinantForm G := by
    choose c _ hc using fun α => en Set.univ trivial (Set.subset_univ _) (gc.1 α)
    refine ⟨∑ α ∈ (determinantForm G).support, monomial α (c α), ?_⟩
    simp only [map_sum, map_monomial, hc]
    exact (as_sum _).symm
  suffices ∀ᶠ k in atTop, ∀ E, ∃ p ≤ k, ∃ τ : Fin p → ℂ, HasBoundedFrameData E k (algebraMap K ℂ ∘ z) τ ∧ HasBoundedCoordinateChange k (determinantForm G) (algebraMap K ℂ ∘ z) τ from
    this.exists.imp fun k u E _ _ _ => u E
  rw [← hFMap] at hGen gc ⊢
  have hBaseChange := ((o.combineInputs s N n d a b K F).2 ℂ _).1 hGen
  obtain ⟨p, m, τ, π, g, hPrime, hSecond, ga, fr⟩ := fib s N n d a b K F {Set.range z} hData25.1 hData25.2 hBaseChange (Set.finite_singleton _) fun T t O _ l => by
    subst t
    exact ⟨F, 1, (hEqualityExp s N _ d e K ℂ _ F hBaseChange.isMultihomogeneous_action).2 O _ (en O (zero_mem O) l) gc, (o.linearSubst4 s N _ _).1.symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ := ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e1 : linearSubst4 (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (linearSubst4 g.val (map (algebraMap K _) F)) := by
    rw [((o.linearSubst4 s N _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((hOptionElim.sized _ ℂ (algebraMap K ℂ ∘ z) _).2 (EventualFormRepresentation.is_algebraic_map_of_base_mem (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ EventualFormRepresentation.mem_hom_iff_intertwines (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (EventualFormRepresentation.fin _)).2 (Set.forall_mem_range (p := fun c => ∀ᶠ b in atTop, HasBoundedAlgebraicRelation b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
    ((hOptionElim.sized _ ℂ (algebraMap K ℂ ∘ τ) _).2 (EventualFormRepresentation.is_algebraic_map_of_base_mem ψ (fun a => hψ ▸ EventualFormRepresentation.mem_hom_iff_intertwines ψ a.2) (ga α))).1)
  filter_upwards [eventually_ge_atTop p, hThreeBall _ K p m z τ π top hPrime hSecond fun O o => by simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O o,
    a1, a2] with k l c u v E
  exact ⟨p, l, _, (tr _ K ℂ _ E k p z _).2 ⟨τ, rfl, c E⟩, g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e1, coeff_map]; exact v _ ⟨α, rfl⟩⟩
end ProjectiveVarieties2.E
