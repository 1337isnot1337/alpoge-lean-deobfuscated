/- Reading edition
Relates transcendence degrees of coordinate algebras, generated fields and polynomial
quotients, extracts independent coordinates and establishes polynomial coefficient
transport identities.
-/

import P.AdditionalResults.G.GaloisStableOrbitDescentData

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.TranscDegree
open MvPolynomial IntermediateField pairs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ} {s s' : Set Ω}

theorem is_algebraic_of_field_subset {κ : Type} [Field κ] [Algebra κ Ω] {K : IntermediateField k Ω} {K' : IntermediateField κ Ω}
    (h : ∀ a ∈ K, a ∈ K') {a : Ω} (ha : IsAlgebraic K a) : IsAlgebraic K' a :=
  IsAlgebraic.ringHom_of_comp_eq (f := (algebraMap K Ω).codRestrict K' fun x => h _ x.2) (g := RingHom.id Ω) ha
    (RingHom.injective _) (by ext; rfl)
theorem is_algebraic_trans_of_forall_mem {κ : Type} [Field κ] [Algebra κ Ω] {K : IntermediateField k Ω} {K' : IntermediateField κ Ω}
    (h : ∀ b ∈ K', IsAlgebraic K b) {a : Ω} (ha : IsAlgebraic K' a) : IsAlgebraic K a :=
  (is_algebraic_of_field_subset (K' := algebraicClosure K Ω) (fun b hb => mem_algebraicClosure_iff.2 (h b hb)) ha).restrictScalars K
theorem is_algebraic_of_mem_adjoin_set {K : IntermediateField k Ω} (h : ∀ b ∈ s, IsAlgebraic K b) : ∀ b ∈ adjoin k s, IsAlgebraic K b :=
  fun _ hb => mem_relative_algebraic_closure_iff3.1 ((adjoin_le_iff.2 fun a ha => mem_relative_algebraic_closure_iff3.2 (h a ha) : adjoin k s ≤ relativeAlgebraicClosure K) hb)
theorem of_mem_subring {K : IntermediateField k Ω} {a : Ω} (h : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (⟨a, h⟩ : K)
theorem is_algebraic_of_le_intermediate_field {E E' : IntermediateField k Ω} (h : E ≤ E') (ha : Algebra.IsAlgebraic E Ω) : Algebra.IsAlgebraic E' Ω :=
  ⟨fun a => is_algebraic_of_field_subset h (ha.1 a)⟩
theorem mem_adjoin_of_base_extension (E : IntermediateField k Ω) (s : Set Ω) : ∀ a ∈ adjoin k s, a ∈ adjoin E s := fun _ ha =>
  (adjoin_le_iff.2 (subset_adjoin E s) : adjoin k s ≤ (adjoin E s).restrictScalars k) ha
theorem algebraic_of_integral_over_coords {t : ι → Ω} {a : Ω} (h : IsIntegral (hFlatRep k t) a) : IsAlgebraic (coordinateField2 k t) a :=
  isAlgebraic_adjoin_iff.2 h.isAlgebraic
theorem mem_adjoin_range_iff_exists_aeval {t : ι → Ω} {a : Ω} : a ∈ hFlatRep k t ↔ ∃ P : MvPolynomial ι k, aeval t P = a := by
  rw [hFlatRep, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem algebraic_over_coordinate_algebra {t : ι → Ω} (h : Algebra.IsAlgebraic (coordinateField2 k t) Ω) : Algebra.IsAlgebraic (hFlatRep k t) Ω :=
  ⟨fun a => isAlgebraic_adjoin_iff.1 (h.1 a)⟩

theorem trdeg_eq_of_algebraic_extension2 (κ K L : Type) [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra K L] [Algebra κ L]
    [IsScalarTower κ K L] [Algebra.IsAlgebraic K L] : Algebra.trdeg κ K = Algebra.trdeg κ L := by
  have := trdeg_add_eq κ K (A := L)
  rwa [trdeg_eq_zero (A := L), add_zero] at this
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_quotient_and_coordinate_algebra (z : ι → Ω) : Algebra.trdeg k (MvPolynomial ι k ⧸ defectIdeal k z) = Algebra.trdeg k (hFlatRep k z) ∧
    Algebra.trdeg k (hFlatRep k z) = translateWitt k (Set.range z) := by
  constructor
  · rw [hFlatRep, Algebra.adjoin_range_eq_range_aeval]
    exact (Ideal.quotientKerEquivRange (aeval z : MvPolynomial ι k →ₐ[k] Ω)).trdeg_eq
  · have := trdeg_add_eq k (hFlatRep k z) (A := coordinateField2 k z)
    rwa [trdeg_eq_zero (A := coordinateField2 k z), add_zero] at this
theorem trdeg_le_of_algebraic_extension (h : ∀ a ∈ s, IsAlgebraic (adjoin k s') a) : translateWitt k s ≤ translateWitt k s' :=
  (trdeg_le_of_injective (inclusion (adjoin_le_iff.2 fun a ha => mem_relative_algebraic_closure_iff3.2 (h a ha) : adjoin k s ≤ relativeAlgebraicClosure (adjoin k s')))
    (RingHom.injective _)).trans_eq (trdeg_eq_of_algebraic_extension2 k (adjoin k s') (algebraicClosure (adjoin k s') Ω)).symm
theorem trdeg_range_of_algebraic_independent {w : ι → Ω} (hw : AlgebraicIndependent k w) : translateWitt k (Set.range w) = Cardinal.mk ι := by
  rw [← (trdeg_quotient_and_coordinate_algebra w).2, ← hw.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
theorem exists_pair_det_eq_vanishingProduct (k : Type) [Field k] [Algebra k Ω] (s : Set Ω) : ∃ t ⊆ s, AlgebraicIndependent k ((↑) : t → Ω) ∧
    (∀ a ∈ s, IsAlgebraic (adjoin k t) a) ∧ translateWitt k s = Cardinal.mk t := by
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid k Ω).exists_isBasis s (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 ht
  have h4 : ∀ a ∈ s, IsAlgebraic (adjoin k t) a := fun a ha => isAlgebraic_adjoin_iff.2 (h3 a ha)
  have h5 : AlgebraicIndependent k ((↑) : t → Ω) := h1
  refine ⟨t, h2, h5, h4, ?_⟩
  rw [← trdeg_range_of_algebraic_independent h5, Subtype.range_coe]
  exact le_antisymm (trdeg_le_of_algebraic_extension h4) (trdeg_le_of_algebraic_extension fun a ha => of_mem_subring (subset_adjoin _ _ (h2 ha)))
theorem exists_algebraic_independent_subfamily2 {x : ι → Ω} (h : (m : Cardinal) ≤ translateWitt k (Set.range x)) :
    ∃ u : Fin m → ι, AlgebraicIndependent k (x ∘ u) := by
  obtain ⟨t, h1, h2, -, h3⟩ := exists_pair_det_eq_vanishingProduct k (Set.range x)
  rw [h3, ← Cardinal.mk_fin] at h
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 h
  choose u hu using fun a => h1 (f a).2
  exact ⟨u, by rw [show x ∘ u = _ from funext hu]; exact h2.comp f f.injective⟩
theorem algebraic_of_full_indep_family {w : Fin m → Ω} (hw : AlgebraicIndependent k w) (h : translateWitt k s = m) (hs : ∀ i, w i ∈ s) {a : Ω}
    (ha : a ∈ s) : IsAlgebraic (coordinateField2 k w) a := by
  by_contra hn
  have h1 := trdeg_range_of_algebraic_independent (AlgebraicIndependent.option_iff.2 ⟨hw, transcendental_adjoin_iff.1 hn⟩)
  have h2 := h1.ge.trans ((trdeg_le_of_algebraic_extension (s' := s) (by
    rintro _ ⟨_ | i, rfl⟩
    exacts [of_mem_subring (subset_adjoin _ _ ha), of_mem_subring (subset_adjoin _ _ (hs i))])).trans_eq h)
  rw [Cardinal.mk_option, Cardinal.mk_fin] at h2
  have : m + 1 ≤ m := by exact_mod_cast h2
  omega
theorem algebraic_independent_of_card_le_trdeg {w : Fin m → Ω} (h : (m : Cardinal) ≤ translateWitt k (Set.range w)) : AlgebraicIndependent k w := by
  obtain ⟨u, hu⟩ := exists_algebraic_independent_subfamily2 h
  obtain ⟨v, hRightInv⟩ := (Finite.injective_iff_surjective.1 hu.injective.of_comp).hasRightInverse
  have := hu.comp v hRightInv.injective
  rwa [Function.comp_assoc, hRightInv.comp_eq_id] at this

theorem exists_map_eq_of_coeff_mem_range7 {R L : Type} [CommRing R] [CommRing L] (f : R →+* L) (P : MvPolynomial ι L)
    (h : ∀ α, ∃ r, f r = P.coeff α) : ∃ P₀, MvPolynomial.map f P₀ = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
  obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact h α
theorem coeffs_mem_iff_exists_map {E : IntermediateField k Ω} {P : MvPolynomial ι Ω} :
    HasCoeffsIn P E ↔ ∃ P₀ : MvPolynomial ι E, MvPolynomial.map (algebraMap E Ω) P₀ = P :=
  ⟨fun h => exists_map_eq_of_coeff_mem_range7 _ P fun α => ⟨⟨_, h α⟩, rfl⟩, by rintro ⟨P, rfl⟩ α; rw [coeff_map]; exact (P.coeff α).2⟩
theorem eval_map_algebra_map_eq_aeval3 {R : Type} [CommRing R] [Algebra R Ω] (y : ι → Ω) (P : MvPolynomial ι R) :
    eval y (MvPolynomial.map (algebraMap R Ω) P) = aeval y P := by rw [eval_map, aeval_def]
theorem eval_map_aut_comp (τ : Ω ≃ₐ[k] Ω) (x : ι → Ω) (P : MvPolynomial ι Ω) :
    eval (τ ∘ x) (MvPolynomial.map (τ : Ω →+* Ω) P) = τ (eval x P) :=
  (MvPolynomial.map_eval (τ : Ω →+* Ω) x P).symm

theorem exists_coeffwise_linear_projection (l : Ω →ₗ[k] k) : ∃ Λ : MvPolynomial ι Ω →+ MvPolynomial ι k, (∀ c, Λ (C c) = C (l c)) ∧
    ∀ a g, Λ (a * MvPolynomial.map (algebraMap k Ω) g) = Λ a * g := by
  classical
  have H : ∀ P : MvPolynomial ι Ω, ∃ Q : MvPolynomial ι k, ∀ α, Q.coeff α = l (P.coeff α) := fun P =>
    ⟨∑ α ∈ P.support, monomial α (l (P.coeff α)), fun α => by
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [notMem_support_iff.1 h, map_zero]⟩
  choose Λ hΛ using H
  refine ⟨AddMonoidHom.mk' Λ fun a b => ?_, fun c => ?_, fun a g => ?_⟩ <;> ext α
  · simp [hΛ]
  · simp only [AddMonoidHom.mk'_apply, hΛ, coeff_C]; split_ifs <;> simp
  · simp only [AddMonoidHom.mk'_apply, hΛ, coeff_mul, map_sum, coeff_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end
end BoundContext.TranscDegree
