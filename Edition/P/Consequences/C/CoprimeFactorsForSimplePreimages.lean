/- Reading edition
Factors a dehomogenized projective fiber polynomial into coprime factors with one factor
of degree at least the cardinality of a specified nonempty set of simple preimages.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open MvPolynomial SquarefreeHomogeneousForm ProjectiveDynamics

theorem exists_coprime_simple_preimage_factor : CoprimeNewFactorFromPreimages := by
  classical
  intro F _ _ d f β i s hNonzero hs
  set P := dehomogenize4 (f.preimageForm β i) with hPEq
  set Q := Polynomial.derivative P * ∏ s ∈ Finset.range i, dehomogenize4 (f.preimageForm β s) with hQDef
  have hQ : ∀ a : AlgebraicClosure F, Polynomial.aeval a Q ≠ 0 ↔
      Polynomial.aeval a (Polynomial.derivative P) ≠ 0 ∧
        ∀ s < i, Polynomial.aeval a (dehomogenize4 (f.preimageForm β s)) ≠ 0 := fun a => by
    simp [hQDef, Finset.prod_ne_zero_iff]
  obtain ⟨a₀, ha₀⟩ := hNonzero
  have hP0 : P ≠ 0 := fun h => (hs a₀ ha₀).2 (by
    rw [← aeval_dehomogenize_one2, ← derivative_dehomogenize_one, ← hPEq, h]; simp)
  set g := ((UniqueFactorizationMonoid.normalizedFactors P).filter fun q => IsCoprime q Q).prod
    with hgDef
  have hRoot5 : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 ↔
      Polynomial.aeval a P = 0 ∧ Polynomial.aeval a Q ≠ 0 := fun a => by
    rw [hgDef, map_multiset_prod, Multiset.prod_eq_zero_iff]
    constructor
    · rintro hmem
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hmem
      obtain ⟨hq, hcop⟩ := Multiset.mem_filter.1 hq
      refine ⟨Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq) hqa, ?_⟩
      exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) q
        Q).1 hcop a).resolve_left (not_not.mpr hqa)
    · rintro ⟨hPa, hQa⟩
      have hProdBound : Polynomial.aeval a (UniqueFactorizationMonoid.normalizedFactors P).prod = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
          (UniqueFactorizationMonoid.prod_normalizedFactors hP0).symm.dvd hPa
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hProdBound
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hProdBound
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hcop : IsCoprime q Q := (Irreducible.coprime_iff_not_dvd hirr).2 fun hdvd =>
        hQa (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hqa)
      exact Multiset.mem_map.2 ⟨q, Multiset.mem_filter.2 ⟨hq, hcop⟩, hqa⟩
  have hmonic : g.Monic := by
    rw [hgDef, ← Multiset.map_id' (Multiset.filter _ _)]
    refine Polynomial.monic_multiset_prod_of_monic _ _ fun q hq => ?_
    have hq := (Multiset.mem_filter.1 hq).1
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
  obtain ⟨h, hgh⟩ : g ∣ P := (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    (UniqueFactorizationMonoid.prod_normalizedFactors hP0).dvd
  have hderiv : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a (Polynomial.derivative g) * Polynomial.aeval a h ≠ 0 := fun a ha => by
    have := ((hQ a).1 ((hRoot5 a).1 ha).2).1
    rwa [hgh, Polynomial.derivative_mul, map_add, map_mul, map_mul, ha, zero_mul,
      add_zero] at this
  have hcop : ∀ p : Polynomial F, (∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a p ≠ 0) → IsCoprime g p := fun p hp =>
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) g p).2 fun a =>
      (em (Polynomial.aeval a g = 0)).elim (fun ha => Or.inr (hp a ha)) Or.inl
  refine ⟨g, h, ?_, ⟨hmonic, ?_, ⟨h, hgh⟩, fun t ht => ?_⟩, hgh, ?_⟩
  · refine (Finset.card_le_card
      (t := (g.map (algebraMap F (AlgebraicClosure F))).roots.toFinset) fun a ha => ?_).trans
      ((Multiset.toFinset_card_le _).trans ?_)
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      refine ⟨Polynomial.map_ne_zero hmonic.ne_zero, (hRoot5 a).2 ⟨?_, (hQ a).2 ⟨?_, ?_⟩⟩⟩
      · rw [hPEq, aeval_dehomogenize_one2]
        exact (hs a ha).1.1
      · rw [hPEq, derivative_dehomogenize_one, aeval_dehomogenize_one2]
        exact (hs a ha).2
      · intro t ht
        rw [aeval_dehomogenize_one2]
        exact (hs a ha).1.2 t ht
    · exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · exact hcop _ fun a ha => left_ne_zero_of_mul (hderiv a ha)
  · exact hcop _ fun a ha => ((hQ a).1 ((hRoot5 a).1 ha).2).2 t ht
  · exact hcop _ fun a ha => right_ne_zero_of_mul (hderiv a ha)

end ArithmeticResults.HomogeneousMap
