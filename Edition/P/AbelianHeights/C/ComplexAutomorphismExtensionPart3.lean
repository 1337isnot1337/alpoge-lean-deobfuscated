/- Reading edition
Proves that any embedding of a countable subfield into ℂ extends to a field automorphism
of ℂ, and that elements fixed by all automorphisms fixing the subfield lie in it, via
transcendence bases.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
namespace ComplexAutomorphisms
open Cardinal Polynomial IntermediateField

theorem exists_complex_aut_extending_basis_equiv (A A' : IntermediateField ℚ ℂ) (φ : A ≃ₐ[ℚ] A') {ι κ : Type} (v : ι → ℂ) (w : κ → ℂ)
    (hWitness : IsTranscendenceBasis A v) (hw : IsTranscendenceBasis A' w) (e : ι ≃ κ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l) := by
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hWitness
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let ψ : Algebra.adjoin A (Set.range v) ≃+* Algebra.adjoin A' (Set.range w) :=
    hWitness.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.renameEquiv A e).toRingEquiv.trans
      ((MvPolynomial.mapEquiv κ φ.toRingEquiv).trans hw.1.aevalEquiv.toRingEquiv))
  let σ₀ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ ψ
  refine ⟨σ₀, fun x => ?_, fun l => ?_⟩
  · have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ψ (algebraMap A _ x)
    have h1 : ψ (algebraMap A _ x) = algebraMap A' _ (φ x) := by
      simp only [ψ, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
        AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
        MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq]
      exact hw.1.aevalEquiv.commutes _
    rw [h1] at h
    exact h
  · have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ψ ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
    have hX : hWitness.1.aevalEquiv.symm ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ = MvPolynomial.X l := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      exact (hWitness.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _) |>.symm
    have h1 : (ψ ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : ℂ) = w (e l) := by
      simp only [ψ, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, hX,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X]
      exact (hw.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
    exact h.trans h1

def equivFieldRange2 {X : Type} [Field X] [Algebra ℚ X] (j : X →ₐ[ℚ] ℂ) : X ≃ₐ[ℚ] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem card_transcendence_basis_eq_card_complex {A : IntermediateField ℚ ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem extend2 (B : IntermediateField ℚ ℂ) [Countable B] (j : B →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : B, σ x = j x := by
  have : Countable j.fieldRange := Countable.of_equiv B (equivFieldRange2 j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((card_transcendence_basis_eq_card_complex hs).trans (card_transcendence_basis_eq_card_complex ht).symm)
  obtain ⟨σ, hσ, -⟩ := exists_complex_aut_extending_basis_equiv B j.fieldRange (equivFieldRange2 j) _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem exists_complex_aut_mapping_embeddings (E : Type) [Field E] [Algebra ℚ E] [Countable E] (i i' : E →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ y, σ (i y) = i' y := by
  have : Countable i.fieldRange := Countable.of_equiv E (equivFieldRange2 i).toEquiv
  obtain ⟨σ, hσ⟩ := extend2 i.fieldRange (i'.comp (equivFieldRange2 i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (equivFieldRange2 i y)
  rw [show ((equivFieldRange2 i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem mem_range_of_fixed_by_aut2 (E : Type) [Field E] [Algebra ℚ E] [Countable E] (i : E →ₐ[ℚ] ℂ) (a : ℂ)
    (ha : ∀ σ : ℂ ≃+* ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  have : Countable A := Countable.of_equiv E (equivFieldRange2 i).toEquiv
  have hA : ∀ x : ℂ, x ∈ A → x ∈ Set.range i := fun x hx => AlgHom.mem_fieldRange.1 hx
  have hmem : ∀ y, i y ∈ A := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  by_cases halg : IsAlgebraic A a
  ·
    have hint : IsIntegral A a := halg.isIntegral
    have hDegGtOne : 1 < (minpoly A a).natDegree := by
      refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hna ?_
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
      exact hA a (hy ▸ y.2)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly A a).aroots ℂ, b ≠ a := by
      by_contra h
      push Not at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have hCountable : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := exists_complex_aut_mapping_embeddings (adjoin A {a}) ((adjoin A {a}).val : adjoin A {a} →+* ℂ).toRatAlgHom
      (j : adjoin A {a} →+* ℂ).toRatAlgHom
    have hSigmaEq14 : σ a = b := by
      have h := hσ (AdjoinSimple.gen A a)
      simpa [j, algHomAdjoinIntegralEquiv_symm_apply_gen] using h
    refine hba (hSigmaEq14 ▸ ha σ fun y => ?_)
    have h := hσ (algebraMap A (adjoin A {a}) ⟨i y, hmem y⟩)
    simpa using h
  ·
    obtain ⟨t, hat, hTBasis⟩ := exists_isTranscendenceBasis_superset (R := A) (s := {a})
      (algebraicIndependent_unique_type_iff.2 (by unfold Transcendental; simpa using halg))
    obtain ⟨a₂, ha₂, hNe⟩ : ∃ a₂ ∈ t, a₂ ≠ a := by
      by_contra h
      push Not at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      have := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [card_transcendence_basis_eq_card_complex hTBasis, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, hSigmaAux4, hValSigma⟩ := exists_complex_aut_extending_basis_equiv A A AlgEquiv.refl _ _ hTBasis hTBasis
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have hSigmaEq14 : σ a = a₂ := by
      have h := hValSigma ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    exact hNe (hSigmaEq14 ▸ ha σ fun y => hSigmaAux4 ⟨i y, hmem y⟩)

end ComplexAutomorphisms

open ComplexAutomorphisms in
public theorem complex_automorphism_extension : CountableSubfieldGaloisProperty := by
  intro B _
  refine ⟨fun j => ?_, fun z hz => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_complex_aut_mapping_embeddings B (B.subtype : B →+* ℂ).toRatAlgHom j.toRatAlgHom
    exact ⟨σ, hσ⟩
  · obtain ⟨y, rfl⟩ := mem_range_of_fixed_by_aut2 B (B.subtype : B →+* ℂ).toRatAlgHom z
      fun σ hσ => hz σ fun y hy => hσ ⟨y, hy⟩
    exact y.2

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
