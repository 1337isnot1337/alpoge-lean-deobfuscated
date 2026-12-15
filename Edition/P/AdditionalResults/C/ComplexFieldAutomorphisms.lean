/- Reading edition
Uses transcendence bases and algebraic closedness of ℂ to extend embeddings to
automorphisms, build translation automorphisms on transcendental elements, and show
Galois-fixed algebraic elements lie in the base.
-/

import Mathlib
import P.AdditionalResults.B.BivariateDescentToAlgebraicNumbers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C.ComplexAutomorphisms3

open Polynomial

noncomputable section

def complexParameters : Type := ℂ

instance complexCopyField : Field complexParameters := inferInstanceAs (Field ℂ)

instance complexCopyIsAlgClosed : IsAlgClosed complexParameters := inferInstanceAs (IsAlgClosed ℂ)

theorem exists_complex_endomorphism_extending {R : Type} [CommRing R] [IsDomain R] (α α' : R →+* ℂ)
    (hα : Function.Injective α) (hα' : Function.Injective α')
    (halg : ∀ z : ℂ, ∃ p : R[X], p ≠ 0 ∧ p.eval₂ α z = 0) :
    ∃ σ : ℂ →+* ℂ, σ.comp α = α' := by
  let _ : Algebra R ℂ := α.toAlgebra
  let _ : Algebra R complexParameters := (show R →+* complexParameters from α').toAlgebra
  have _ : Module.IsTorsionFree R ℂ := (Module.isTorsionFree_iff_algebraMap_injective).2 hα
  have _ : Module.IsTorsionFree R complexParameters := (Module.isTorsionFree_iff_algebraMap_injective).2 hα'
  have _ : Algebra.IsAlgebraic R ℂ := ⟨fun z => by
    obtain ⟨p, hp, h⟩ := halg z
    exact ⟨p, hp, by rw [aeval_def]; exact h⟩⟩
  let L : ℂ →ₐ[R] complexParameters := IsAlgClosed.lift
  refine ⟨(show ℂ →+* ℂ from L.toRingHom), ?_⟩
  ext r
  exact L.commutes r

theorem exists_poly_over_transcendence_basis (K : Type) [Field K] [Algebra K ℂ] (B : Set ℂ)
    (hB : IsTranscendenceBasis K ((↑) : B → ℂ)) (z : ℂ) :
    ∃ p : (MvPolynomial B K)[X], p ≠ 0 ∧
      p.eval₂ (MvPolynomial.aeval ((↑) : B → ℂ)).toRingHom z = 0 := by
  obtain ⟨p, hp, hz⟩ := (hB.isAlgebraic).isAlgebraic z
  refine ⟨p.map (hB.1.aevalEquiv.symm : _ →+* MvPolynomial B K), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff hB.1.aevalEquiv.symm.injective).2 hp
  · rw [Polynomial.eval₂_map]
    rw [aeval_def] at hz
    have hc : (MvPolynomial.aeval ((↑) : B → ℂ)).toRingHom.comp
        (hB.1.aevalEquiv.symm : _ →+* MvPolynomial B K) =
        algebraMap (Algebra.adjoin K (Set.range ((↑) : B → ℂ))) ℂ := by
      refine RingHom.ext fun a => ?_
      have h1 := hB.1.algebraMap_aevalEquiv (hB.1.aevalEquiv.symm a)
      rw [AlgEquiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hc]
    exact hz

theorem translation_automorphism_exists2 : ModularUnlikelyIntersections.C.PointMorphisms := by
  intro K _ _ y hy m
  have hind : AlgebraicIndepOn K id ({y} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (x := fun i : ({y} : Set ℂ) => id (i : ℂ))
      ⟨y, rfl⟩).2 hy
  obtain ⟨B, hSubset, hB⟩ := exists_isTranscendenceBasis_superset hind
  let i0 : B := ⟨y, hSubset rfl⟩
  let c : B → K := fun i => if i = i0 then (m : K) else 0
  let φ : MvPolynomial B K →ₐ[K] MvPolynomial B K :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (c i))
  let ψ : MvPolynomial B K →ₐ[K] MvPolynomial B K :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (c i))
  have hψφ : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ, ψ]
  have hInjective : Function.Injective φ := fun a b h => by
    have ha := AlgHom.congr_fun hψφ a
    have hb := AlgHom.congr_fun hψφ b
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let α : MvPolynomial B K →+* ℂ := (MvPolynomial.aeval ((↑) : B → ℂ)).toRingHom
  have hα : Function.Injective α := fun a b h => hB.1 h
  obtain ⟨liftHom9, hCommutes5⟩ := exists_complex_endomorphism_extending α (α.comp φ.toRingHom) hα (hα.comp hInjective) (exists_poly_over_transcendence_basis K B hB)
  refine ⟨{ liftHom9 with commutes' := fun k => ?_ }, ?_⟩
  · have h := congrArg (fun f => f (MvPolynomial.C k)) hCommutes5
    simpa [α] using h
  · have h := congrArg (fun f => f (MvPolynomial.X i0)) hCommutes5
    simpa [α, φ, c, i0] using h

theorem eval_basis_injective (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F]
    [Algebra K ℂ] (ι : F →ₐ[K] ℂ) (B : Set ℂ) (hB : AlgebraicIndependent K ((↑) : B → ℂ)) :
    Function.Injective (MvPolynomial.eval₂Hom (ι : F →+* ℂ) ((↑) : B → ℂ)) := by
  let _ : Algebra F ℂ := (ι : F →+* ℂ).toAlgebra
  have _ : IsScalarTower K F ℂ := IsScalarTower.of_algebraMap_eq (fun k => (ι.commutes k).symm)
  exact hB.extendScalars F

theorem embeddings_extend_to_automorphisms : ModularUnlikelyIntersections.C.EmbeddingsExtendToAutomorphisms := by
  intro K F _ _ _ _ _ ι ι'
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K ℂ
  let α : MvPolynomial B F →+* ℂ := MvPolynomial.eval₂Hom (ι : F →+* ℂ) ((↑) : B → ℂ)
  let α' : MvPolynomial B F →+* ℂ := MvPolynomial.eval₂Hom (ι' : F →+* ℂ) ((↑) : B → ℂ)
  have hα : Function.Injective α := eval_basis_injective K F ι B hB.1
  have hα' : Function.Injective α' := eval_basis_injective K F ι' B hB.1
  have halg : ∀ z : ℂ, ∃ p : (MvPolynomial B F)[X], p ≠ 0 ∧ p.eval₂ α z = 0 := by
    intro z
    obtain ⟨p, hp, hz⟩ := exists_poly_over_transcendence_basis K B hB z
    let f : MvPolynomial B K →+* MvPolynomial B F := MvPolynomial.map (algebraMap K F)
    have hf : Function.Injective f := MvPolynomial.map_injective _ (algebraMap K F).injective
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : α.comp f = (MvPolynomial.aeval ((↑) : B → ℂ)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro k
        simp [α, f]
      · intro i
        simp [α, f]
    rw [hc]
    exact hz
  obtain ⟨liftHom9, hCommutes5⟩ := exists_complex_endomorphism_extending α α' hα hα' halg
  refine ⟨{ liftHom9 with commutes' := fun k => ?_ }, ?_⟩
  · have h := congrArg (fun g => g (MvPolynomial.C (algebraMap K F k))) hCommutes5
    simpa [α, α'] using h
  · ext f
    have h := congrArg (fun g => g (MvPolynomial.C f)) hCommutes5
    simpa [α, α'] using h

theorem fixed_algebraic_mem_base (hA : ModularUnlikelyIntersections.C.EmbeddingsExtendToAutomorphisms) : ModularUnlikelyIntersections.C.FixedAlgebraicElementsInBase := by
  intro K _ _ y hy hfix
  have _ : CharZero K := ⟨fun a b h => by
    have h' := congrArg (algebraMap K ℂ) h
    simpa using h'⟩
  have hint : IsIntegral K y := hy.isIntegral
  by_contra hNonzero
  have h2 : 2 ≤ (minpoly K y).natDegree := (minpoly.two_le_natDegree_iff hint).2 hNonzero
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hint).separable
  have hcard : ((minpoly K y).aroots ℂ).card = (minpoly K y).natDegree :=
    IsAlgClosed.card_aroots_eq_natDegree
  have hnd : ((minpoly K y).aroots ℂ).Nodup := Polynomial.nodup_roots hsep.map
  have _ : FiniteDimensional K (IntermediateField.adjoin K ({y} : Set ℂ)) := IntermediateField.adjoin.finiteDimensional hint
  have hRootsEq : ∀ z ∈ (minpoly K y).aroots ℂ, z = y := by
    intro z hz
    let ι' : (IntermediateField.adjoin K ({y} : Set ℂ)) →ₐ[K] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv K hint).symm ⟨z, hz⟩
    obtain ⟨σ, hσ⟩ := hA K (IntermediateField.adjoin K ({y} : Set ℂ)) (IsScalarTower.toAlgHom K (IntermediateField.adjoin K ({y} : Set ℂ)) ℂ) ι'
    have h := congrArg (fun g => g (IntermediateField.AdjoinSimple.gen K y)) hσ
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ι',
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen] at h
    rw [← h]
    simpa using hfix σ
  have hle : (minpoly K y).aroots ℂ ≤ {y} :=
    (Multiset.le_iff_subset hnd).2 (fun z hz => by simp [hRootsEq z hz])
  have := Multiset.card_le_card hle
  simp at this
  omega

theorem galois_inputs_of_extension : ModularUnlikelyIntersections.C.hG7 := ⟨embeddings_extend_to_automorphisms, fixed_algebraic_mem_base embeddings_extend_to_automorphisms⟩

end

end ModularUnlikelyIntersections.C.ComplexAutomorphisms3

namespace ModularUnlikelyIntersections.C

theorem exists_galois_enclosure_with_lifts : ModularUnlikelyIntersections.C.PointMorphisms := ModularUnlikelyIntersections.C.ComplexAutomorphisms3.translation_automorphism_exists2

theorem embeddings_extend_holds : ModularUnlikelyIntersections.C.EmbeddingsExtendToAutomorphisms := ModularUnlikelyIntersections.C.ComplexAutomorphisms3.embeddings_extend_to_automorphisms

theorem fixed_algebraic_mem_base_holds : ModularUnlikelyIntersections.C.FixedAlgebraicElementsInBase := ModularUnlikelyIntersections.C.ComplexAutomorphisms3.fixed_algebraic_mem_base ModularUnlikelyIntersections.C.ComplexAutomorphisms3.embeddings_extend_to_automorphisms

theorem galois_inputs_hold : ModularUnlikelyIntersections.C.hG7 := ModularUnlikelyIntersections.C.ComplexAutomorphisms3.galois_inputs_of_extension

end ModularUnlikelyIntersections.C
