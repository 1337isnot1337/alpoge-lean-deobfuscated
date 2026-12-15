/- Reading edition
Uses transcendence bases of ℂ over countable fields to extend embeddings to field
endomorphisms of ℂ, showing these preserve modular relations, CM points, modular rank, and
transcendence degree of conjugated sequences.
-/

import Mathlib
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.M.ModularRelationOverAlgebraicNumbers
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.M.ModularRelationFieldInputs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z.ComplexAutomorphisms2

open ModularUnlikelyIntersections (IsModularRelated IsCM2 AlgNumbers)

noncomputable section

theorem exists_ringHom_extension {F E M ι : Type} [Field F] [Field E] [Field M] [IsAlgClosed M]
    [Algebra F E] (f : F →+* M) {b : ι → E} (hb : AlgebraicIndependent F b)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range b)) E) (t : ι → M)
    (ht : Function.Injective (MvPolynomial.eval₂Hom f t)) :
    ∃ φ : E →+* M, (∀ c : F, φ (algebraMap F E c) = f c) ∧ ∀ i, φ (b i) = t i := by
  let _ : Algebra F M := f.toAlgebra
  let ψ : Algebra.adjoin F (Set.range b) →ₐ[F] M :=
    (MvPolynomial.aeval t).comp hb.aevalEquiv.symm.toAlgHom
  have hψ : Function.Injective ψ := by
    intro u v huv
    exact hb.aevalEquiv.symm.injective (ht huv)
  let _ : Algebra (Algebra.adjoin F (Set.range b)) M := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower F (Algebra.adjoin F (Set.range b)) M :=
    IsScalarTower.of_algebraMap_eq (fun c => (ψ.commutes c).symm)
  have _ : FaithfulSMul (Algebra.adjoin F (Set.range b)) M :=
    (faithfulSMul_iff_algebraMap_injective _ M).2 hψ
  have _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range b)) E := halg
  let φ' : E →ₐ[Algebra.adjoin F (Set.range b)] M := IsAlgClosed.lift
  refine ⟨φ'.toRingHom, fun c => ?_, fun i => ?_⟩
  · have h1 : algebraMap F E c =
        algebraMap (Algebra.adjoin F (Set.range b)) E (algebraMap F _ c) := rfl
    show φ' (algebraMap F E c) = f c
    rw [h1, φ'.commutes]
    exact ψ.commutes c
  · have hmem : b i ∈ Algebra.adjoin F (Set.range b) := Algebra.subset_adjoin ⟨i, rfl⟩
    have h1 : b i = algebraMap (Algebra.adjoin F (Set.range b)) E ⟨b i, hmem⟩ := rfl
    show φ' (b i) = t i
    rw [h1, φ'.commutes]
    show ψ ⟨b i, hmem⟩ = t i
    have h2 : hb.aevalEquiv.symm ⟨b i, hmem⟩ = MvPolynomial.X i := by
      rw [AlgEquiv.symm_apply_eq, Subtype.ext_iff]
      exact ((hb.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)).symm
    show MvPolynomial.aeval t (hb.aevalEquiv.symm ⟨b i, hmem⟩) = t i
    rw [h2, MvPolynomial.aeval_X]

theorem transcendence_basis_card_eq {F : Type} [Field F] [Algebra F ℂ] [Countable F] {s : Set ℂ}
    (hs : IsTranscendenceBasis F ((↑) : s → ℂ)) : Cardinal.mk s = Cardinal.mk ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem exists_extension_over {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (algebraMap F ℂ y) = f y := by
  have _ : FaithfulSMul F ℂ :=
    (faithfulSMul_iff_algebraMap_injective F ℂ).2 (algebraMap F ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F ℂ
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  have _ : FaithfulSMul f.fieldRange ℂ :=
    (faithfulSMul_iff_algebraMap_injective f.fieldRange ℂ).2 (algebraMap f.fieldRange ℂ).injective
  obtain ⟨s2, hBasis⟩ := exists_isTranscendenceBasis f.fieldRange ℂ
  have hc : Cardinal.mk s = Cardinal.mk s2 := (transcendence_basis_card_eq hs).trans (transcendence_basis_card_eq hBasis).symm
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  have hAlgIndep : AlgebraicIndependent f.fieldRange (fun i : s => ((e i : s2) : ℂ)) :=
    hBasis.1.comp e e.injective
  have hcomp : (algebraMap f.fieldRange ℂ).comp (f.rangeRestrictFieldEquiv : F →+* f.fieldRange) = f :=
    RingHom.ext fun _ => rfl
  have ht : Function.Injective
      (MvPolynomial.eval₂Hom f (fun i : s => ((e i : s2) : ℂ))) := by
    intro p q hpq
    have hMapInj : Function.Injective
        (MvPolynomial.map (σ := s) (f.rangeRestrictFieldEquiv : F →+* f.fieldRange)) :=
      MvPolynomial.map_injective _ f.rangeRestrictFieldEquiv.injective
    apply hMapInj
    apply (algebraicIndependent_iff_injective_aeval.1 hAlgIndep)
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
    exact hpq
  obtain ⟨σ, hσ, -⟩ := exists_ringHom_extension f hs.1 hs.isAlgebraic _ ht
  exact ⟨σ, hσ⟩

theorem exists_extension_ringHom {F : Type} [Field F] [Algebra F ℂ] [Countable F] (f : F →+* ℂ) :
    ∃ σ : ℂ →+* ℂ, ∀ y : F, σ (f y) = algebraMap F ℂ y := by
  have _ : Countable f.fieldRange := f.rangeRestrictFieldEquiv.surjective.countable
  obtain ⟨σ, hσ⟩ := exists_extension_over (F := f.fieldRange)
    ((algebraMap F ℂ).comp (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* F))
  refine ⟨σ, fun y => ?_⟩
  have h1 : f y = algebraMap f.fieldRange ℂ (f.rangeRestrictFieldEquiv y) := rfl
  rw [h1, hσ]
  simp

theorem exists_alg_indep_holds : ModularFiniteness.Z.ExistsAlgIndepOverCountable := by
  intro K hK r
  have _ : FaithfulSMul K ℂ :=
    (faithfulSMul_iff_algebraMap_injective K ℂ).2 (algebraMap K ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have hc := transcendence_basis_card_eq hs
  have _ : Infinite s := by
    rw [Cardinal.infinite_iff, hc, Cardinal.mk_complex]
    exact Cardinal.aleph0_le_continuum
  let e : Fin r ↪ s := Fin.valEmbedding.trans (Infinite.natEmbedding s)
  exact ⟨fun i => (e i : ℂ), hs.1.comp e e.injective⟩

theorem embed_over_basis_holds : ModularFiniteness.Z.EmbedOverTranscendenceBasis := by
  intro K L _ _ r b hb halg t ht
  have hAlgebraic : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range b)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  obtain ⟨φ, hφ, hb'⟩ := exists_ringHom_extension (algebraMap K ℂ) hb hAlgebraic t
    (fun p q h => algebraicIndependent_iff_injective_aeval.1 ht h)
  exact ⟨⟨φ, hφ⟩, hb'⟩

theorem extend_embedding_holds : ModularFiniteness.Z.torsionPairBound := by
  intro K L hL ι
  obtain ⟨σ, hσ⟩ := exists_extension_over (F := L) ι.toRingHom
  obtain ⟨σ', hσ'⟩ := exists_extension_ringHom (F := L) ι.toRingHom
  exact ⟨σ, σ', fun y => hσ y, fun y => hσ' y⟩

theorem modularRelated_of_aut (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ) (h : IsModularRelated N (σ x) (σ y)) :
    IsModularRelated N x y := by
  have _ : Countable (Subfield.closure ({x, y} : Set ℂ)) := by
    have h1 := Subfield.cardinalMk_closure_le_max ({x, y} : Set ℂ)
    have h2 : Cardinal.mk ({x, y} : Set ℂ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    exact Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  obtain ⟨τ, hτ⟩ := exists_extension_ringHom (F := Subfield.closure ({x, y} : Set ℂ))
    (σ.comp (Subfield.closure ({x, y} : Set ℂ)).subtype)
  have hx : x ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have hy : y ∈ Subfield.closure ({x, y} : Set ℂ) := Subfield.subset_closure (by simp)
  have h3 := ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant τ N (σ x) (σ y) h
  have hx' : τ (σ x) = x := hτ ⟨x, hx⟩
  have hy' : τ (σ y) = y := hτ ⟨y, hy⟩
  rwa [hx', hy'] at h3

theorem aut_preserves_modular_holds : ModularFiniteness.Z.AutPreservesModularStructure := by
  intro σ
  have hM : ∀ (N : ℕ) (x y : ℂ), IsModularRelated N (σ x) (σ y) ↔ IsModularRelated N x y :=
    fun N x y => ⟨modularRelated_of_aut σ N x y, ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant σ N x y⟩
  refine ⟨hM, fun x => ?_⟩
  rw [ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec (σ x), ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec x]
  simp only [hM]

theorem trdeg_le_image (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    ModularFiniteness.growthRate K0 s ≤ ModularFiniteness.growthRate K0 (σ '' s) := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  unfold ModularFiniteness.growthRate
  obtain ⟨I, hIs, hI, hIc⟩ :=
    Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K0 ℂ).eRk s))
  refine Matroid.le_eRk_iff.2 ⟨σ '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
  rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
  have h1 : AlgebraicIndependent K0 (fun x : I => σ (x : ℂ)) := hI.map' hinj
  exact (algebraicIndependent_image hinj.injOn).1 h1

theorem hasModularRankAtMost_aut {n : ℕ} (σ : ℂ →+* ℂ) (v : Fin n → ℂ) (r : ℕ) (h : hasModularRankAtMost v r) :
    hasModularRankAtMost (fun i => σ (v i)) r := by
  unfold hasModularRankAtMost ModularFiniteness.HasModularRankAtMost at h ⊢
  obtain ⟨T, hT, hi⟩ := h
  refine ⟨T, hT, fun i => ?_⟩
  rcases hi i with ⟨c, hc, hc2⟩ | ⟨a, ha, N, hN⟩
  · left
    refine ⟨σ c, ((aut_preserves_modular_holds σ).2 c).2 hc, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact congrArg σ (hc2 v (Set.mem_singleton v))
  · right
    refine ⟨a, ha, N, fun x' hx' => ?_⟩
    rw [Set.mem_singleton_iff.1 hx']
    exact ((aut_preserves_modular_holds σ).1 N _ _).2 (hN v (Set.mem_singleton v))

theorem conjugation_invariance_holds : ModularFiniteness.Z.ConjugationInvariance := by
  intro n K0 x r w σ
  have hinj : ∀ m, Function.Injective (σ m) := fun m => (σ m).toRingHom.injective
  refine ⟨fun h => ?_, ?_⟩
  · unfold isGenericRankSequence at h ⊢
    refine ⟨?_, ?_⟩
    · filter_upwards [h.1] with m hm
      refine ⟨hasModularRankAtMost_aut (σ m).toRingHom (x m) r hm.1, hm.2.trans ?_⟩
      have hr : Set.range (fun i => σ m (x m i)) = σ m '' Set.range (x m) := Set.range_comp _ _
      rw [hr]
      exact trdeg_le_image K0 (σ m) _
    · intro N i k hik
      filter_upwards [h.2 N i k hik] with m hm
      intro h'
      exact hm (((aut_preserves_modular_holds (σ m).toRingHom).1 N _ _).1 h')
  · ext F
    simp only [eventualVanishingIdeal, Set.mem_setOf_eq]
    apply Filter.eventually_congr
    refine Filter.Eventually.of_forall fun m => ?_
    rw [show MvPolynomial.aeval (fun i => σ m (x m i)) F = σ m (MvPolynomial.aeval (x m) F) from
      (MvPolynomial.comp_aeval_apply (x m) (σ m) F).symm]
    exact map_eq_zero_iff (σ m) (hinj m)

theorem kernel_level_algebraic_holds : ModularFiniteness.Z.relationAxioms := by
  intro N x y hxy
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (ModularUnlikelyIntersections.not_isModularRelated_zero _ _)
  obtain ⟨q, Ψ, hΨ⟩ := ModularUnlikelyIntersections.C.field_embedding_transfer4 N hN
  have hfin := ModularUnlikelyIntersections.C.Rho.finite_modular_relation_fiber ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds ModularUnlikelyIntersections.J.modular_polynomial_exists_spec N hN x
  have hex : ∃ j, (ModularUnlikelyIntersections.C.mapBivariate AlgNumbers (Ψ j)).map (Polynomial.evalRingHom x) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply Set.infinite_univ (α := ℂ)
    apply hfin.subset
    intro z _
    show IsModularRelated N x z
    rw [hΨ]
    intro j
    rw [← Polynomial.map_evalRingHom_eval, hcon j, Polynomial.eval_zero]
  obtain ⟨j, hj⟩ := hex
  have hxK : x ∈ IntermediateField.adjoin AlgNumbers ({x} : Set ℂ) :=
    IntermediateField.subset_adjoin AlgNumbers {x} (Set.mem_singleton x)
  let φ : Polynomial AlgNumbers →+* IntermediateField.adjoin AlgNumbers ({x} : Set ℂ) :=
    Polynomial.eval₂RingHom (algebraMap AlgNumbers _) ⟨x, hxK⟩
  have hcomp : (algebraMap (IntermediateField.adjoin AlgNumbers ({x} : Set ℂ)) ℂ).comp φ =
      (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap AlgNumbers ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [φ]
    · simp [φ]
  have hMapEq : ((Ψ j).map φ).map (algebraMap (IntermediateField.adjoin AlgNumbers ({x} : Set ℂ)) ℂ) =
      (ModularUnlikelyIntersections.C.mapBivariate AlgNumbers (Ψ j)).map (Polynomial.evalRingHom x) := by
    rw [Polynomial.map_map, ModularUnlikelyIntersections.C.mapBivariate, Polynomial.coe_mapRingHom, Polynomial.map_map, hcomp]
  refine ⟨(Ψ j).map φ, fun hP => hj ?_, ?_⟩
  · rw [← hMapEq, hP, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hMapEq, Polynomial.map_evalRingHom_eval]
    exact (hΨ x y).1 hxy j

end

end ModularFiniteness.Z.ComplexAutomorphisms2
