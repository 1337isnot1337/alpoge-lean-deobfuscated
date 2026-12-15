/- Reading edition
Characterizes linear disjointness of two embeddings by vanishing of linear relations,
shows stability under composition and descent, and uses it to construct translating
automorphisms of compositum fields.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.I.IndependenceOfProductCoordinates
public import P.AbelianHeights.A.AutomorphismsOfLinearlyDisjointCompositum

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F E E' Ω Ω' : Type} [Field F] [Field E] [Field E'] [Field Ω] [Field Ω'] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E]
  [Algebra AlgebraicNumbers3 E'] [Algebra AlgebraicNumbers3 Ω] [Algebra AlgebraicNumbers3 Ω'] {g : ℕ}

public theorem linDisjoint_iff_sum_eq_zero2 {a : F →ₐ[AlgebraicNumbers3] Ω} {b : E →ₐ[AlgebraicNumbers3] Ω} : isLinearlyDisjoint a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent AlgebraicNumbers3 x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

public theorem isLinearlyDisjoint.comp {a : F →ₐ[AlgebraicNumbers3] Ω} {b : E →ₐ[AlgebraicNumbers3] Ω} (h : isLinearlyDisjoint a b) (k : E' →ₐ[AlgebraicNumbers3] E) :
    isLinearlyDisjoint a (b.comp k) :=
  linDisjoint_iff_sum_eq_zero2.2 fun n x hx y e i => by simpa using linDisjoint_iff_sum_eq_zero2.1 h n x hx (k ∘ y) e i

public theorem isLinearlyDisjoint.transfer5 {a : F →ₐ[AlgebraicNumbers3] Ω} {b : E →ₐ[AlgebraicNumbers3] Ω} (l : Ω →ₐ[AlgebraicNumbers3] Ω')
    (h : isLinearlyDisjoint (l.comp a) (l.comp b)) : isLinearlyDisjoint a b :=
  linDisjoint_iff_sum_eq_zero2.2 fun n x hx y e => linDisjoint_iff_sum_eq_zero2.1 h n x hx y (by simpa using congrArg l e)

private theorem linDisjoint_of_compositum_adjoin_top (hD : CompositumFractionSpec) {c c' : F →ₐ[AlgebraicNumbers3] Ω} {e : E →ₐ[AlgebraicNumbers3] Ω} {T : Fin g → F}
    (hT : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T) (p : isCompositumPair c e) (top : adjoin AlgebraicNumbers3 (Set.range c' ∪ Set.range e) = ⊤) : isLinearlyDisjoint c' e := by
  let _ := (e : E →+* Ω).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := AlgebraicNumbers3) (S := E) (A := Ω) fun c => (e.commutes c).symm
  have := hT.2
  have ind : AlgebraicIndependent E (c ∘ T) := algebraicIndependent_iff.2 fun P hP => by
    have li := CompositumAutomorphisms.linearIndependent_compositum_left c e p (ProductIndependence.linearIndependent_monomials_of_algIndep2 hT.1)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hP
    exact MvPolynomial.ext _ _ fun d => by_contra fun ne => ne (linearIndependent_iff'.1 li P.support P.coeff
      (by simpa [Algebra.smul_def] using hP) d (MvPolynomial.mem_support_iff.2 ne))
  let L := adjoin E (Set.range (c' ∘ T))
  have le : adjoin AlgebraicNumbers3 (Set.range T) ≤ (L.restrictScalars AlgebraicNumbers3).comap c' :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin E _ ⟨i, rfl⟩)
  have alg : Algebra.IsAlgebraic L Ω := ⟨fun y => by
    have hy : y ∈ adjoin AlgebraicNumbers3 (Set.range c' ∪ Set.range e) := top ▸ mem_top
    have hAlgClosureMem : ∀ z, e z ∈ algebraicClosure L Ω := fun z => (algebraicClosure L Ω).algebraMap_mem (algebraMap E L z)
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t := (algebraicClosure L Ω).toSubfield)).2 ?_ hy)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact e.commutes z ▸ hAlgClosureMem _
    · exact mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := adjoin AlgebraicNumbers3 (Set.range T)) z).map_of_comp_eq
        (((c' : F →+* Ω).comp (algebraMap (adjoin AlgebraicNumbers3 (Set.range T)) F)).codRestrict L fun t => le t.2)
        (c' : F →+* Ω) rfl)
    · exact hAlgClosureMem z⟩
  have := isAlgebraic_adjoin_iff_top.1 alg
  exact hD AlgebraicNumbers3 F E Ω c' g T inferInstance
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E (c' ∘ T) ind.cardinalMk_le_trdeg).1

public theorem translation_automorphism_exists : TranslationAutomorphismStep := by
  intro _ hD hP F _ _ G _ g T E Ψ _ _ _ _ c e a hT p
  obtain ⟨d, top⟩ := ((hP F E).2 Ψ c e).2.1.1 p
  obtain ⟨c', e', d'⟩ := G.add c (e.comp a) (d.comp a)
  obtain ⟨ι, hι⟩ := G.neg
  have top' : adjoin AlgebraicNumbers3 (Set.range c' ∪ Set.range e) = ⊤ := by
    let L := adjoin AlgebraicNumbers3 (Set.range c' ∪ Set.range e)
    let c₁ : F →ₐ[AlgebraicNumbers3] L := c'.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩)
    let e₁ : E →ₐ[AlgebraicNumbers3] L := e.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩)
    obtain ⟨b, hb, -⟩ := G.add c₁ ((e₁.comp a).comp ι) (.transfer5 L.val (d'.comp ι))
    have eq : L.val.comp b = c := G.injective _ _ (by
      rw [← G.map_pt, hb, map_add, G.map_pt, G.map_pt, show L.val.comp c₁ = c' from rfl,
        show L.val.comp ((e₁.comp a).comp ι) = (e.comp a).comp ι from rfl, ← G.map_pt (e.comp a), hι, map_neg, G.map_pt,
        AlgHom.comp_id, e', add_neg_cancel_right])
    refine eq_top_iff.2 (top ▸ adjoin_le_iff.2 ?_)
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    exacts [eq ▸ (b z).2, (e₁ z).2]
  have d₁ := linDisjoint_of_compositum_adjoin_top hD hT p top'
  obtain ⟨l, l₁, l₂⟩ := ((hP F E).2 Ψ c' e).2.2 Ψ c e p d₁
  have hSurj : Function.Surjective l := fun y => by
    have : (⊤ : IntermediateField AlgebraicNumbers3 Ψ) ≤ l.fieldRange := top' ▸ adjoin_le_iff.2 (by
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [⟨c z, DFunLike.congr_fun l₁ z⟩, ⟨e z, DFunLike.congr_fun l₂ z⟩])
    exact this mem_top
  subst l₁
  exact ⟨.ofBijective l ⟨l.injective, hSurj⟩, DFunLike.congr_fun l₂, ((hP F E).2 Ψ _ e).2.1.2 ⟨d₁, top'⟩, e'⟩

end ArithmeticCore.AbelianHeights2.Semistable2
