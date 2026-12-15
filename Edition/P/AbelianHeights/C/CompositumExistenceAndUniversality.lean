/- Reading edition
Characterizes compositum pairs as linearly disjoint embeddings generating the field,
realizes linearly disjoint embeddings inside a compositum, and proves the existence and
universal property statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.C.CompositumSymmetryProof
public import P.AbelianHeights.L.LinearDisjointnessAndTranslation

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal
open IntermediateField
open CompositumAutomorphisms (tensorProductMap3 tensorProductMap_injective exists_eq_div_of_tensor_images)
open scoped TensorProduct

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 Ω]
  {a : F →ₐ[AlgebraicNumbers3] Ω} {b : E →ₐ[AlgebraicNumbers3] Ω}

private theorem compositumPair_iff_linDisjoint_adjoin : isCompositumPair a b ↔ isLinearlyDisjoint a b ∧ adjoin AlgebraicNumbers3 (Set.range a ∪ Set.range b) = ⊤ := by
  have e : (algebraMap AlgebraicNumbers3 F).toAlgebra = ‹Algebra AlgebraicNumbers3 F› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [isCompositumPair, IsCompositum2, and_iff_right (a.comp_algebraMap.trans b.comp_algebraMap.symm), e]
  refine and_congr .rfl ?_
  rw [← toSubfield_inj, adjoin_toSubfield, Set.union_eq_self_of_subset_left (s := Set.range (algebraMap AlgebraicNumbers3 Ω))
    (by rintro _ ⟨c, rfl⟩; exact .inl ⟨_, a.commutes c⟩), Set.union_comm]
  rfl

private theorem exists_compositum2 (h : isLinearlyDisjoint a b) : ∃ (L : IntermediateField AlgebraicNumbers3 Ω) (a' : F →ₐ[AlgebraicNumbers3] L)
    (b' : E →ₐ[AlgebraicNumbers3] L), isCompositumPair a' b' ∧ L.val.comp a' = a ∧ L.val.comp b' = b := by
  let L := adjoin AlgebraicNumbers3 (Set.range a ∪ Set.range b)
  refine ⟨L, a.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩),
    b.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩), compositumPair_iff_linDisjoint_adjoin.2 ⟨.transfer5 L.val h, ?_⟩, rfl, rfl⟩
  apply lift_injective
  rw [lift_adjoin, lift_top, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

private theorem exists_alg_hom_mapping_transcendence_basis [IsAlgClosed Ω] {g : ℕ} {T : Fin g → F} {t : Fin g → Ω} (hT : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T)
    (ht : AlgebraicIndependent AlgebraicNumbers3 t) : ∃ a : F →ₐ[AlgebraicNumbers3] Ω, a ∘ T = t := by
  let P := MvPolynomial (Fin g) AlgebraicNumbers3
  let _ : Algebra P F := (MvPolynomial.aeval T : P →ₐ[AlgebraicNumbers3] F).toRingHom.toAlgebra
  let _ : Algebra P Ω := (MvPolynomial.aeval t : P →ₐ[AlgebraicNumbers3] Ω).toRingHom.toAlgebra
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have : FaithfulSMul P Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  have := hT.2
  have : Algebra.IsAlgebraic P F :=
    have := isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic (adjoin AlgebraicNumbers3 (Set.range T)) F)
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (hT.1.aevalEquiv : P →+* Algebra.adjoin AlgebraicNumbers3 (Set.range T))
      (RingHom.id F) hT.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun _ => rfl)
  let l : F →ₐ[P] Ω := IsAlgClosed.lift
  have key : ∀ p : P, l (MvPolynomial.aeval T p) = MvPolynomial.aeval t p := l.commutes
  exact ⟨⟨l, fun c => by simpa [P] using key (MvPolynomial.C c)⟩, funext fun i => by simpa [P] using key (.X i)⟩

public theorem compositum_existence_holds : CompositumExistenceStep := by
  intro _ hD F E _ _ _ _
  refine ⟨fun g T hT => ?_, fun Ω _ _ a b => ⟨fun h => ?_, compositumPair_iff_linDisjoint_adjoin, fun Φ _ _ i₁ i₂ p h => ?_⟩⟩
  · let R := FractionRing (MvPolynomial (Fin g) E)
    let Ω := AlgebraicClosure R
    have ind := ((MvPolynomial.algebraicIndependent_X (Fin g) E).map' (f := IsScalarTower.toAlgHom E _ R)
      (IsFractionRing.injective _ R)).map' (f := IsScalarTower.toAlgHom E R Ω) (algebraMap R Ω).injective
    obtain ⟨a, haSpec⟩ := exists_alg_hom_mapping_transcendence_basis hT (ind.restrictScalars (algebraMap AlgebraicNumbers3 E).injective)
    have := hT.2
    obtain ⟨L, a', b', p, -⟩ := exists_compositum2 (a := a) (b := IsScalarTower.toAlgHom AlgebraicNumbers3 E Ω)
      (linDisjoint_iff_sum_eq_zero2.2 fun n x hx y e => Fintype.linearIndependent_iff.1
        (hD AlgebraicNumbers3 F E Ω a g T inferInstance (haSpec ▸ ind) n x hx) y (by simpa [Algebra.smul_def] using e))
    exact ⟨L, _, _, a', b', p⟩
  · obtain ⟨L, a, b, p, rfl, rfl⟩ := exists_compositum2 h
    exact linDisjoint_iff_sum_eq_zero2.2 fun n x hx y e => linDisjoint_iff_sum_eq_zero2.1
      (compositumPair_iff_linDisjoint_adjoin.1 (Compositum2.compositum_symm_holds _ _ _ _ _ _ _ _ p)).1 n x hx y (L.val.injective (by simpa using e))
  · obtain ⟨L, a, b, p', rfl, rfl⟩ := exists_compositum2 h
    have hμ := tensorProductMap_injective i₁ i₂ p
    let _ : Algebra (F ⊗[AlgebraicNumbers3] E) Φ := (tensorProductMap3 i₁ i₂).toRingHom.toAlgebra
    have : IsScalarTower AlgebraicNumbers3 (F ⊗[AlgebraicNumbers3] E) Φ := .of_algebraMap_eq fun c => ((tensorProductMap3 i₁ i₂).commutes c).symm
    have : IsDomain (F ⊗[AlgebraicNumbers3] E) := hμ.isDomain (tensorProductMap3 i₁ i₂).toRingHom
    have : FaithfulSMul (F ⊗[AlgebraicNumbers3] E) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
    have : IsFractionRing (F ⊗[AlgebraicNumbers3] E) Φ := .of_field (R := _) (K := Φ) (exists_eq_div_of_tensor_images i₁ i₂ p)
    have key : ∀ t, IsFractionRing.liftAlgHom (K := Φ) (tensorProductMap_injective a b p') (tensorProductMap3 i₁ i₂ t) = tensorProductMap3 a b t :=
      fun t => IsFractionRing.lift_algebraMap (tensorProductMap_injective a b p') t
    exact ⟨L.val.comp (IsFractionRing.liftAlgHom (tensorProductMap_injective a b p')),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (x ⊗ₜ 1)),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (1 ⊗ₜ x))⟩

end ArithmeticCore.AbelianHeights2.Semistable2
