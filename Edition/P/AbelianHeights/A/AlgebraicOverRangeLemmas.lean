/- Reading edition
Develops algebraicity over the field adjoining a family to ℚ̄, covering membership,
transitivity, subfield closures, monic polynomial roots and transfer to an ambient
subfield containing the family.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm ArithmeticCore.AbelianHeights2.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.WeightedBoundDescent

private theorem isAlgebraic_of_injective_comp {R S : Type*} [CommRing R] [CommRing S] [Algebra R ℂ]
    [Algebra S ℂ] (f : R →+* S) (hf : Function.Injective f)
    (hc : (algebraMap S ℂ).comp f = algebraMap R ℂ) {y : ℂ}
    (hy : IsAlgebraic R y) : IsAlgebraic S y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hpy

variable [Algebra AlgebraicNumbers3 ℂ]

theorem algebraic_over_range_of_mem_adjoin {J : Type} {t : J → ℂ} {y : ℂ} (h : y ∈ adjoin AlgebraicNumbers3 (Set.range t)) :
    IsAlgebraicOver t y :=
  isAlgebraic_algebraMap (R := adjoin AlgebraicNumbers3 (Set.range t)) (⟨y, h⟩ : adjoin AlgebraicNumbers3 (Set.range t))

theorem algebraic_over_range_trans {I J : Type} {v : I → ℂ} {t : J → ℂ} {y : ℂ}
    (h : ∀ i, v i ∈ adjoin AlgebraicNumbers3 (Set.range t)) (hy : IsAlgebraicOver v y) : IsAlgebraicOver t y := by
  have hle : adjoin AlgebraicNumbers3 (Set.range v) ≤ adjoin AlgebraicNumbers3 (Set.range t) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr h)
  exact isAlgebraic_of_injective_comp (IntermediateField.inclusion hle).toRingHom
    (IntermediateField.inclusion hle).toRingHom.injective (RingHom.ext fun _ => rfl) hy

theorem algebraic_over_range_subfield_closure {J : Type} {t : J → ℂ} {S : Set ℂ} (hS : ∀ y ∈ S, IsAlgebraicOver t y) :
    ∀ y ∈ Subfield.closure S, IsAlgebraicOver t y := by
  intro y hy
  have hle : Subfield.closure S ≤ (algebraicClosure (adjoin AlgebraicNumbers3 (Set.range t)) ℂ).toSubfield :=
    Subfield.closure_le.mpr fun z hz => mem_algebraicClosure_iff.mpr (hS z hz)
  exact mem_algebraicClosure_iff.mp (hle hy)

theorem algebraic_over_range_of_monic_root {G : ℕ} {u : Fin G → ℂ} {Φ : (MvPolynomial (Fin G) AlgebraicNumbers3)[X]}
    (hΦ : Φ.Monic) {y : ℂ}
    (hy : Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0) : IsAlgebraicOver u y := by
  set A := adjoin AlgebraicNumbers3 (Set.range u)
  let φ : MvPolynomial (Fin G) AlgebraicNumbers3 →+* A :=
    (MvPolynomial.aeval fun i => (⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
  have hc : (algebraMap A ℂ).comp φ = (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ]
    · intro i
      simp [φ]
  refine ⟨Φ.map φ, (hΦ.map φ).ne_zero, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hy

private theorem adjoin_le_algebraic_closure {J : Type} {T : J → ℂ} {E : Subfield ℂ}
    (hT : ∀ j, T j ∈ E) :
    (adjoin AlgebraicNumbers3 (Set.range T)).toSubfield ≤ (algebraicClosure E ℂ).toSubfield := by
  rw [adjoin_toSubfield, Subfield.closure_le]
  rintro z (⟨a, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    obtain ⟨p, hp, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    have hq : IsAlgebraic ℚ (algebraMap AlgebraicNumbers3 ℂ a) := by
      refine ⟨p, hp, ?_⟩
      rw [aeval_def,
        ← RingHom.ext_rat ((algebraMap AlgebraicNumbers3 ℂ).comp (algebraMap ℚ AlgebraicNumbers3)) (algebraMap ℚ ℂ),
        ← hom_eval₂, ← aeval_def, hpa, map_zero]
    exact isAlgebraic_of_injective_comp (algebraMap ℚ E) (algebraMap ℚ E).injective
      (RingHom.ext_rat _ _) hq
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := E) (⟨T j, hT j⟩ : E)

theorem is_algebraic_of_algebraic_over_range {J : Type} {T : J → ℂ} {E : Subfield ℂ} (hT : ∀ j, T j ∈ E) {y : ℂ}
    (hy : IsAlgebraicOver T y) : IsAlgebraic E y := by
  have hle := adjoin_le_algebraic_closure hT
  let f : adjoin AlgebraicNumbers3 (Set.range T) →+* algebraicClosure E ℂ :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC : IsAlgebraic (algebraicClosure E ℂ) y :=
    isAlgebraic_of_injective_comp f f.injective (RingHom.ext fun _ => rfl) hy
  exact hC.restrictScalars E

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.WeightedBoundDescent
