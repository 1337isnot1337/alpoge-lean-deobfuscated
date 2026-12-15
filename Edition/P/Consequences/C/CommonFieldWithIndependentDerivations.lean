/- Reading edition
Embeds two extensions of an algebraically closed field of characteristic zero into a
common field where derivations of the second extend while annihilating the first.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
open MvPolynomial

theorem exists_common_field_extending_derivs (k E K₀ K : Type) [Field k] [Field E] [IsAlgClosed E] [CharZero E] [Field K₀]
    [Field K] [Algebra k E] [Algebra E K₀] [Algebra E K] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (i' : K →ₐ[E] K₂), ∀ D : Derivation E K K, ∃ D' : Derivation E K₂ K₂,
        (∀ a, D' (i a) = 0) ∧ ∀ b, D' (i' b) = i' (D b) := by
  classical
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  let L := AlgebraicClosure (FractionRing (MvPolynomial s K₀))
  letI : Algebra k L := ((algebraMap E L).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E L := .of_algebraMap_eq fun _ => rfl
  let Y : s → L := fun t => algebraMap (MvPolynomial s K₀) L (X t)
  have hinj : Function.Injective (algebraMap (MvPolynomial s K₀) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial s K₀) (FractionRing (MvPolynomial s K₀)) L]
    exact (algebraMap (FractionRing (MvPolynomial s K₀)) L).injective.comp (IsFractionRing.injective _ _)
  have hY : AlgebraicIndependent K₀ Y :=
    (MvPolynomial.algebraicIndependent_X s K₀).map' (f := IsScalarTower.toAlgHom K₀ (MvPolynomial s K₀) L) hinj
  have hYE : AlgebraicIndependent E Y := hY.restrictScalars (algebraMap E K₀).injective
  let F := IntermediateField.adjoin E (Set.range ((↑) : s → K))
  let φ₀ : FractionRing (MvPolynomial s E) →ₐ[E] L :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.1 hYE)
  let φ : F →ₐ[E] L := φ₀.comp hs.1.aevalEquivField.symm.toAlgHom
  have hφ : ∀ t : s, φ ⟨t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩ = Y t := by
    intro t
    have e : hs.1.aevalEquivField.symm ⟨t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩ =
        algebraMap (MvPolynomial s E) _ (X t) := by
      rw [AlgEquiv.symm_apply_eq]
      ext
      simp
    change φ₀ (hs.1.aevalEquivField.symm _) = _
    rw [e]
    simp [φ₀, Y]
  letI : Algebra F L := φ.toAlgebra
  haveI : IsScalarTower E F L := .of_algebraMap_eq fun x => (φ.commutes x).symm
  haveI : Algebra.IsAlgebraic F K := hs.isAlgebraic_field
  let ψ : K →ₐ[F] L := IsAlgClosed.lift
  let i' : K →ₐ[E] L := ψ.restrictScalars E
  have hi' : ∀ t : s, i' t = Y t := by
    intro t
    have := ψ.commutes ⟨t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩
    exact this.trans (hφ t)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom E K₀ L, i',
    fun D => ?_⟩
  obtain ⟨D₀, hDAux⟩ := FieldDerivations.exists_derivation_of_independent (E := K₀) (C := L) (K := L) hY fun t => i' (D t)
  refine ⟨D₀.restrictScalars E, fun a => D₀.map_algebraMap a, fun b => ?_⟩
  letI : Algebra K L := i'.toRingHom.toAlgebra
  haveI : IsScalarTower E K L := .of_algebraMap_eq fun x => (i'.commutes x).symm
  let Δ : Derivation E K L := (D₀.restrictScalars E).compAlgebraMap K - (Algebra.linearMap K L).compDer D
  have hΔ : Δ b = 0 := FieldDerivations.derivation_zero_of_algebraic_adjoin Δ (S := Set.range ((↑) : s → K))
    (by
      rintro _ ⟨t, rfl⟩
      change D₀ (i' t) - i' (D t) = 0
      rw [hi', hDAux, sub_self])
    (hs.isAlgebraic_field.isAlgebraic b)
  exact sub_eq_zero.mp hΔ

end ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
