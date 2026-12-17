/- Reading edition
Assembles `index_power_divisibility_of_inertia` (`IndexPowerDivisibilityFromInertia`) from
assumed inputs, rather than proving inertia or divisibility from scratch: `hInertiaWitness`
supplies, in the normal closure, an automorphism with nonzero `embeddingIndex`, and `le`
(not a less-or-equal proof, despite the name) supplies the resulting power-divisibility conclusion.
This file proves the supporting identification of `index` with that embedding index
(`index_eq_embedding_index`, via `cycleType_permCongr`) and existence of a height-one prime
containing `p` (`exists_height_one_prime_over_prime`), then lifts the normal-closure
automorphism to the algebraic closure.
-/

import P.ExplicitBounds.D.DiscriminantStatementDefinitions
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.GoingUp

section

noncomputable section

namespace ArithBounds.FieldCounting.DiscriminantTools.IndexPowerDivisibilityFromInertia
open CountingFields2 NumberField Module IsDedekindDomain IntermediateField

theorem cycleType_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (g : Equiv.Perm α) : (e.permCongr g).cycleType = g.cycleType := by
  have h : e.permCongr g = g.extendDomain
      (e.trans (Equiv.subtypeUnivEquiv (p := fun _ : β => True) fun _ => trivial).symm) := by
    refine Equiv.ext fun b => ?_
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ trivial]
    simp
  rw [h, Equiv.Perm.cycleType_extendDomain]

instance numberFieldNormalClosure (K : EmbeddedNumberField) :
    NumberField (normalClosure ℚ K.1 (AlgebraicClosure ℚ)) := {}

theorem index_eq_embedding_index (K : EmbeddedNumberField) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    index K τ = embeddingIndex K.1 (τ.restrictNormal (normalClosure ℚ K.1 (AlgebraicClosure ℚ))) := by
  classical
  set L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  let e := normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)
  have hArrowCongrEq : (AlgEquiv.arrowCongr AlgEquiv.refl τ : Equiv.Perm (K.1 →ₐ[ℚ] AlgebraicClosure ℚ)) =
      e.permCongr (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L)) := by
    refine Equiv.ext fun f => AlgHom.ext fun x => ?_
    change τ (f x) = ((τ.restrictNormal L (e.symm f x) : L) : AlgebraicClosure ℚ)
    rw [← IntermediateField.algebraMap_apply, AlgEquiv.restrictNormal_commutes,
      IntermediateField.algebraMap_apply]
    rfl
  unfold index embeddingIndex
  rw [hArrowCongrEq]
  congr 2
  convert cycleType_permCongr e (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L))

theorem exists_height_one_prime_over_prime (L : Type) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal := by
  have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpPrimeInt.ne_zero).mpr hpPrimeInt
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(p : ℤ)}) ⊥ (by
      intro x hx
      have h0 : (x : 𝓞 L) = 0 := by simpa using Ideal.mem_comap.mp hx
      rw [Int.cast_eq_zero.mp h0]
      exact zero_mem _)
  have h1 : (p : ℤ) ∈ Q.under ℤ := by
    rw [hQp]
    exact Ideal.mem_span_singleton_self _
  have hmem : (p : 𝓞 L) ∈ Q := by
    have h2 := Ideal.mem_comap.mp h1
    rwa [map_natCast] at h2
  refine ⟨⟨Q, hQ, ?_⟩, hmem⟩
  rintro rfl
  exact hp.ne_zero (by simpa using hmem)

end ArithBounds.FieldCounting.DiscriminantTools.IndexPowerDivisibilityFromInertia

namespace ArithBounds.FieldCounting.DiscriminantTools
open CountingFields2 NumberField IntermediateField IndexPowerDivisibilityFromInertia

theorem index_power_divisibility_of_inertia : IndexPowerDivisibilityFromInertia := by
  intro hInertiaWitness le K p hp hpd
  classical
  let L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  obtain ⟨w, hw⟩ := exists_height_one_prime_over_prime L hp
  have hEmbeddingNonempty : Nonempty (K.1 →ₐ[ℚ] L) :=
    ⟨(normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)).symm K.1.val⟩
  obtain ⟨σ, hσ, hEmbeddingIndexNeZero⟩ := hInertiaWitness K.1 L w p hEmbeddingNonempty hp hw hpd
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L)
      (E := AlgebraicClosure ℚ) σ
  refine ⟨τ, ?_, ?_⟩
  · rw [index_eq_embedding_index]
    exact hEmbeddingIndexNeZero
  · rw [index_eq_embedding_index]
    exact le K.1 L w p _ hp hw hσ

end ArithBounds.FieldCounting.DiscriminantTools
