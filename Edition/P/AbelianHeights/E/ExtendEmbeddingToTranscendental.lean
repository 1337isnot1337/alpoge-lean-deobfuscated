/- Reading edition
Shows that an embedding of a field into an algebraically closed field can be modified to
send a chosen transcendental element to any element transcendental over the image.
-/

module
public import P.AbelianHeights.R.ResidueTranscendenceAndGaussValuations

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant

open Function Set

namespace TranscendentalEmbeddingExtension2

variable {F K Λ : Type} [Field F] [Field K] [Field Λ] [Algebra F K] [Algebra F Λ]

private theorem transcendental_subalgebra_of_subfield (A : Subalgebra F Λ) (S : Subfield Λ) (h : (A : Set Λ) ⊆ S) {x : Λ}
    (hx : Transcendental S x) : Transcendental A x := by
  letI : Algebra A S := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower A S Λ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Injective (algebraMap A S) := fun a b hab =>
    Subtype.ext (congrArg (fun y : S => (y : Λ)) hab)
  exact hx.restrictScalars hinj

theorem exists_embedding_sending_transcendental [IsAlgClosed Λ] (θ : K →ₐ[F] Λ) {t : K} (ht : Transcendental F t) {s : Λ}
    (hs : Transcendental (θ : K →+* Λ).fieldRange s) :
    ∃ ι : K →+* Λ, (∀ c : F, ι (algebraMap F K c) = algebraMap F Λ c) ∧ ι t = s := by
  classical
  obtain ⟨B, hSub, hB⟩ := exists_isTranscendenceBasis_superset (R := F) (s := ({t} : Set K))
    ((algebraicIndependent_singleton_iff (R := F) (x := fun i : ({t} : Set K) => id (i : K)) ⟨t, rfl⟩).2 ht)
  have htB : t ∈ B := hSub (mem_singleton t)
  let G : K → Λ := fun k => if k = t then s else θ k
  have hθ : AlgebraicIndepOn F G (B \ {t}) := by
    have hsub : B \ {t} ⊆ B := diff_subset
    have h := (hB.1.comp (inclusion hsub) (inclusion_injective hsub)).map' (f := θ) θ.toRingHom.injective
    convert h using 1
    funext i
    exact if_neg fun h' => i.2.2 h'
  have hsB : Transcendental (Algebra.adjoin F (G '' (B \ {t}))) (G t) := by
    rw [show G t = s from if_pos rfl]
    refine transcendental_subalgebra_of_subfield _ _ ?_ hs
    have hle : Algebra.adjoin F (G '' (B \ {t})) ≤ θ.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, (if_neg fun h' => hk.2 h').symm⟩
    intro x hx
    obtain ⟨k, rfl⟩ := hle hx
    exact ⟨k, rfl⟩
  have hG : AlgebraicIndepOn F G B := by
    rw [← (insert_diff_singleton.trans (insert_eq_of_mem htB))]
    exact (AlgebraicIndepOn.insert_iff fun h => h.2 rfl).2 ⟨hθ, hsB⟩
  let φ₀ : FractionRing (MvPolynomial B F) →ₐ[F] Λ :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.2 hG)
  let E := IntermediateField.adjoin F (range ((↑) : B → K))
  let φ : E →ₐ[F] Λ := φ₀.comp hB.1.reprField
  haveI : Algebra.IsAlgebraic E K := hB.isAlgebraic_field
  letI : Algebra E Λ := φ.toRingHom.toAlgebra
  let ψ : K →ₐ[E] Λ := IsAlgClosed.lift
  have hψ : ∀ e : E, ψ (e : K) = φ e := fun e => ψ.commutes e
  refine ⟨ψ.toRingHom, fun c => (hψ (algebraMap F E c)).trans (φ.commutes c), ?_⟩
  have htE : t ∈ E :=
    IntermediateField.subset_adjoin F (range ((↑) : B → K)) (mem_range.2 ⟨⟨t, htB⟩, rfl⟩)
  have hrep : hB.1.reprField ⟨t, htE⟩ = algebraMap (MvPolynomial B F) (FractionRing (MvPolynomial B F))
      (MvPolynomial.X (⟨t, htB⟩ : B)) := by
    apply hB.1.aevalEquivField.injective
    show hB.1.aevalEquivField (hB.1.aevalEquivField.symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    ext
    simp [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
  show ψ t = s
  rw [hψ ⟨t, htE⟩]
  show φ₀ (hB.1.reprField ⟨t, htE⟩) = s
  rw [hrep]
  show IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.2 hG) _ = s
  have hinj : Injective (MvPolynomial.aeval fun b : B => G b).toRingHom := hG
  exact (IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial B F)) hinj _).trans
    ((MvPolynomial.aeval_X _ _).trans (if_pos rfl))

end TranscendentalEmbeddingExtension2

public theorem extend_embedding_transcendental : TranscendentalEmbeddingExtension2 := by
  intro κ Λ _ _ _ κ' t θ s ht hs
  letI : Algebra κ' Λ := (θ.comp κ'.subtype).toAlgebra
  let θ' : κ →ₐ[κ'] Λ := { θ with commutes' := fun _ => rfl }
  obtain ⟨ι, h₁, h₂⟩ := TranscendentalEmbeddingExtension2.exists_embedding_sending_transcendental θ' ht hs
  exact ⟨ι, fun x hx => h₁ ⟨x, hx⟩, h₂⟩

end ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
