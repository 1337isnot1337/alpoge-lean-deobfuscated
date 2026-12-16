/- Reading edition
States as a proposition that every linear character of a Galois group of number fields
matches a Hecke character on Frobenius at unramified primes and on signs at real places.
-/

module

public import P.Zeta.H.HeckeCharacterLFunctions
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section

namespace ZetaTheory

open NumberField NumberField.InfinitePlace

open scoped Classical in
def galoisCharacterRealization : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ), ∃ c : HeckeCharacter K,
    (∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
      c.toFun (Q.under (𝓞 K)) =
        if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0) ∧
    ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.realSignPlaces ↔ ψ τ ≠ 1)

end ZetaTheory
