/- Reading edition
Relates embeddings of countable fields into ℂ by automorphisms and shows that a suitable
characteristic power of each fixed element belongs to the base subfield.
-/

import P.AdditionalResults.T.TranscendenceBasesAndFieldAutomorphisms

namespace Transcendence.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem exists_complex_aut_of_embeddings {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x := by
  exact countable_embeddings_conjugate f g

theorem mem_base_of_galois_fixed {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar Ω q] (K : Subfield Ω)
    {x : Ω} (h : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → σ x = x) : ∃ n, x ^ q ^ n ∈ K := by
  have := Subfield.expChar K q
  obtain ⟨n, a, ha⟩ := expChar_pow_mem_range_of_fixed (k := K) q (a := x) fun σ hσ => h σ fun a ha => hσ ⟨a, ha⟩
  exact ⟨n, ha ▸ a.2⟩

end Transcendence.K
