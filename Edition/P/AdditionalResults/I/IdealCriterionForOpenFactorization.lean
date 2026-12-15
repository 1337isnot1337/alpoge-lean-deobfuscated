/- Reading edition
Associates an ideal to the inverse image of an open subset so that factorization through
the open after base change is equivalent to generating the unit ideal.
-/

import P.AdditionalResults.A.AbelianProjectiveTransferStatements

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry

theorem exists_ideal_preimage_top_iff {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] (f : R →+* S), ⊤ ≤ (specMap2 f ≫ P) ⁻¹ᵁ U ↔ I.map f = ⊤ := by
  let Z : Set (PrimeSpectrum R) := ((P ⁻¹ᵁ U : Set (Spec (.of R))))ᶜ
  have hZClosed : IsClosed Z := (P ⁻¹ᵁ U).isOpen.isClosed_compl
  have hZeroLocusEqZ : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set R) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZClosed.closure_eq]
  refine ⟨PrimeSpectrum.vanishingIdeal Z, fun S _ f => ?_⟩
  have key : ∀ q : PrimeSpectrum S, q ∈ (specMap2 f ≫ P) ⁻¹ᵁ U ↔
      ¬ Ideal.map f (PrimeSpectrum.vanishingIdeal Z) ≤ q.asIdeal := by
    intro q
    rw [Ideal.map_le_iff_le_comap]
    have : q ∈ (specMap2 f ≫ P) ⁻¹ᵁ U ↔ PrimeSpectrum.comap f q ∉ Z :=
      ⟨fun h h' => h' h, fun h => not_not.1 h⟩
    rw [this]
    conv_lhs => rw [← hZeroLocusEqZ, PrimeSpectrum.mem_zeroLocus]
    exact Iff.rfl
  constructor
  · intro h
    by_contra hNonzero
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNonzero
    exact (key ⟨M, hM.isPrime⟩).1 (h (Set.mem_univ _)) hle
  · intro h q _
    exact (key q).2 fun hle => q.2.ne_top (eq_top_iff.2 (h ▸ hle))

end AbelianSetting2
