/- Reading edition
Proves countable characteristic zero fields embed into ℂ, algebraic extensions of
countable fields are countable, and builds compatible algebraically closed extensions
covering countable sets.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.T.TranscendenceBasesAndFieldAutomorphisms
import Mathlib

namespace Transcendence.K

open MvPolynomial Cardinal

theorem countable_char_zero_embeds_complex2 (L : Type) [Field L] [Countable L] [CharZero L] : Nonempty (L →+* ℂ) := by
  let M := AlgebraicClosure (FractionRing (MvPolynomial ℂ L))
  have h1 : #(FractionRing (MvPolynomial ℂ L)) = 𝔠 := by
    rw [FractionRing.cardinalMk, MvPolynomial.cardinalMk_eq_max, mk_complex]
    simp [aleph0_le_continuum]
  have h2 : #M = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max _ _).trans
    (by rw [h1]; simp [aleph0_le_continuum])) (h1 ▸ mk_le_of_injective (algebraMap _ M).injective)
  have : CharZero M := algebraRat.charZero _
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := M) (L := ℂ)
    (h2 ▸ aleph0_lt_continuum) (Cardinal.eq.1 (h2.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp (algebraMap L M)⟩

theorem countable_of_algebraic (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    [Countable F] : Countable L :=
  mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max F _).trans (by simp))

theorem exists_compatible_closed_extension {F Ω : Type} [Field F] [Countable F] [Field Ω] [IsAlgClosed Ω]
    (i : F →+* ℂ) (e : F →+* Ω) {X : Set Ω} (hX : X.Countable) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (e' : F →+* L) (f : L →+* Ω) (g : L →+* ℂ),
      f.comp e' = e ∧ g.comp e' = i ∧ X ⊆ f.range := by
  let _ := e.toAlgebra
  have : CharZero F := i.charZero
  let K := IntermediateField.adjoin F X
  have := hX.to_subtype
  have : Countable K := mk_le_aleph0_iff.1
    ((IntermediateField.cardinalMk_adjoin_le F _).trans (by simp))
  have := algebraicClosure.isAlgClosure K Ω
  have h1 := this.isAlgClosed
  have := algebraicClosure.isAlgebraic K Ω
  have := countable_of_algebraic K (algebraicClosure K Ω)
  let e' : F →+* algebraicClosure K Ω := (algebraMap K _).comp (algebraMap F K)
  have : CharZero (algebraicClosure K Ω) := (RingHom.charZero_iff e'.injective).1 inferInstance
  obtain ⟨g⟩ := countable_char_zero_embeds_complex2 (algebraicClosure K Ω)
  obtain ⟨σ, hσ⟩ := countable_embeddings_conjugate (g.comp e') i
  exact ⟨algebraicClosure K Ω, inferInstance, h1, e', algebraMap _ Ω, σ.toRingHom.comp g, rfl,
    RingHom.ext hσ, fun z hz => ⟨algebraMap K _ ⟨z, IntermediateField.subset_adjoin _ _ hz⟩, rfl⟩⟩

open PrimeSpectrum Topology
end Transcendence.K
