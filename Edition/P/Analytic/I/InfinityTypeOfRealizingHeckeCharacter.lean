/- Reading edition
Shows each real place admits an extending embedding with a conjugation element, and that
the realizing Hecke character’s sign set consists of places where the character is
nontrivial on conjugation.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.F.FrobeniusCharacterWeightedCounts

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem exists_embedding_conj_over_real_place (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let embedding2 : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L embedding2).comp (algebraMap K L) = embedding2 :=
    ComplexEmbedding.lift_comp_algebraMap L embedding2
  have hConjugateEmbeddingEq : ComplexEmbedding.conjugate embedding2 = embedding2 :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L embedding2)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L embedding2).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, hConjugateEmbeddingEq]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L embedding2) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L embedding2)) h2.symm
  exact ⟨ComplexEmbedding.lift L embedding2, σ.symm, h1, hσ.symm⟩

theorem mem_supportSet_iff_character_ne_one (hr : galoisCharacterRealization) (ψ : Gal(L/K) →* ℂˣ)
    (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K))
    (hφ : φ.comp (algebraMap K L) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ (realizingHeckeCharacter hr ψ).realSignPlaces ↔ ψ τ ≠ 1 := by
  unfold realizingHeckeCharacter
  exact (hr K L ψ).choose_spec.2 v φ τ hφ hτ

theorem supportSet_trivial_character_empty (hr : galoisCharacterRealization) :
    (realizingHeckeCharacter (K := K) (L := L) hr 1).realSignPlaces = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  obtain ⟨φ, τ, hφ, hτ⟩ := exists_embedding_conj_over_real_place (L := L) v
  rw [mem_supportSet_iff_character_ne_one hr 1 v φ τ hφ hτ]
  simp

end

end Chebotarev
end Deduction2
