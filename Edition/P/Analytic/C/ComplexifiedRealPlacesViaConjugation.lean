/- Reading edition
Shows a real place of K becomes complex in M exactly when the complex conjugation induced
by an extending embedding is a nontrivial Galois element.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity

namespace Deduction2

namespace RayNormReciprocity

namespace IntermediateField2

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem mem_complexifiedRealPlaces_iff_conj_ne_one (v : {v : InfinitePlace K // v.IsReal}) (φ : M →+* ℂ) (τ : Gal(M/K))
    (hφ : φ.comp (algebraMap K M) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ complexifiedRealPlaces K M ↔ τ ≠ 1 := by
  classical
  have hw0 : (InfinitePlace.mk φ).comap (algebraMap K M) = v.1 := by
    rw [InfinitePlace.comap_mk, hφ, InfinitePlace.mk_embedding]
  rw [ComplexEmbedding.isConj_ne_one_iff hτ, ← InfinitePlace.isReal_mk_iff,
    InfinitePlace.not_isReal_iff_isComplex]
  simp only [complexifiedRealPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := K) (hw.trans hw0.symm)
    rw [← hσ]
    exact (InfinitePlace.isComplex_smul_iff).2 hc
  · intro hc
    exact ⟨_, hw0, hc⟩

end

end IntermediateField2

end RayNormReciprocity

end Deduction2
