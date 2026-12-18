/- Reading edition
`fixing_subgroup_fixed_field` identifies the fixing subgroup of the fixed field of
`K'` with `K'`. `inducedCharacter_trivial_congr` transports the induced trivial
character along an equality of subgroups. `exists_embedding_conj_real` extends a real
place to an embedding of `M` and finds a Galois element giving complex conjugation
for that embedding. Assuming `galoisCharacterRealization` and a conjugacy hypothesis,
`exists_field_dedekind_realization` produces a number field `M'`, taken in the proof
to be the fixed field of `K'`. For `1 < s.re`, the exponential of the Artin log series
of the induced trivial character equals `dedekindZeta M' s`. It also expresses
`nrRealPlaces M' + nrComplexPlaces M'` and `nrComplexPlaces M'` using values of that
induced character. The namespace names `AuxiliaryInterpolation` and `GammaFactors`
are context only. This file proves no interpolation statement and no gamma factor.
-/

module

public import P.Zeta.T.TrivialCharacterPositivity
public import P.Zeta.I.InductionOfLocalFactorSeries
public import P.Zeta.T.TrivialCharacterDedekindZeta
public import P.Zeta.R.RealPlaceCountsViaInducedCharacters
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation.GammaFactors

open NumberField NumberField.InfinitePlace Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem fixing_subgroup_fixed_field (K' : Subgroup Gal(M/ℚ)) :
    fixingSubgroup3 (IntermediateField.fixedField K') M = K' := by
  refine Eq.trans ?_ (IntermediateField.fixingSubgroup_fixedField K')
  ext σ
  change (∀ x : IntermediateField.fixedField K', σ (algebraMap _ M x) = algebraMap _ M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField K' : Set M))
  rw [mem_fixingSubgroup_iff]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h x => h x x.2⟩

theorem inducedCharacter_trivial_congr {H H' : Subgroup Gal(M/ℚ)} (h : H = H') :
    inducedCharacter H (1 : H →* ℂˣ) = inducedCharacter H' (1 : H' →* ℂˣ) := by
  subst h
  rfl

theorem exists_embedding_conj_real {E : Type} [Field E] [NumberField E] [Algebra E M] [IsGalois E M]
    (v : {v : InfinitePlace E // v.IsReal}) :
    ∃ (φ : M →+* ℂ) (τ : Gal(M/E)), φ.comp (algebraMap E M) = v.1.embedding ∧
      ComplexEmbedding.IsConj φ τ := by
  have h1 := ComplexEmbedding.lift_comp_algebraMap M v.1.embedding
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)).comp
      (algebraMap E M) = (ComplexEmbedding.lift M v.1.embedding).comp (algebraMap E M) := by
    rw [ComplexEmbedding.conjugate_comp, h1]
    exact ComplexEmbedding.isReal_iff.1 (isReal_iff.1 v.2)
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (ComplexEmbedding.lift M v.1.embedding)
    (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)) h2.symm
  exact ⟨_, σ.symm, h1, hσ.symm⟩

theorem exists_field_dedekind_realization (hR : galoisCharacterRealization) (K' : Subgroup Gal(M/ℚ)) (φ : M →+* ℂ)
    (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M'),
      (∀ s : ℂ, 1 < s.re →
        Complex.exp (artinLogSeries (inducedCharacter K' (1 : K' →* ℂˣ)) s) = dedekindZeta M' s) ∧
      ((nrRealPlaces M' + nrComplexPlaces M' : ℕ) : ℂ) =
        (inducedCharacter K' (1 : K' →* ℂˣ) 1 + inducedCharacter K' (1 : K' →* ℂˣ) τ) / 2 ∧
      ((nrComplexPlaces M' : ℕ) : ℂ) =
        (inducedCharacter K' (1 : K' →* ℂˣ) 1 - inducedCharacter K' (1 : K' →* ℂˣ) τ) / 2 := by
  refine ⟨IntermediateField.fixedField K', inferInstance, inferInstance, ?_⟩
  have hsub := fixing_subgroup_fixed_field K'
  have hind : inducedCharacter K' (1 : K' →* ℂˣ) = inducedFunction2 (fixingSubgroup3 (IntermediateField.fixedField K') M)
      (pullbackClassFunction (fun _ : Gal(M/IntermediateField.fixedField K') => (1 : ℂ))) := by
    rw [← inducedCharacter_trivial_congr hsub]
    funext g
    simp only [inducedCharacter, MonoidHom.one_apply, Units.val_one]
    rfl
  obtain ⟨c, -, hc⟩ := hR (IntermediateField.fixedField K') M
    (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
  have hCardZero : c.realSignPlaces.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨φ', τ', hφ', hτ'⟩ := exists_embedding_conj_real (M := M) v
    exact (hc v φ' τ' hφ' hτ').1 hv (MonoidHom.one_apply τ')
  have hch : inducedCharacter (fixingSubgroup3 (IntermediateField.fixedField K') M)
      (restrictCharacter (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)) =
        inducedCharacter K' (1 : K' →* ℂˣ) := by
    rw [show restrictCharacter (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ) = 1 from
      MonoidHom.one_comp _]
    exact inducedCharacter_trivial_congr hsub
  obtain ⟨g1, g2⟩ := LocalFactors.induced_character_place_counts (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
    c hc φ τ hτ
  rw [hCardZero, Nat.sub_zero, hch] at g1
  rw [hCardZero, zero_add, hch] at g2
  refine ⟨fun s hs => ?_, g1, g2⟩
  rw [hind, LocalFactors.series_induction_eq _ hs, LocalFactors.exp_artinLogSeries_trivial_eq_dedekindZeta hs]

end ZetaTheory.AuxiliaryInterpolation.GammaFactors
