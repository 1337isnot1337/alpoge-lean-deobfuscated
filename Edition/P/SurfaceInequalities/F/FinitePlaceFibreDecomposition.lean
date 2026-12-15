/- Reading edition
Builds the map from finite places of an extension E to those of F below them, with local
degree e·f. It proves each fibre's degrees sum to [E:F].
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

namespace FiniteFibreFact

open IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def le_ack_five_factorial_add (w : FinitePlace E) : FinitePlace F :=
  FinitePlace.mk (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal)

def localDegree4 (w : FinitePlace E) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)

lemma local_degree_pos2 (w : FinitePlace E) : 0 < localDegree4 (F := F) w :=
  mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))

lemma finite_place_algebra_map_eq_pow2 (w : FinitePlace E) (a : F) :
    w (algebraMap F E a) = le_ack_five_factorial_add w a ^ localDegree4 (F := F) w := by
  have : w.maximalIdeal.asIdeal.LiesOver
      (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal) w.maximalIdeal a
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding_eq] at h
  rw [h]
  rfl

def primeOverToSpectrum (l : FinitePlace F) (q : l.maximalIdeal.asIdeal.primesOver (𝓞 E)) :
    HeightOneSpectrum (𝓞 E) :=
  ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver l.maximalIdeal.ne_bot q.2⟩

def finitePlacesAbove2 (l : FinitePlace F) : Finset (FinitePlace E) :=
  Finset.univ.image fun q => FinitePlace.mk (primeOverToSpectrum (E := E) l q)

lemma mem_finite_places_above_iff (l : FinitePlace F) (w : FinitePlace E) :
    w ∈ finitePlacesAbove2 l ↔ le_ack_five_factorial_add w = l := by
  constructor
  · intro hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
    have h2 := q.2.2
    unfold le_ack_five_factorial_add
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk]
    ext1
    exact (Ideal.over_def q.1 l.maximalIdeal.asIdeal).symm
  · intro hw
    have h1 : w.maximalIdeal.asIdeal.under (𝓞 F) = l.maximalIdeal.asIdeal := by
      rw [← hw]
      unfold le_ack_five_factorial_add
      rw [FinitePlace.maximalIdeal_mk]
      rfl
    refine Finset.mem_image.mpr ⟨⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, ⟨h1.symm⟩⟩,
      Finset.mem_univ _, ?_⟩
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk]
    rfl

lemma sum_local_degree_eq_finrank2 (l : FinitePlace F) :
    ∑ w ∈ finitePlacesAbove2 (E := E) l, localDegree4 (F := F) w = finrank F E := by
  unfold finitePlacesAbove2
  rw [Finset.sum_image]
  · have key := Ideal.sum_ramification_inertia_eq_finrank l.maximalIdeal.asIdeal (𝓞 E)
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at key
    rw [← key]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold localDegree4
    rw [FinitePlace.maximalIdeal_mk]
    rfl
  · intro q _ q' _ h
    rw [FinitePlace.mk_eq_iff] at h
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

end FiniteFibreFact

theorem finite_fibre_fact_holds : FiniteFibreFact := by
  intro F E _ _ _ _ _
  exact ⟨FiniteFibreFact.le_ack_five_factorial_add, FiniteFibreFact.localDegree4, FiniteFibreFact.local_degree_pos2, FiniteFibreFact.finite_place_algebra_map_eq_pow2,
    fun l => ⟨FiniteFibreFact.finitePlacesAbove2 l, FiniteFibreFact.mem_finite_places_above_iff l, FiniteFibreFact.sum_local_degree_eq_finrank2 l⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
