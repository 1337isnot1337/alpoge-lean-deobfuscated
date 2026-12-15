/- Reading edition
Shows that the norm of a nonzero element is positive at real places of the base that
become complex above, by pairing conjugate embeddings through a fixed-point-free
involution.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.I.InfinityTypeOfRealizingHeckeCharacter
import P.Analytic.C.ComplexifiedRealPlacesViaConjugation

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace

open scoped ComplexOrder

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem prod_pos_of_conj_involution {α : Type} [DecidableEq α] (g : α → α) (f : α → ℂ)
    (hg : ∀ a, g (g a) = a) (hfix : ∀ a, g a ≠ a) (hf : ∀ a, f (g a) = star (f a))
    (hNonzero : ∀ a, f a ≠ 0) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ a ∈ s, g a ∈ s) → 0 < ∏ a ∈ s, f a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hsProp
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hga : g a ∈ s.erase a := Finset.mem_erase.2 ⟨hfix a, hsProp a ha⟩
  have hc1 := Finset.card_erase_of_mem ha
  have hCardErase := Finset.card_erase_of_mem hga
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
  have htcl : ∀ b ∈ (s.erase a).erase (g a), g b ∈ (s.erase a).erase (g a) := by
    intro b hb
    simp only [Finset.mem_erase] at hb ⊢
    obtain ⟨hb1, hb2, hbSpec⟩ := hb
    refine ⟨?_, ?_, hsProp b hbSpec⟩
    · intro h
      apply hb2
      have := congrArg g h
      rwa [hg, hg] at this
    · intro h
      apply hb1
      rw [← h, hg]
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase _ f hga, ← mul_assoc]
  apply mul_pos
  · rw [hf a, ← starRingEnd_apply, Complex.mul_conj]
    exact Complex.zero_lt_real.2 (Complex.normSq_pos.2 (hNonzero a))
  · exact ih _ (by omega) _ rfl htcl

theorem norm_pos_at_ramified_real_place (x : M) (hx : x ≠ 0) (v : {v : InfinitePlace K // v.IsReal})
    (hWitness : v ∈ complexifiedRealPlaces K M) : 0 < embedding_of_isReal v.2 (Algebra.norm K x) := by
  classical
  obtain ⟨φ, τ, hφ, hτ⟩ := Deduction2.Chebotarev.exists_embedding_conj_over_real_place (L := M) v
  have hτ1 : τ ≠ 1 := (Deduction2.RayNormReciprocity.IntermediateField2.mem_complexifiedRealPlaces_iff_conj_ne_one v φ τ hφ hτ).1 hWitness
  have hinv : ∀ σ : Gal(M/K), τ * (τ * σ) = σ := by
    intro σ
    ext y
    apply φ.injective
    simp only [AlgEquiv.mul_apply, hτ.eq, star_star]
  have hfix : ∀ σ : Gal(M/K), τ * σ ≠ σ := fun σ h => hτ1 (mul_eq_right.1 h)
  have hf : ∀ σ : Gal(M/K), φ ((τ * σ) x) = star (φ (σ x)) := fun σ => by
    rw [AlgEquiv.mul_apply, hτ.eq]
  have hNonzero : ∀ σ : Gal(M/K), φ (σ x) ≠ 0 := fun σ =>
    (map_ne_zero φ).2 ((map_ne_zero σ).2 hx)
  have hP := prod_pos_of_conj_involution (fun σ : Gal(M/K) => τ * σ) (fun σ => φ (σ x)) hinv hfix hf
    hNonzero _ Finset.univ rfl (fun a _ => Finset.mem_univ _)
  have heq : ((embedding_of_isReal v.2 (Algebra.norm K x) : ℝ) : ℂ) = ∏ σ : Gal(M/K), φ (σ x) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply, Algebra.norm_eq_prod_automorphisms,
      map_prod]
  rw [← heq] at hP
  exact Complex.zero_lt_real.1 hP

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
