/- Reading edition
For abelian Galois groups, counts characters nontrivial on an involution as half the
group, then shows real-place supports of realizing Hecke characters plus scaled complex
places of K add up to complex places of L.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.I.InfinityTypeOfRealizingHeckeCharacter
import P.Analytic.C.CharacterOrthogonalityForSubgroups

namespace Deduction2
namespace Chebotarev

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [IsGalois K L] in
open scoped Classical in
private lemma card_chars_nontrivial_on_involution (hab : ∀ a b : Gal(L/K), a * b = b * a) (τ : Gal(L/K))
    (hτ : orderOf τ = 2) :
    ((galoisCharacters K L).filter (fun ψ => ψ τ ≠ 1)).card = Nat.card Gal(L/K) / 2 := by
  have hsum := sum_characters_trivial_on_subgroup hab (Subgroup.zpowers τ) 1
  rw [Nat.card_zpowers, hτ] at hsum
  simp only [Subgroup.one_mem, ite_true] at hsum
  have hiff : ∀ ψ : Gal(L/K) →* ℂˣ, (∀ x ∈ Subgroup.zpowers τ, ψ x = 1) ↔ ψ τ = 1 := by
    intro ψ
    rw [Subgroup.forall_mem_zpowers]
    exact ⟨fun h => by simpa using h 1, fun h m => by rw [map_zpow, h, one_zpow]⟩
  have heq : ((galoisCharacters K L).filter (fun ψ => ψ τ = 1)).card = Nat.card Gal(L/K) / 2 := by
    have h2 : ∑ ψ ∈ galoisCharacters K L, (if ψ τ = 1 then (1 : ℂ) else 0) =
        ((Nat.card Gal(L/K) / 2 : ℕ) : ℂ) := by
      rw [← hsum]
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      by_cases h : ψ τ = 1
      · simp [h, hiff]
      · simp [h, hiff]
    rw [Finset.sum_boole] at h2
    exact_mod_cast h2
  have hCardEq : (galoisCharacters K L).card = Nat.card Gal(L/K) := card_characters_eq hab
  have hsplit : ((galoisCharacters K L).filter (fun ψ => ψ τ = 1)).card +
      ((galoisCharacters K L).filter (fun ψ => ψ τ ≠ 1)).card = (galoisCharacters K L).card := by
    convert Finset.card_filter_add_card_filter_not (s := galoisCharacters K L)
      (fun ψ : Gal(L/K) →* ℂˣ => ψ τ = 1)
  have hTwoDvdCard : 2 ∣ Nat.card Gal(L/K) := hτ ▸ orderOf_dvd_natCard τ
  omega

theorem sum_support_card_add_complex_places (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∑ ψ ∈ galoisCharacters K L, (realizingHeckeCharacter hr ψ).realSignPlaces.card + Nat.card Gal(L/K) * nrComplexPlaces K =
      nrComplexPlaces L := by
  classical
  choose φ τ hφ hτ using fun v : {v : InfinitePlace K // v.IsReal} =>
    exists_embedding_conj_over_real_place (L := L) v
  have hU : ∀ v, τ v = 1 ↔ v.1.IsUnramifiedIn L := by
    intro v
    have hc : (InfinitePlace.mk (φ v)).comap (algebraMap K L) = v.1 := by
      rw [comap_mk, hφ v, mk_embedding]
    rw [← hc, isUnramifiedIn_comap, (hτ v).isUnramified_mk_iff]
  have hFilterCard : ∀ v, ((galoisCharacters K L).filter (fun ψ => ψ (τ v) ≠ 1)).card =
      if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2 := by
    intro v
    split_ifs with h
    · rw [← hU] at h
      simp [h]
    · rw [← hU] at h
      exact card_chars_nontrivial_on_involution hab _ (ComplexEmbedding.orderOf_isConj_two_of_ne_one (hτ v) h)
  have h1 : ∀ ψ, (realizingHeckeCharacter hr ψ).realSignPlaces = Finset.univ.filter (fun v => ψ (τ v) ≠ 1) := by
    intro ψ
    ext v
    simp [mem_supportSet_iff_character_ne_one hr ψ v (φ v) (τ v) (hφ v) (hτ v)]
  have hL : ∑ ψ ∈ galoisCharacters K L, (realizingHeckeCharacter hr ψ).realSignPlaces.card =
      (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card *
        (Nat.card Gal(L/K) / 2) := by
    calc ∑ ψ ∈ galoisCharacters K L, (realizingHeckeCharacter hr ψ).realSignPlaces.card
        = ∑ ψ ∈ galoisCharacters K L, ∑ v, (if ψ (τ v) ≠ 1 then 1 else 0) := by
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          rw [h1, Finset.card_filter]
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, ∑ ψ ∈ galoisCharacters K L, (if ψ (τ v) ≠ 1 then 1 else 0) := Finset.sum_comm
      _ = ∑ v : {v : InfinitePlace K // v.IsReal}, (if v.1.IsUnramifiedIn L then 0 else Nat.card Gal(L/K) / 2) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.card_filter, hFilterCard]
      _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hRamifiedReal : ∀ v : InfinitePlace K, ¬ v.IsUnramifiedIn L → v.IsReal := by
    intro v hWitness
    by_contra hc
    rw [not_isReal_iff_isComplex] at hc
    exact hWitness (fun w hw => isUnramified_iff.mpr (Or.inr (by rw [hw]; exact hc)))
  have hB : (Finset.univ.filter
        (fun v : {v : InfinitePlace K // v.IsReal} => ¬ v.1.IsUnramifiedIn L)).card =
      (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card := by
    rw [Finset.compl_filter]
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      simpa using ha
    · intro a _ b _ h
      exact Subtype.ext h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b, hRamifiedReal b hb⟩, by simpa using hb, rfl⟩
  have hCardUnram := card_eq_card_isUnramifiedIn K L
  have hCardCompl := Finset.card_add_card_compl ({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at hCardUnram hCardCompl
  have E2 := card_add_two_mul_card_eq_rank L
  rw [← Module.finrank_mul_finrank ℚ K L, ← card_add_two_mul_card_eq_rank K] at E2
  have hCardGal : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  rw [← hCardGal] at hCardUnram E2
  have hTwoDvdCard : (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = 0 ∨
      2 * (Nat.card Gal(L/K) / 2) = Nat.card Gal(L/K) := by
    rcases Nat.eq_zero_or_pos (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card
      with h | h
    · exact Or.inl h
    · right
      obtain ⟨v, hWitness⟩ := Finset.card_pos.mp h
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hWitness
      exact Nat.two_mul_div_two_of_even (even_card_aut_of_not_isUnramifiedIn hWitness)
  rw [hL, hB]
  generalize (({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ).card = B at hCardUnram hCardCompl hTwoDvdCard ⊢
  generalize ((Finset.univ.filter (fun v : InfinitePlace K => v.IsUnramifiedIn L))).card = U
    at hCardUnram hCardCompl
  generalize Nat.card Gal(L/K) / 2 = m at hCardUnram hTwoDvdCard ⊢
  generalize Nat.card Gal(L/K) = n at hCardUnram E2 hTwoDvdCard ⊢
  have hBnEq : B * n = 2 * (B * m) := by
    rcases hTwoDvdCard with h | h
    · simp [h]
    · rw [← h]; ring
  zify at hCardUnram E2 hCardCompl hBnEq ⊢
  linear_combination hCardUnram - E2 + (n : ℤ) * hCardCompl - hBnEq

end

end Chebotarev
end Deduction2
