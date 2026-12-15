/- Reading edition
Proves that field embeddings preserve and reflect system points, transport forms, and
identify split fibers and their valuation conditions after base change.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.Cone

variable {L M : Type} [Field L] [Field M]

private lemma map_aeval_eq_aeval_comp7 {σ : Type} (ρ : L →+* M) (x : σ → L) (P : MvPolynomial σ ℤ) :
    ρ (aeval x P) = aeval (ρ ∘ x) P := by
  exact comp_aeval_apply x ρ.toIntAlgHom P

private lemma valuation_le_iff_zero_or_div_mem (O : ValuationSubring M) (a b : M) :
    O.valuation a ≤ O.valuation b ↔ (b = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ a / b ∈ O) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hvb : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hvb]
    simp [hb]

private lemma comap_valuation_le_iff5 (ρ : L →+* M) (O : ValuationSubring M) (a b : L) :
    (O.comap ρ).valuation a ≤ (O.comap ρ).valuation b ↔ O.valuation (ρ a) ≤ O.valuation (ρ b) := by
  rw [valuation_le_iff_zero_or_div_mem, valuation_le_iff_zero_or_div_mem, ValuationSubring.mem_comap, map_div₀]
  simp only [map_eq_zero, ne_eq]

private lemma comap_valuation_eq_one_iff3 (ρ : L →+* M) (O : ValuationSubring M) (a : L) :
    (O.comap ρ).valuation a = 1 ↔ O.valuation (ρ a) = 1 := by
  rw [← map_one (O.comap ρ).valuation, ← map_one O.valuation, ← map_one ρ, le_antisymm_iff, le_antisymm_iff,
    comap_valuation_le_iff5, comap_valuation_le_iff5]

namespace System

variable (Q : System)

private lemma is_point_map_iff (ρ : L →+* M) (x : Fin Q.N → L) : Q.IsPoint2 (ρ ∘ x) ↔ Q.IsPoint2 x := by
  simp only [IsPoint2, ← map_aeval_eq_aeval_comp7, map_eq_zero_iff ρ ρ.injective, ne_eq]

private lemma map_mem_forms (ρ : L →+* M) (x : Fin Q.N → L) {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.forms2 x) :
    (z.1, ρ ∘ z.2) ∈ Q.forms2 (ρ ∘ x) := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have h : Sum.elim (ρ ∘ x) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) = ρ ∘ Sum.elim x (Sum.elim z.2 b) := by
    funext j
    rcases j with j | j | j <;> rfl
  rw [h, ← map_aeval_eq_aeval_comp7, hb i, map_zero]

private lemma forms_map_eq_image_of_split (ρ : L →+* M) (x : Fin Q.N → L) (hx : Q.IsSplitAlong x) :
    Q.forms2 (ρ ∘ x) = (fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2)) '' Q.forms2 x := by
  ext z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := hx M ρ z hz
    exact ⟨z', hz', rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact Q.map_mem_forms ρ x hz'

end System

theorem split_fiber_base_change : BaseChangeCompatibility2 := by
  intro Q L M _ _ ρ x
  refine ⟨Q.is_point_map_iff ρ x, fun z hz => Q.map_mem_forms ρ x hz, fun hx => ?_⟩
  have himage := Q.forms_map_eq_image_of_split ρ x hx
  have hinj : Function.Injective fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2) := by
    rintro ⟨S, z⟩ ⟨S', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (funext fun p => ρ.injective (congrFun h p))
  refine ⟨?_, ?_, fun O => ⟨fun a => ?_, ?_⟩⟩
  · intro L' _ ρ' z hz
    obtain ⟨z', hz', rfl⟩ := hx L' (ρ'.comp ρ) z hz
    exact ⟨(z'.1, ρ ∘ z'.2), Q.map_mem_forms ρ x hz', rfl⟩
  · rw [himage, hinj.injOn.encard_image]
  · simp only [System.ImportedBelow, himage, Set.forall_mem_image, Function.comp_apply, ← map_zpow₀,
      comap_valuation_le_iff5]
  · simp only [System.Good, himage, Set.exists_mem_image, Function.comp_apply, ← map_aeval_eq_aeval_comp7,
      comap_valuation_eq_one_iff3, ValuationSubring.mem_comap]

end ArithmeticCore.MilnorWood2.Cone
