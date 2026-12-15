/- Reading edition
Shows that moving one position to an unused slot changes the extended profile family by
composing with the swap of the old and new slots at the given automorphism.
-/

module
public import P.AuxiliaryBounds.S.SlotExtensionOfUniformFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open scoped NNReal

namespace ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.ExtendProfileSwap

open ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open scoped Classical in
theorem extendProfile_update_eq_comp_swap {κ ν : Type} (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ) (x y : ν)
    (hx : pos α₀ = x) (hy : y ∉ Set.range pos) (σ : L ≃ₐ[ℚ] L) (weights7 : κ → ℕ → ℝ → ℝ≥0) :
    Setup2.extendProfile (Function.update pos α₀ y) σ weights7 = Setup2.extendProfile pos σ weights7 ∘ Equiv.swap (x, σ) (y, σ) := by
  classical
  have hyx : y ≠ x := fun h => hy ⟨α₀, hx.trans h.symm⟩
  have hUpdate : ∀ β, Function.update pos α₀ y β = if β = α₀ then y else pos β := fun β => by
    rw [Function.update_apply]
  have hinj : Function.Injective (Function.update pos α₀ y) := by
    intro a b hab
    rw [hUpdate, hUpdate] at hab
    by_cases ha : a = α₀ <;> by_cases hb : b = α₀
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd ⟨b, hab.symm⟩ hy
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd ⟨a, hab⟩ hy
    · rw [if_neg ha, if_neg hb] at hab
      exact hpos hab
  funext ⟨γ, τ'⟩
  rw [Function.comp_apply]
  by_cases hτ : τ' = σ
  · rw [hτ]
    by_cases hγx : γ = x
    · rw [hγx, Equiv.swap_apply_left]
      simp only [Setup2.extendProfile, if_true]
      rw [Function.extend_apply' _ _ _ ?_, Function.extend_apply' _ _ _ ?_]
      · rfl
      · rintro ⟨a, ha⟩
        exact hy ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        rw [hUpdate] at ha
        by_cases h : a = α₀
        · rw [if_pos h] at ha
          exact hyx ha
        · rw [if_neg h] at ha
          exact h (hpos (ha.trans hx.symm))
    by_cases hEq25 : γ = y
    · rw [hEq25, Equiv.swap_apply_right]
      simp only [Setup2.extendProfile, if_true]
      have h1 : Function.update pos α₀ y α₀ = y := by rw [hUpdate, if_pos rfl]
      rw [← hx, hpos.extend_apply]
      have h2 := hinj.extend_apply weights7 0 α₀
      rwa [h1] at h2
    have hNonzero : (γ, σ) ≠ (x, σ) := fun h => hγx (congrArg Prod.fst h)
    have hne' : (γ, σ) ≠ (y, σ) := fun h => hEq25 (congrArg Prod.fst h)
    rw [Equiv.swap_apply_of_ne_of_ne hNonzero hne']
    simp only [Setup2.extendProfile, if_true]
    by_cases hr : ∃ β, pos β = γ
    · obtain ⟨β, rfl⟩ := hr
      have hβ : β ≠ α₀ := fun h => hγx (by rw [h, hx])
      have hβ' : Function.update pos α₀ y β = pos β := by rw [hUpdate, if_neg hβ]
      rw [hpos.extend_apply]
      have h2 := hinj.extend_apply weights7 0 β
      rwa [hβ'] at h2
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ ?_]
      rintro ⟨a, ha⟩
      rw [hUpdate] at ha
      by_cases h : a = α₀
      · rw [if_pos h] at ha
        exact hEq25 ha.symm
      · rw [if_neg h] at ha
        exact hr ⟨a, ha⟩
  · have hNonzero : (γ, τ') ≠ (x, σ) := fun h => hτ (congrArg Prod.snd h)
    have hne' : (γ, τ') ≠ (y, σ) := fun h => hτ (congrArg Prod.snd h)
    rw [Equiv.swap_apply_of_ne_of_ne hNonzero hne']
    simp only [Setup2.extendProfile, if_neg hτ]

end ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.ExtendProfileSwap
