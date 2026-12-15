/- Reading edition
Shows that integer combinations of induced linear characters contain zero and are closed
under addition, integer scaling and finite sums, and contain every induced and linear
character.
-/

module

public import P.Zeta.I.InducedCharacterPredicates

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


variable {G : Type*} [Group G] [Fintype G]

theorem virtualInduced_zero : isIntCombInducedLinear (fun _ : G => (0 : ℂ)) :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, fun g => by simp⟩

theorem isIntCombInducedLinear.add {f f' : G → ℂ} (hf : isIntCombInducedLinear f) (hf' : isIntCombInducedLinear f') :
    isIntCombInducedLinear (fun g => f g + f' g) := by
  obtain ⟨ι, _, H, ψ, n, hn⟩ := hf
  obtain ⟨ι', _, H', ψ', n', hn'⟩ := hf'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim H H', fun i => match i with
    | .inl i => ψ i
    | .inr i => ψ' i, Sum.elim n n', fun g => ?_⟩
  show f g + f' g = _
  rw [Fintype.sum_sum_type, hn g, hn' g]
  rfl

theorem isIntCombInducedLinear.intCast_mul5 (n : ℤ) {f : G → ℂ} (hf : isIntCombInducedLinear f) : isIntCombInducedLinear (fun g => (n : ℂ) * f g) := by
  obtain ⟨ι, _, H, ψ, m, hm⟩ := hf
  refine ⟨ι, inferInstance, H, ψ, fun i => n * m i, fun g => ?_⟩
  simp only [hm g, Finset.mul_sum, Int.cast_mul, mul_assoc]

theorem isIntCombInducedLinear.finset_sum22 {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, isIntCombInducedLinear (f i)) : isIntCombInducedLinear (fun g => ∑ i ∈ s, f i g) := by
  induction s using Finset.induction_on with
  | empty => simpa using (virtualInduced_zero (G := G))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

theorem of_inducedCharacter (H : Subgroup G) (ψ : H →* ℂˣ) : isIntCombInducedLinear (inducedCharacter H ψ) :=
  ⟨Unit, inferInstance, fun _ => H, fun _ => ψ, fun _ => 1, fun g => by simp⟩

theorem of_linearCharacter (ψ : G →* ℂˣ) : isIntCombInducedLinear (fun g => (ψ g : ℂ)) := by
  have hc : ∀ g x : G, ψ (x⁻¹ * g * x) = ψ g := fun g x => by
    rw [map_mul, map_mul, map_inv, mul_comm (ψ x)⁻¹ (ψ g), inv_mul_cancel_right]
  have h : ∀ g, inducedCharacter (⊤ : Subgroup G) (ψ.comp (⊤ : Subgroup G).subtype) g = ψ g := by
    intro g
    have hCardNe : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [inducedCharacter, inducedFunction2, hc, Nat.card_eq_fintype_card, hCardNe]
  rw [show (fun g => (ψ g : ℂ)) = inducedCharacter ⊤ (ψ.comp (⊤ : Subgroup G).subtype) from
    funext fun g => (h g).symm]
  exact of_inducedCharacter _ _

end ZetaTheory
