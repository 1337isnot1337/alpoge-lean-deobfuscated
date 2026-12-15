/- Reading edition
Constructs an injective routing map sending items with bounded class counts into routed
slots, and an associated translation-invariant circuit checking routed values, alongside a
transposition consistency size bound.
-/

module
public import P.Auxiliary.R.RoutingSizeArithmeticAndConstruction
public import P.Auxiliary.P.PermutationCyclesAndTaggedPairings
import P.Auxiliary.P.PlacementRenamingAndInjectiveMap
import P.Auxiliary.G.GreedyPermutationMatchingPart2
import P.Auxiliary.P.PartialShiftLookupCircuits

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

theorem exists_injective_bucket_routing : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (BinaryVector T × Fin B × Fin π → Fin b → F) → BinaryVector T × Fin B × Fin π → BinaryVector T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | binaryEncode (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, binaryEncode (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → binaryEncode (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (BinaryVector T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → LaurentPoly,
        hasTranslationInvariantSize (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : BinaryVector T × Fin B × Fin π | binaryEncode (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : BinaryVector T × Fin B × Fin π, binaryEncode (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = indicator2 (∀ g p v, x g (.inr (.inr p, v)) = maskedPushforward (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c₁, h⟩ := exists_bounded_tag_matching
  exact IndexSet.exists_binary_label_routing (c₁ := c₁) h

theorem transpose_check_size_with_advice {T' l T : ℕ} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Q : Type) [Fintype Q] (S : BinaryVector l → Prop) :
    hasSizeWithAdvice (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BinaryVector T → BinaryVector l × Q ⊕ Q × {j // S j} → F =>
      indicator2 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  exact translated_transpose_bound ε Q S

end
end AuxiliaryTheory.SignedSumProduct
