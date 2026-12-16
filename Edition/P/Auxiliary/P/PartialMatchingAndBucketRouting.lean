/- Reading edition
Exports size-bounded equal-label partial matching, translation-invariant injective
bucket routing with overflow under load bounds, and advice-bounded transpose checks.
-/

module

public import P.Auxiliary.S.SparseSupportRoutingCompression
public import P.Auxiliary.P.PermutationHittingAndTaggedPairs
import P.Auxiliary.P.PlacementRenamingAndBinaryRouting
import P.Auxiliary.G.GreedyPermutationMatching
import P.Auxiliary.B.BinaryShiftAndTransposeConstraints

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

theorem exists_partial_label_matching : ∃ c, ∀ (J KeyCoord Kv : Type) [Fintype J] [Fintype KeyCoord] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option KeyCoord → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : KeyCoord → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      hasSizeBound (c * q ^ 2 * card J * (card KeyCoord + card Kv + 1)) fun x : Bool × J × Option KeyCoord ⊕ J ⊕ Bool × J × Kv → F =>
        indicator2 ((∀ a, x (.inr (.inl a)) = indicator2 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = maskedPushforward (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := exists_bounded_tag_matching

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
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := exists_partial_label_matching
  IndexSet.exists_binary_label_routing h

theorem transpose_check_size_with_advice {T' l T : ℕ} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Q : Type) [Fintype Q] (S : BinaryVector l → Prop) :
    hasSizeWithAdvice (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BinaryVector T → BinaryVector l × Q ⊕ Q × {j // S j} → F =>
      indicator2 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := translated_transpose_bound ε Q S

end
end AuxiliaryTheory.SignedSumProduct
