/- Reading edition
Proves there is a constant l such that, under size and width hypotheses, a growth
predicate exists covering all low-weight inputs and yielding a box bound for the gated
consistency product.
-/

module
public import P.Auxiliary.W.WeightClassCompressionReduction

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ForwardStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

theorem exists_sparse_pair_box_transfer : ∃ l, 1 ≤ l ∧ ∀ [Val] {Frame2 : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : BoxBudget} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    FlaggedBoxBound Frame2 T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ Good : (BinaryVector T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → Good S) ∧
      Box Frame2 h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : BinaryVector T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          indicator2 (Good fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * flaggedConsistencyProduct y := by
  obtain ⟨c, hc⟩ := exists_sparse_pair_reduction
  refine ⟨c + 1, Nat.le_add_left 1 c, ?_⟩
  intro _ Frame2 T h i W W' N j k τ τ' w p Q J _ _ hQ hBound hN hApproximation hWSpec hJT hTAux hTauAux hWeightAux hWCondition hW' hBControl
  obtain ⟨Q', J', _, _, Good, hJ', hQ', hRefinement, hR⟩ := hc T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (by simpa only [mul_assoc] using hBound) (by rw [pow_add]; norm_num; omega) hApproximation hWSpec hJT
    (by simp only [Fintype.card_fin]; nlinarith)
  have hQW : card Q' ≤ W' := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (c + 1) * (j + 1) * 2 ^ j * 64)
    calc (c + 1) * (j + 1) * 2 ^ j * 64 * card Q' = (c + 1) * (j + 1) * 64 * (2 ^ j * card Q') := by ring
      _ ≤ (c + 1) * (j + 1) * 64 * (c * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ hQ'
      _ = 64 * (c + 1) * (j + 1) ^ 5 * W * c := by ring
      _ ≤ 64 * (c + 1) * (j + 1) ^ 5 * W * (c + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 64 * (c + 1) ^ 2 * (j + 1) ^ 5 * W := by ring
      _ ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * W' := hW'
  have hCardJUpper : card J' ≤ (c + 1) * (j + 1) * 2 ^ j * 64 * N :=
    hJ'.trans (by
      rw [show c * (j + 1) * 2 ^ j * (64 * N) = ((j + 1) * 2 ^ j * 64 * N) * c by ring,
        show (c + 1) * (j + 1) * 2 ^ j * 64 * N = ((j + 1) * 2 ^ j * 64 * N) * (c + 1) by ring]
      exact Nat.mul_le_mul_left _ (by omega))
  have hR' := hR.mono (s' := (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w)) (α' := 0)
    (a' := (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w))
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + (k + 6) + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + (k + 6) + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (3 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (3 * w) := by ring)
    le_rfl
    (by
      simp only [Fintype.card_fin]
      calc c * 8 ^ j * W * (64 * N) * (τ + w + 1)
          = (8 ^ j * 64 * (W * N)) * (c * (τ + w + 1)) := by ring
        _ ≤ (8 ^ j * 64 * (W * N)) * ((c + 1) * (2 * w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (c + 1) * 8 ^ j * 64 * (W * N) * (2 * w) := by ring)
  exact ⟨Good, hRefinement, Box.use hR' (hBControl Q' J' (Fin j ⊕ Fin τ) (Fin w) hQW hCardJUpper (by simp; omega) (by simp))⟩

end
end AuxiliaryTheory.SignedSumProduct.ForwardStep
