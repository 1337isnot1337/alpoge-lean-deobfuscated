/- Reading edition
Fix x ∈ ℕ and q > 0. Layered layouts and hitting permutations give one constant C
turning any pair gadget with x′ ≤ x into a paired flag transfer, uniformly in w and s.
-/

module

public import P.Auxiliary.P.PermutationHittingAndTaggedPairs
public import P.Auxiliary.Q.QuadraticLocalFactorSizeBounds
public import P.Auxiliary.B.BatchedBoxRepresentations
import P.Auxiliary.P.PaddedTensorForActiveKeyEquality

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
variable [Val]

abbrev TransferRowIndex (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def pairedFlagCount {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def HasPairedFlagTransfer (D i : ℕ) (p : GadgetParams) (x x' w s q C : ℕ) : Prop := ∀ (J CodeBit : Type) [Fintype J] [Fintype CodeBit] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card CodeBit ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ paddedTensor : ((J × (Bool ⊕ CodeBit) ⊕ J × BlockCoordinate x' w) ⊕ (J × TransferRowIndex x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → LaurentPoly,
  hasSizeBound (C * N * (s + w)) paddedTensor ∧ (∀ z, VarsInRange i (i + 1) (paddedTensor z) ∧ weightedCoeffNorm D (paddedTensor z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ CodeBit) → F, hasOppositePairs (fun j k => c (j, k)) →
    batchedBoxRep D i p (2 * N) (N * (x * w)) (fun z : J × BlockCoordinate x' w → F => indicator2 (∀ a b, sameActiveKey (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => paddedTensor (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) (fun _ y => pairedFlagCount y) ∧
    (∀ z y, paddedTensor (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * pairedFlagCount y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, paddedTensor (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × TransferRowIndex x → F, CutRankBound (fun r : J × BlockCoordinate x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) * (paddedTensor (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y)

private def splitBoolTransferIndex (R : Type) : HeightTransfer2.BoxRow (Bool ⊕ R) ≃ (Bool × Bool) ⊕ HeightTransfer2.BoxRow R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma nonempty_transfer_layout {CodeBit : Type} [Fintype CodeBit] {x k τ C w : ℕ} (h1 : card CodeBit ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransfer2.LayeredLayout CodeBit (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (splitBoolTransferIndex _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma transfer_layout_cost_bounds {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (hWLowerBound : C + 99 * τ ≤ w) :
    card (TransferRowIndex x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (HeightTransfer2.BoxInputIndex (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransfer2.BoxRow (Bool ⊕ Fin (2 * x + 1)) × HeightTransfer2.BoxColumn (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransfer2.BoxAuxIndex (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransfer2.BoxAuxIndex (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have hIndexCardLe : card (HeightTransfer2.BoxAuxIndex (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have hSumProductCardLe : card (TransferRowIndex x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have hBoxProductCardLe : card (HeightTransfer2.BoxRow (Bool ⊕ Fin (2 * x + 1)) × HeightTransfer2.BoxColumn (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have hTotalSizeLe : k + 1 + card (HeightTransfer2.BoxInputIndex (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have hOneLeProduct : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have hScaledSizeLe := Nat.mul_le_mul_left (50 * a) hTotalSizeLe
  have hMulProductLe := Nat.mul_le_mul_right ((x + 1) * w) a1
  have hThousandMulLe := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have hCMulWEq : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, hCMulWEq]
  constructor <;> linarith

private lemma weighted_width_le {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : GadgetParams) (x' w s : ℕ), x' ≤ x →
    HasPairGadget D i p x x' w s → HasPairedFlagTransfer D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ HeightTransfer2.matchingDependencyBound M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, hACondition, hAConstraint, hASpec⟩ J CodeBit _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have hWLowerBound : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (BlockCoordinate x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := nonempty_transfer_layout (x := x) h3 h4 (by omega) hWLowerBound
  obtain ⟨g₀, hg₀⟩ := hM ▸ exists_hitting_permutations (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : HeightTransfer2.LocalExpansionData D i p ((x + 1) * w) A := ⟨fun b a θ y h => (hACondition b a θ y h).1, fun b a θ y h => (hACondition b a θ y h).2,
    hAConstraint, fun a => (hASpec a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := transfer_layout_cost_bounds (s := s) hL h4 a1 hC hWLowerBound
  refine ⟨E.paddedTensor g M A, of_size_le (HeightTransfer2.paddedTensor_size_bound E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (HeightTransfer2.paddedTensor_bounds E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c hOppositePairs => ?_⟩
  obtain ⟨μ, hμ⟩ := HeightTransfer2.exists_opposite_key_pairing hOppositePairs
  refine ⟨(HeightTransfer2.active_key_equality_expansion E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), HeightTransfer2.padded_flag_weight_le_twice_count E g M hk hn host hμ,
    HeightTransfer2.exists_fixed_padded_orientation E g M hk hn host hμ, fun α => (HeightTransfer2.restricted_paddedTensor_cut_bound E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := weighted_width_le hq hx (hμ.twice_tag_weight_le (g := g) (D := M) E.e₄ E.e₅ (HeightTransfer2.unmatchedRankBits g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.unmatched_card_bound_of_mixing hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end AuxiliaryTheory.SignedSumProduct
