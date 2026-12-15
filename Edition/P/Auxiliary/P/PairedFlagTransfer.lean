/- Reading edition
Defines paired flag transfer properties with a transfer row index, constructs supporting
layouts and size estimates, and proves a real-valued count inequality, establishing
transfer for some constant under suitable hypotheses.
-/

module

public import P.Auxiliary.P.PermutationCyclesAndTaggedPairings
public import P.Auxiliary.F.FourVertexToTaggedGadget
public import P.Auxiliary.B.BatchedBoxRepresentationsPart2
import P.Auxiliary.P.PaddedLayeredTensorTransfer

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
def pairedFlagCount {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F)
    (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def HasPairedFlagTransfer (D i : ℕ) (p : GadgetParams) (x x' w s q C : ℕ) : Prop :=
  ∀ (J CodeBit : Type) [Fintype J] [Fintype CodeBit] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card CodeBit ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ paddedTensor : ((J × (Bool ⊕ CodeBit) ⊕ J × BlockCoordinate x' w) ⊕ (J × TransferRowIndex x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → LaurentPoly,
  hasSizeBound (C * N * (s + w)) paddedTensor ∧ (∀ z, VarsInRange i (i + 1) (paddedTensor z) ∧ norm2 D (paddedTensor z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ CodeBit) → F, hasOppositePairs (fun j k => c (j, k)) →
    batchedBoxRep D i p (2 * N) (N * (x * w))
      (fun z : J × BlockCoordinate x' w → F => indicator2 (∀ a b, sameActiveKey (fun j k => c (j, k)) a b →
        ∀ k, z (a, k) = z (b, k)))
      (fun z y => paddedTensor (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y) (fun _ y => pairedFlagCount y) ∧
    (∀ z y, paddedTensor (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * pairedFlagCount y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, paddedTensor (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × TransferRowIndex x → F, CutOutInWeight2 (fun r : J × BlockCoordinate x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) *
        (paddedTensor (Sum.elim (Sum.elim c z) y) * pairConsistencyIndicator y)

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

private lemma nonempty_transfer_layout {CodeBit : Type} [Fintype CodeBit] {x k τ C w : ℕ} (h1 : card CodeBit ≤ τ)
    (h2 : 2 * k ≤ τ) (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransfer2.LayeredLayout CodeBit (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1)
      w) := by
  have e {α β : Type} [Fintype α] [Fintype β] (h : card α ≤ card β) : α ↪ β :=
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨e (by simp <;> omega), e (by simp <;> omega), e (by simp <;> omega),
    e (by simp <;> omega), e (by simp <;> omega), (splitBoolTransferIndex _).trans ((Equiv.refl _).sumCongr
      (Fintype.equivFinOfCardEq (by simp <;> omega))), e (by simp <;> omega), fun _ _ => rfl⟩

private lemma transfer_layout_cost_bounds {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w)
    (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a) (hC : C = 10 ^ 5 * (x + 1) * a) (hWidthLower2 : C + 99 * τ ≤ w) :
    card (TransferRowIndex x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) +
      50 * a * (k + 1 + card (HeightTransfer2.BoxInputIndex (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransfer2.BoxRow (Bool ⊕ Fin (2 * x + 1)) ×
        HeightTransfer2.BoxColumn (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransfer2.BoxAuxIndex (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransfer2.BoxAuxIndex (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have hScaledXLeC : 10 ^ 5 * (x + 1) ≤ C := by rw [hC]; exact Nat.le_mul_of_pos_right _ a1
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option]
  have hLinearXBound : 4 * x + 10 ≤ 10 * (x + 1) := by omega
  have hTauCProdBound := Nat.mul_le_mul hLinearXBound (show τ + C + 2 + w ≤ 3 * w by omega)
  have hXTauProdBound := Nat.mul_le_mul hLinearXBound (show 4 * x + 13 + τ + w ≤ 3 * w by omega)
  have hxw : x ≤ x * w := Nat.le_mul_of_pos_right x (by omega)
  have hScaledCardBound := Nat.mul_le_mul_left a (show k + 2 * τ + 7 + 2 * card L ≤ 2 * ((x + 1) * w) by linarith)
  have hCMulWEq : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  have hCs : 1000 * s ≤ C * s := Nat.mul_le_mul_right s (by omega)
  have hay : (x + 1) * w ≤ a * ((x + 1) * w) := Nat.le_mul_of_pos_left _ a1
  have hy : 1000 ≤ (x + 1) * w := by linarith [Nat.zero_le (x * w)]
  constructor <;> linarith

private lemma weighted_width_le {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) :
    (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at hq h1 h2 hx
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : (f * (x + 3) * w : ℝ) ≤ N * w / q := by rw [le_div_iff₀ hq]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w),
    (by positivity : (0 : ℝ) ≤ n * w),
    mul_nonneg (by positivity : (0 : ℝ) ≤ f * w) (sub_nonneg.2 hx)]

theorem transfer (x q : ℕ) (hq : 0 < q) :
    ∃ C, ∀ (V : Val) (D i : ℕ) (p : GadgetParams) (x' w s : ℕ), x' ≤ x →
    HasPairGadget D i p x x' w s → HasPairedFlagTransfer D i p x x' w s q C := by
  obtain ⟨C, hC⟩ : ∃ C,
      C = 10 ^ 5 * (x + 1) * 2 ^ HeightTransfer2.matchingDependencyBound (2 * (q * (x + 3)) * (q * (x + 3))) := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, hA1, hA2, hAuxBound, hAFour, hProductBound⟩ J CodeBit _ _ N k τ hBound hN hK hk hw => ?_⟩
  have a1 : 1 ≤ 2 ^ HeightTransfer2.matchingDependencyBound (2 * (q * (x + 3)) * (q * (x + 3))) := Nat.one_le_two_pow
  have hHundredMulSuccLeC : 100 * (x + 1) ≤ C := by rw [hC]; nlinarith
  have hWidthLower2 : C + 99 * τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 99 ≤ C by omega)]
  obtain ⟨E⟩ := nonempty_transfer_layout (x := x) hK hk hHundredMulSuccLeC hWidthLower2
  obtain ⟨g, hg⟩ := exists_hitting_permutations (J := J) (q * (x + 3))
  let g' : ℕ → Equiv.Perm J := fun r =>
    if h : r < 2 * (q * (x + 3)) * (q * (x + 3)) then g ⟨r, h⟩ else 1
  have hg' : ∀ A B : Finset J, card J < q * (x + 3) * #A → card J < q * (x + 3) * #B →
      ∃ r < 2 * (q * (x + 3)) * (q * (x + 3)), ∃ a ∈ A, g' r a ∈ B := fun A B h1 h2 => by
    obtain ⟨r, a, ha, hb⟩ := hg A B h1 h2
    exact ⟨r, r.2, a, ha, by simpa [g', r.2] using hb⟩
  have hk' : card J ≤ 2 ^ k := hBound.trans hN
  have hn : card J < 2 ^ (k + 1) := hk'.trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
  have eL : (card (BlockCoordinate x' w) : ℝ) = x' * w := by simp [BlockCoordinate]
  have hL : card (BlockCoordinate x' w) ≤ x * w := by simpa [BlockCoordinate] using Nat.mul_le_mul_right w hx
  have hH : HeightTransfer2.LocalExpansionData D i p ((x + 1) * w : ℝ) A := ⟨fun b a θ y h => (hAuxBound b a θ y h).1,
    fun b a θ y h => (hAuxBound b a θ y h).2, hAFour, fun a => (hProductBound a).mono (by rw [eL]; linarith)⟩
  obtain ⟨hs1, hSAux⟩ := transfer_layout_cost_bounds (s := s) hL hk a1 hC hWidthLower2
  refine ⟨E.paddedTensor g' _ A, (HeightTransfer2.paddedTensor_size_bound E g' _ hA1 hk' hn).mono
    ((Nat.mul_le_mul hBound hs1).trans_eq (by ring)) fun _ => rfl, fun z => ?_, fun c hc => ?_⟩
  · exact (HeightTransfer2.paddedTensor_bounds E g' _ hA2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul hBound hSAux).trans_eq (by ring)))
  obtain ⟨μ, hμ⟩ := HeightTransfer2.exists_opposite_key_pairing hc
  refine ⟨(HeightTransfer2.active_key_equality_expansion E g' _ hk' hn hH hμ).mono (by omega) (Nat.mul_le_mul hBound hL),
    HeightTransfer2.padded_flag_weight_le_twice_count E g' _ hk' hn hH hμ, HeightTransfer2.exists_fixed_padded_orientation E g' _ hk' hn hH hμ, fun α => ?_⟩
  refine (HeightTransfer2.restricted_paddedTensor_cut_bound E g' _ hk' hn hH hμ (by positivity) α).mono ?_
  have := weighted_width_le (w := w) hq hx
    (hμ.twice_tag_weight_le E.e₄ E.e₅ (HeightTransfer2.unmatchedRankBits g' (2 * (q * (x + 3)) * (q * (x + 3))) c (k + 1)))
    ((hμ.unmatched_card_bound_of_mixing (g := g') hg').trans hBound)
  rw [eL]; linarith

end
end AuxiliaryTheory.SignedSumProduct
