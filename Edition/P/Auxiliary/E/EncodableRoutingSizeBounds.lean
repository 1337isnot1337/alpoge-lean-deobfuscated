/- Reading edition
Shows that small-encodable state and operator data yield graph size bounds for indicators,
port encodings and labels, then combines a cardinality estimate into an overall N·q¹⁰²⁰
bound for the routing table.
-/

module

public import P.Auxiliary.G.GateBlockPlacementProducts

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ShiftedNames
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.empty2

variable {l a codeLength : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1)) (cd : 𝓜.squareCoords → Fin codeLength → F)
variable {R X Λ C T GateIndex U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype GateIndex] [Fintype U]
  {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → LatticeExpression l) → LaurentPoly}

lemma graph_size_state_readout (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ)
    (g : Option (Option T) → F) :
    hasGraphSizeBound s fun κ (_ : Unit) => g (st v i κ) :=
  (IsSmallEncodable.selectionMatrix (hst v i) (hst v) (fun _ => none) fun o _ => g o).le hs fun _ => rfl

lemma graph_size_operator_state_readout (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) (hab2 : ∀ v c, IsSmallEncodable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → LatticeExpression l) → LaurentPoly) → Option Λ)
    (g : ((Λ → LatticeExpression l) → LaurentPoly) → Option (Option (Option T)) → F) :
    hasGraphSizeBound s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  (IsSmallEncodable.selectionMatrix (hab2 v c) (hst v) sl g).le hs fun _ => rfl

lemma graph_size_active_port_indicator (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) (hab2 : ∀ v c, IsSmallEncodable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool)
    (j : C ⊕ Λ) :
    hasGraphSizeBound s fun κ (_ : Unit) => indicator2 (activePort (st · · κ) (op · · κ) v b j) := by
  cases b <;> rcases j with c | i
  · exact graph_size_operator_state_readout hst hab2 hs v c (fun _ => none) fun w _ => indicator2 (w ≠ 1)
  · exact graph_size_state_readout hst hs v i fun o => indicator2 (o ≠ none)
  · exact graph_size_operator_state_readout hst hab2 hs v c (fun _ => none) fun _ _ => indicator2 ((none : Option T) ≠ none)
  · exact graph_size_state_readout hst hs v i fun o => indicator2 (o.join ≠ none)

lemma graph_size_port_encoding_and_output (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) (hab2 : ∀ v c, IsSmallEncodable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (evalRight : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : ShiftedBaseIndex codeLength l (a + 1) J ⊕ U) :
    hasGraphSizeBound s fun κ (_ : Unit) =>
      Sum.elim (portEncoding e cd (st v · κ) (op v · κ) cl j) (evalRight (portOutput (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with ((k | p | p) | u)
  · exact graph_size_operator_state_readout hst hab2 hs v c (fun _ => none) fun w _ => operatorBaseCode e cd w k
  · exact graph_size_operator_state_readout hst hab2 hs v c (fun _ => none) fun w _ => operatorShift e cd w p
  · exact graph_size_operator_state_readout hst hab2 hs v c (fun w => operatorArgument e cd w p.1)
      fun w o => cl (if o = some none then none else operatorArgument e cd w p.1) p.2
  · exact graph_size_operator_state_readout hst hab2 hs v c (fun _ => none) fun _ _ => evalRight none u
  iterate 2 exact graph_size_state_readout hst hs v i fun _ => 0
  · exact graph_size_state_readout hst hs v i fun _ => cl (some i) p.2
  · exact graph_size_state_readout hst hs v i fun o => evalRight o.join u

lemma routing_overhead_le [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card GateIndex * 2 ^ M ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (h6 : card S + card U ≤ q) :
    card ((Σ j, RulePiece GateIndex J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (GateIndex × ((DyadicBlock J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ DyadicOutputIndex J M × U)) *
        (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h2 : 2 ≤ q := Fact.out
  have hDoubleJ : 2 ^ J < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hIndexJ : J + 1 ≤ q := by have : J < 2 ^ J := Nat.lt_two_pow_self; omega
  have hP : card (DyadicBlock J M) ≤ (J + 1) * 2 ^ M := by
    simpa using Finset.sum_le_card_nsmul univ (fun j : Fin (J + 1) => 2 ^ (M - j)) _
      fun j _ => Nat.pow_le_pow_right two_pos (Nat.sub_le M j)
  have hS : card (DyadicOutputIndex J M) ≤ card (DyadicBlock J M) * q := by
    simpa using Finset.sum_le_card_nsmul univ (fun p : DyadicBlock J M => 2 ^ p.1.1) q fun p _ =>
      ((Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2)).trans hDoubleJ.le)
  have hCardProductBound : card GateIndex * card (DyadicBlock J M) ≤ N * q ^ 1 := by
    nlinarith [Nat.mul_le_mul_left (card GateIndex) hP, Nat.mul_le_mul h3 hIndexJ]
  have : card GateIndex * card (DyadicOutputIndex J M) ≤ N * q ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (card GateIndex) hS, Nat.mul_le_mul_right q hCardProductBound]
  have : 16 * 2 ^ 1 ≤ q ^ 5 := (Nat.pow_le_pow_left h2 5).trans' (by norm_num)
  have e : card (Σ j, RulePiece GateIndex J M j) = card GateIndex * card (DyadicBlock J M) := by
    simp [Fintype.card_sigma, Finset.mul_sum]
  simp only [e, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  rw [Nat.mul_add (card GateIndex), ← mul_assoc (card GateIndex), ← mul_assoc (card GateIndex)]
  nb

lemma graph_size_dyadic_labels_and_outputs (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) (hab2 : ∀ v c, IsSmallEncodable m (2 ^ m) (op v c))
    (hIndexJ : J = m + 1) (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F))
    {evalRight : Option T → U → F} (hd : evalRight none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M)
    (h3 : card GateIndex * 2 ^ M ≤ N) (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (h6 : card (ShiftedBaseIndex codeLength l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (hLabelCardLeEightSq : 10 ^ 5 ≤ q)
    (hTwoMulNLePow : 2 * N ≤ 2 ^ σ) (hDoubleSizeLePow : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    hasGraphSizeBound (N * q ^ 1020) fun κ (y : GateIndex × (TaggedExpansionIndex J M γ codeLength l (a + 1) ⊕ DyadicOutputIndex J M × U)) =>
      y.2.elim (initialLabelBit e cd γ (st · · κ) (op · · κ) cl y.1)
        fun z => evalRight (blockOutput γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hQLeQPowTen : q ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  haveI : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have hDoubleJ : 2 ^ J = 2 * 2 ^ m := by rw [hIndexJ, pow_succ, mul_comm]
  have hTwoPowLtQ : 2 ^ m < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    calc _ ≤ q * (q * q * q) := Nat.mul_le_mul (by omega)
          (by nlinarith [Nat.mul_le_mul hTwoPowLtQ.le hTwoPowLtQ.le, Nat.mul_le_mul_right (q * q) hLabelCardLeEightSq])
      _ = q ^ 4 := by ring
      _ ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hQPowEstimate := graph_size_routed_port_data (q := q ^ 10) _ _ (graph_size_active_port_indicator hst hab2 hs) (graph_size_port_encoding_and_output e cd hst hab2 hs cl evalRight)
    (RulePiece GateIndex J M) hγ (by simp; omega) (fun j => by
      simpa using (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right two_pos (Nat.sub_le M j))).trans h3)
    h4 (h5.trans hQLeQPowTen) (by rw [Fintype.card_sum]; omega) (h7.trans hQLeQPowTen) (hLabelCardLeEightSq.trans hQLeQPowTen) hTwoMulNLePow hDoubleSizeLePow
  let r : GateIndex × (TaggedExpansionIndex J M γ codeLength l (a + 1) ⊕ DyadicOutputIndex J M × U) →
      (Σ j, RulePiece GateIndex J M j) × Bool × Fin (2 ^ J * γ + 1) × (ShiftedBaseIndex codeLength l (a + 1) J ⊕ U) := fun y =>
    y.2.elim (fun t => (⟨t.1.1, y.1, t.1.2⟩, t.2.1, t.2.2.1, .inl t.2.2.2))
      fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)
  refine (hasGraphSizeBound.comp hQPowEstimate (hasGraphSizeBound.assembleBits fun y => hasGraphSizeBound.graph_size_of_finite_lookup (κ := Unit) (fun _ => r y) fun w => w ())).le
    (routing_overhead_le hγ h3 h5 h6) fun κ => funext fun ⟨j, y⟩ => ?_
  rcases y with ⟨⟨c, p⟩, b, s, t⟩ | ⟨⟨⟨c, p⟩, s⟩, u⟩ <;>
    simp only [r, initialLabelBit, blockOutput, blockVertex, Sum.elim_inl, Sum.elim_inr, val_of_nat_active_rank hγ _ true] <;>
    cases vertexAtPlace γ (activePort (st · · κ) (op · · κ)) (RulePiece GateIndex J M) ⟨c, j, p⟩ with
    | none => first | rfl | simp [hd]
    | some v =>
      simp only [Option.elim_some, Option.bind_some]
      cases selectByRank (activePort (st · · κ) (op · · κ) v _) (s : ℕ) <;> first | rfl | simp [hd]

end
end AuxiliaryTheory.SignedSumProduct.ShiftedNames
