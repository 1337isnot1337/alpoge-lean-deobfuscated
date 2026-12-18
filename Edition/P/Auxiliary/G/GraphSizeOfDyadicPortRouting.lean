/- Reading edition
For encodable states and operators with readout zero at none, uses port routing and the stated
size bounds to realize dyadic labels and output readouts with graph size at most N q^1020.
-/

module

public import P.Auxiliary.D.DyadicBlockPlacementAndEvaluation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DyadicPortRouting
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.empty2

variable {l a bitCount : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1)) (cd : 𝓜.Index → Fin bitCount → F)
variable {R X Λ C T GateIndex U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype GateIndex] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → BinaryVectorFn l) → LaurentPoly}

lemma graph_size_state_readout (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    hasGraphSizeBound s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).graph_size_select (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma graph_size_operator_state_readout (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) (hOpEncodable : ∀ v c, IsSmallEncodable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → BinaryVectorFn l) → LaurentPoly) → Option Λ) (g : ((Λ → BinaryVectorFn l) → LaurentPoly) → Option (Option (Option T)) → F) :
    hasGraphSizeBound s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((hOpEncodable v c).graph_size_select (hst v) sl g).le hs fun _ => rfl

lemma graph_size_active_port_indicator (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) (hOpEncodable : ∀ v c, IsSmallEncodable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    hasGraphSizeBound s fun κ (_ : Unit) => indicator2 (activePort (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact graph_size_operator_state_readout hst hOpEncodable hs v c (fun _ => none) fun u _ => indicator2 (u ≠ 1)
  · exact graph_size_state_readout hst hs v i fun u => indicator2 (u ≠ none)
  · exact graph_size_operator_state_readout hst hOpEncodable hs v c (fun _ => none) fun _ _ => indicator2 ((none : Option T) ≠ none)
  · exact graph_size_state_readout hst hs v i fun u => indicator2 (u.join ≠ none)

lemma graph_size_port_encoding_and_output (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) (hOpEncodable : ∀ v c, IsSmallEncodable m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (evalRight : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : ShiftedBaseIndex bitCount l (a + 1) J ⊕ U) :
    hasGraphSizeBound s fun κ (_ : Unit) => Sum.elim (portEncoding e cd (st v · κ) (op v · κ) cl j) (evalRight (portOutput (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact graph_size_operator_state_readout hst hOpEncodable hs v c (fun _ => none) fun u _ => operatorBaseCode e cd u k
  · exact graph_size_operator_state_readout hst hOpEncodable hs v c (fun _ => none) fun u _ => operatorShift e cd u k
  · exact graph_size_operator_state_readout hst hOpEncodable hs v c (operatorArgument e cd · k.1) fun u o => cl (if o = some none then none else operatorArgument e cd u k.1) k.2
  · exact graph_size_operator_state_readout hst hOpEncodable hs v c (fun _ => none) fun _ _ => evalRight none k
  · exact graph_size_state_readout hst hs v i fun _ => 0
  · exact graph_size_state_readout hst hs v i fun _ => 0
  · exact graph_size_state_readout hst hs v i fun _ => cl (some i) k.2
  · exact graph_size_state_readout hst hs v i fun u => evalRight u.join k

lemma routing_overhead_le [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card GateIndex * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (h6 : card S + card U ≤ q) :
    card ((Σ j, LevelPlace GateIndex J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (GateIndex × ((DyadicBlock J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ DyadicOutputIndex J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have hPowLeMul := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card GateIndex * card (DyadicBlock J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using two_pow_mono (by omega)).trans
      (by simp))
  have c2 : card (DyadicOutputIndex J M) ≤ card (DyadicBlock J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (two_pow_mono (by omega)).trans (by omega : 2 ^ J ≤ q)
  have hCardBound : card GateIndex * card (DyadicOutputIndex J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ mul_le_scaled_pow_add c1 (le_pow_one_of_le le_rfl))
  have hSigmaCard : card (Σ j, LevelPlace GateIndex J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have hRefl := le_refl (N * q ^ (10 * 100))
  have h32Le : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have hqTwo : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card GateIndex),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card GateIndex), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card GateIndex * card (DyadicBlock J M) = A, card GateIndex * card (DyadicOutputIndex J M) = B,
    card (Σ j, LevelPlace GateIndex J M j) = D at *
  nb

lemma graph_size_dyadic_labels_and_outputs (hst : ∀ v i, IsSmallEncodable m (2 ^ m) (st v i)) (hOpEncodable : ∀ v c, IsSmallEncodable m (2 ^ m) (op v c)) (hIndexJ : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {evalRight : Option T → U → F}
    (hd : evalRight none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card GateIndex * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (h6 : card (ShiftedBaseIndex bitCount l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (hTenPowFiveLeQ : 10 ^ 5 ≤ q)
    (hTwoMulNLePow : 2 * N ≤ 2 ^ σ) (hPowerLowerBound : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    hasGraphSizeBound (N * q ^ 1020) fun κ (y : GateIndex × (TaggedExpansionIndex J M γ bitCount l (a + 1) ⊕ DyadicOutputIndex J M × U)) =>
      y.2.elim (initialLabelBit e cd γ (st · · κ) (op · · κ) cl y.1) fun z => evalRight (blockOutput γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hPowJ : 2 ^ J = 2 ^ m * 2 := by rw [hIndexJ, pow_succ]
  have hqLePow : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have hPowLeMul := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have hSizeLe : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (pow_mono_exponent (by omega))
  have hMain := graph_size_routed_port_data (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => activePort (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (portEncoding e cd (st v · κ) (op v · κ) cl j) (evalRight (portOutput (st v · κ) j)))
    (graph_size_active_port_indicator hst hOpEncodable hSizeLe) (graph_size_port_encoding_and_output e cd hst hOpEncodable hSizeLe cl evalRight) (LevelPlace GateIndex J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((card_level_place_mul_pow hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) hTwoMulNLePow hPowerLowerBound
  refine (hMain.comp (hasGraphSizeBound.assembleBits fun y => hasGraphSizeBound.graph_size_of_finite_lookup (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (routing_overhead_le hγ h3 h5 h6) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [initialLabelBit, blockVertex, Sum.elim_inl]
    cases vertexAtPlace γ (activePort (st · · κ) (op · · κ)) (LevelPlace GateIndex J M) _
    · rfl
    · simp only [Option.elim_some]
      cases selectByRank (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [blockOutput, blockVertex, Sum.elim_inr, val_of_nat_active_rank hγ _ true]
    cases vertexAtPlace γ (activePort (st · · κ) (op · · κ)) (LevelPlace GateIndex J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases selectByRank (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end AuxiliaryTheory.SignedSumProduct.DyadicPortRouting
