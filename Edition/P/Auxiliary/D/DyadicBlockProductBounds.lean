/- Reading edition
Defines selected shifted base terms and consistent block sums, assembles them into a
product over dyadic blocks, and combines size, norm and exponent-range estimates to bound
the resulting circuit.
-/

module

public import P.Auxiliary.G.GraphSizeBoundsAndRankedSelectionPart2
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
import P.Auxiliary.S.ShiftedLookupGraphSizes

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
set_option maxRecDepth 8000
variable {l a n codeLength : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin a) (cd : 𝓜.squareCoords → Fin codeLength → F)
abbrev ShiftedBaseIndex (codeLength l a n : ℕ) := Fin codeLength ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def selectedShiftedBase (baseSelection : Fin codeLength → F) (sh : Fin a × Fin l → F) (u : Fin a → LatticeExpression l) : LaurentPoly :=
  ∏ k, if baseSelection = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def ConsistentWithZero {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma consistent_iff_exists_assignment {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0)
    (t : J → Option A)
    (v : J → V) : ConsistentWithZero (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  have e1 : ∀ j : Option J, j.elim 0 (fun j => c (t j)) = c (j.bind t) := by
    rintro (_ | j) <;> simp [hc]
  constructor
  · intro h
    refine ⟨fun i => if hi : ∃ j, t j = some i then v hi.choose else 0,
      fun i hi => dif_neg fun ⟨j, hj⟩ => hi j hj, fun j => ?_⟩
    cases htj : t j with
    | none => simpa using h (some j) none (by simp [htj, hc])
    | some i =>
      have hi : ∃ j, t j = some i := ⟨j, htj⟩
      simp only [Option.elim_some, dif_pos hi]
      exact h (some j) (some hi.choose) (by simp [htj, hi.choose_spec])
  · rintro ⟨w, -, hw⟩ j j' h
    have e2 : ∀ j : Option J, j.elim 0 v = (j.bind t).elim 0 w := by
      rintro (_ | j) <;> simp [hw]
    simp only [e1, c.injective.eq_iff] at h
    rw [e2, e2, h]

variable {StateSequenceIndex OperatorSequenceIndex : Type} [Fintype StateSequenceIndex] [Fintype OperatorSequenceIndex]
def consistentBlockSum (baseVar3 : StateSequenceIndex → ShiftedBaseIndex codeLength l a n → F) (fieldVar : OperatorSequenceIndex → Fin n → F) (w : OperatorSequenceIndex → LatticeExpression l) : LaurentPoly :=
  ∑ u : StateSequenceIndex × Fin a → LatticeExpression l, indicator2 (ConsistentWithZero (Sum.elim (fun j k => baseVar3 j.1 (.inr (.inr (j.2, k)))) fieldVar)
      (Sum.elim u w)) *
    ∏ j, selectedShiftedBase e cd (fun k => baseVar3 j (.inl k)) (fun k => baseVar3 j (.inr (.inl k))) fun r => u (j, r)

private lemma shifted_base_cost_bound [Val] {ι : Type} {s : ℕ} (h : ∀ k, hasCubeInputSize s (𝓜.base k)) (baseSelection : Fin codeLength → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BinaryVector l → ι) :
    hasSizeBound (card 𝓜.squareCoords + (card 𝓜.squareCoords * (5 * codeLength + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.squareCoords * (10 * s)))))
    fun x =>
      selectedShiftedBase e cd (fun k => x (baseSelection k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have hCardEstimate := hasGraphSizeBound.assembleBits fun k => coordinate_equality_graph_size baseSelection (cd k)
  have args := hasGraphSizeBound.pi_family fun r => shifted_lookup_graph_size (ι := ι ⊕ 𝓜.squareCoords)
    (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := prod_uniform fun k => conditional_rule _ _ _
    (fun z : (ι ⊕ 𝓜.squareCoords) ⊕ Fin a × BinaryVector l → F => z (.inl (.inr k))) (DependsOnOneCoord.coord3 _)
    (reindex_vars (h k) fun pair : 𝓜.RelationInput k × BinaryVector l => .inr (e k pair.1, pair.2))
  refine (hCardEstimate.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [selectedShiftedBase]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : (fun i => x (baseSelection i)) = cd k <;> simp [hk]

private lemma shifted_base_cost_le_pow [Val] {ι : Type} {s q : ℕ} (h : ∀ k, hasCubeInputSize s (𝓜.base k)) (baseSelection : Fin codeLength → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BinaryVector l → ι) (h2 : card 𝓜.squareCoords + codeLength ≤ q) (h3 : a + 999 ≤ q)
    (hThousandLeQ2 : 1000 ≤ q) (h4 : l ≤ q) (h6 : 2 ^ l ≤ s) : hasSizeBound (s * q ^ 25) fun x =>
      selectedShiftedBase e cd (fun k => x (baseSelection k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  refine of_size_le (shifted_base_cost_bound e cd h baseSelection sh u) ?_
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow h6
  have hK : card 𝓜.squareCoords ≤ s * q ^ 1 := by nlinarith
  have hFiveMulAddOneLeQSq : 5 * codeLength + 1 ≤ q ^ 2 := by nlinarith
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  generalize 2 ^ l = t at *
  refine scaled_pow_bound_mono (add_le_scaled_pow_add_succ hK (add_le_scaled_pow_add_succ (mul_le_scaled_pow_add hK hFiveMulAddOneLeQSq) (add_le_scaled_pow_add_succ (mul_le_scaled_pow_add_comm (le_mul_pow_zero_of_le h6) (le_pow_one_of_le (by omega)))
    (add_le_scaled_pow_add_succ (mul_le_scaled_pow_add_comm (mul_le_scaled_pow_add (mul_le_scaled_pow_add (mul_le_scaled_pow_add_comm (add_le_scaled_pow_add_succ (le_mul_pow_zero_of_le h6) (le_mul_pow_zero_of_le h6)) (le_pow_one_of_le hThousandLeQ2)) hl) (pow_le_pow_mul_of_le_pow 2 hl)) (le_pow_one_of_le (by omega)))
      (mul_le_scaled_pow_add_comm (mul_le_scaled_pow_add_comm (le_mul_pow_zero_of_le le_rfl) (le_pow_one_of_le (by omega))) (le_pow_one_of_le (by omega))))))) (by omega)

private lemma block_sum_cost_bound [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, hasCubeInputSize s (𝓜.base k))
    (baseVar3 : StateSequenceIndex → ShiftedBaseIndex codeLength l a n → ι) (fieldVar : OperatorSequenceIndex → Fin n → ι) (w : OperatorSequenceIndex → BinaryVector l → ι) (hi : card StateSequenceIndex ≤ N)
    (ho : card OperatorSequenceIndex ≤ N) (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2)
    (h2 : card 𝓜.squareCoords + codeLength ≤ q) (h3 : a + 999 ≤ q) (hThousandLeQ2 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l)
    (h6 : 2 ^ l ≤ s) : hasSizeBound (N * (s * q ^ 50)) fun x =>
      consistentBlockSum e cd (fun j k => x (baseVar3 j k)) (fun j k => x (fieldVar j k)) fun j k => x (w j k) := by
  have cons := consistency_rule (ι ⊕ (StateSequenceIndex × Fin a) × BinaryVector l) (Option (StateSequenceIndex × Fin a ⊕ OperatorSequenceIndex)) (Fin n) (BinaryVector l) σ
    (fun y j => j.elim 0 (Sum.elim (fun statePair k => y (.inl (baseVar3 statePair.1 (.inr (.inr (statePair.2, k))))))
      fun o k => y (.inl (fieldVar o k))))
    (fun y j => j.elim 0 (Sum.elim (fun statePair p => y (.inr (statePair, p))) fun o p => y (.inl (w o p))))
    (by simp; nlinarith [Nat.mul_le_mul_right a hi])
    (by rintro (_ | (_ | _)) k <;> first | exact DependsOnOneCoord.const 0 | exact DependsOnOneCoord.coord3 _)
    (by rintro (_ | (_ | _)) p <;> first | exact DependsOnOneCoord.const 0 | exact DependsOnOneCoord.coord3 _)
  have ops := prod_uniform fun j : StateSequenceIndex => shifted_base_cost_le_pow e cd (ι := ι ⊕ (StateSequenceIndex × Fin a) × BinaryVector l) h
    (fun k => .inl (baseVar3 j (.inl k))) (fun k => .inl (baseVar3 j (.inr (.inl k))))
    (fun r p => .inr ((j, r), p)) h2 h3 hThousandLeQ2 h4 h6
  refine (sum_aux_vars (hasSizeBound.mul cons ops)).mono ?_ fun x => by
    rw [consistentBlockSum, ← sum_uncurry (A := StateSequenceIndex × Fin a) (B := BinaryVector l)]; rfl
  have e1 : card StateSequenceIndex * a + card OperatorSequenceIndex + 1 ≤ N * (a + 2) := by nlinarith [Nat.mul_le_mul_right a hi]
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow h6
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  calc _ ≤ N * a * 2 ^ l + (1000 * (N * (a + 2)) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 +
        N * (s * q ^ 25)) := by gcongr
    _ = N * (a * 2 ^ l + 1000 * (a + 2) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 + s * q ^ 25) := by ring
    _ ≤ N * (s * q ^ 50) := Nat.mul_le_mul_left _ (by
      generalize 2 ^ l = t at *
      exact scaled_pow_bound_mono (add_le_scaled_pow_add_succ (add_le_scaled_pow_add_succ (mul_le_scaled_pow_add_comm (le_mul_pow_zero_of_le h6) (le_pow_one_of_le (by omega))) (mul_le_scaled_pow_add (mul_le_scaled_pow_add_comm (add_le_scaled_pow_add_succ (add_le_scaled_pow_add_succ (le_mul_pow_zero_of_le (by omega))
        (le_mul_pow_zero_of_le h6)) (le_mul_pow_zero_of_le hs1)) (mul_le_pow_add (le_pow_one_of_le hThousandLeQ2) (le_pow_one_of_le (by omega)))) (pow_le_pow_mul_of_le_pow 2 hσ')))
        (mul_le_scaled_pow_add (le_mul_pow_zero_of_le le_rfl) le_rfl)) (by omega))

private lemma shifted_base_eq_one_or_base (hc : cd.Injective) (baseSelection sh u) :
    selectedShiftedBase e cd baseSelection sh u = 1 ∨ ∃ k x, selectedShiftedBase e cd baseSelection sh u = 𝓜.base k x := by
  unfold selectedShiftedBase
  by_cases h : ∃ k, baseSelection = cd k
  · obtain ⟨k, hk⟩ := h
    exact .inr ⟨k, _, (Fintype.prod_eq_single k fun k' hk' =>
      if_neg fun h' => hk' (hc (h'.symm.trans hk))).trans (if_pos hk)⟩
  · exact .inl (prod_eq_one fun k _ => if_neg fun h' => h ⟨k, h'⟩)

private lemma block_sum_support_range {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, VarsInRange lo hi (𝓜.base k x))
    (baseVar3 : StateSequenceIndex → ShiftedBaseIndex codeLength l a n → F)
    (fieldVar : OperatorSequenceIndex → Fin n → F) (w : OperatorSequenceIndex → LatticeExpression l) : VarsInRange lo hi (consistentBlockSum e cd baseVar3 fieldVar w) := by
  have hs : ∀ baseSelection sh u, VarsInRange lo hi (selectedShiftedBase e cd baseSelection sh u) := fun baseSelection sh u => by
    rcases shifted_base_eq_one_or_base e cd hc baseSelection sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [IsSign.one2.varsInRange, h k x]
  unfold consistentBlockSum
  exact VarsInRange.sum2 fun u _ => (IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun j _ => hs _ _ _)

private lemma block_sum_norm_le {D bitWidth : ℕ} (hc : cd.Injective) (h : ∀ k x, norm2 D (𝓜.base k x) ≤ 2 ^ bitWidth)
    (baseVar3 : StateSequenceIndex → ShiftedBaseIndex codeLength l a n → F) (fieldVar : OperatorSequenceIndex → Fin n → F) (w : OperatorSequenceIndex → LatticeExpression l) :
    norm2 D (consistentBlockSum e cd baseVar3 fieldVar w) ≤ 2 ^ (card StateSequenceIndex * (a * 2 ^ l + bitWidth)) := by
  have hs : ∀ baseSelection sh u, norm2 D (selectedShiftedBase e cd baseSelection sh u) ≤ 2 ^ bitWidth := fun baseSelection sh u => by
    rcases shifted_base_eq_one_or_base e cd hc baseSelection sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [by rw [norm_one3]; exact one_le_pow₀ one_le_two, h k x]
  unfold consistentBlockSum
  refine (norm_sum_le2 _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ (card StateSequenceIndex * bitWidth)) fun u _ => ?_).trans ?_)
  · refine norm_mul_le2.trans ((mul_le_of_le_one_left (normOf_nonneg _ _) (norm_indicator_le_one _)).trans ?_)
    refine (norm_prod_le _ _).trans
      ((prod_le_prod₀ (fun j _ => normOf_nonneg _ _) fun j _ => hs _ _ _).trans ?_)
    rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · rw [card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    ring

private lemma block_sum_zero_eq_one (h0 : ∀ k, cd k ≠ 0) :
    consistentBlockSum e cd (0 : StateSequenceIndex → ShiftedBaseIndex codeLength l a n → F) (0 : OperatorSequenceIndex → Fin n → F) 0 = 1 := by
  rw [consistentBlockSum, Fintype.sum_eq_single 0 fun u hu => by
    rw [bool_indicator_of_false, zero_mul]; exact fun h => hu (funext fun j => h (some (.inl j)) none rfl),
    bool_indicator_of_true, one_mul]
  · exact prod_eq_one fun j _ => prod_eq_one fun k _ => if_neg fun h => h0 k h.symm
  · intro j j' _
    rcases j with _ | (_ | _) <;> rcases j' with _ | (_ | _) <;> rfl

variable (J M γ : ℕ)
abbrev DyadicBlock := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev DyadicOutputIndex := Σ p : DyadicBlock J M, Fin (2 ^ p.1.1 * 1)
abbrev TaggedExpansionIndex (codeLength l a : ℕ) := DyadicBlock J M × Bool × Fin (2 ^ J * γ + 1) × ShiftedBaseIndex codeLength l a J
end
noncomputable section
variable {l a codeLength : ℕ} {𝓜 : BaseFamily l} (e : ∀ k, 𝓜.RelationInput k ↪ Fin (a + 1)) (cd : 𝓜.squareCoords → Fin codeLength → F)
  (J M γ : ℕ)
def dyadicBlockProduct (x : TaggedExpansionIndex J M γ codeLength l (a + 1) ⊕ DyadicOutputIndex J M × BinaryVector l → F) : LaurentPoly :=
  ∏ p : DyadicBlock J M, consistentBlockSum e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_dyadic_block_sizes (h : J ≤ M) (t : ℕ) : ∑ p : DyadicBlock J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  rw [Fintype.sum_sigma]
  have hj : ∀ j : Fin (J + 1), 2 ^ (M - j) * (2 ^ (j : ℕ) * t) = 2 ^ M * t := fun j => by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hj]
  ring
lemma dyadic_output_card (h : J ≤ M) : card (DyadicOutputIndex J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_dyadic_block_sizes h 1, mul_one]
lemma dyadic_input_card_le (h : J ≤ M) :
    card (TaggedExpansionIndex J M γ codeLength l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (codeLength + a * (l + J)) := by
  have hP : card (DyadicBlock J M) ≤ (J + 1) * 2 ^ M :=
    (Fintype.card_le_of_injective (fun p => (⟨p, ⟨0, by positivity⟩⟩ : DyadicOutputIndex J M))
      fun p p' e => congrArg Sigma.fst e).trans (dyadic_output_card h).le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum]
  exact (Nat.mul_le_mul_right _ hP).trans (le_of_eq (by ring))
lemma dyadic_product_zero_eq_one (h0 : ∀ k, cd k ≠ 0) : dyadicBlockProduct e cd J M γ 0 = 1 := by
  unfold dyadicBlockProduct
  exact prod_eq_one fun p _ => block_sum_zero_eq_one e cd h0
theorem dyadic_product_cost_bound [Val] {s q : ℕ} (h : ∀ k, hasCubeInputSize s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ)
    (h1 : 2 ^ J * γ ≤ 2 ^ l) (h2 : card 𝓜.squareCoords + codeLength ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q)
    (h5 : J ≤ l) (h6 : 2 ^ l ≤ s) :
    hasSizeBound ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (dyadicBlockProduct e cd J M γ) := by
  refine (hasSizeBound.prod_sum_size fun p : DyadicBlock J M => block_sum_cost_bound e cd (N := 2 ^ p.1.1 * γ) (σ := l + q) h _ _ _ (by simp)
    (by simp only [Fintype.card_fin, mul_one]; exact Nat.le_mul_of_pos_right _ hγ)
    (Nat.mul_pos (Nat.two_pow_pos _) hγ) ?_ (by nlinarith) h2 (by omega) (by omega) h4
    (h5.trans Nat.lt_two_pow_self.le) h6).mono ?_ fun x => rfl
  · have hp : 2 ^ p.1.1 * γ ≤ 2 ^ l :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2))).trans h1
    rw [pow_add]
    exact Nat.mul_le_mul hp (by have := Nat.lt_two_pow_self (n := q); omega)
  · apply le_of_eq
    simp only [mul_assoc]
    rw [sum_dyadic_block_sizes hM]
    ring
theorem dyadic_product_norm_and_support {D bitWidth lo hi : ℕ} (hc : cd.Injective)
    (h : ∀ k x, norm2 D (𝓜.base k x) ≤ 2 ^ bitWidth ∧ VarsInRange lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) :
    norm2 D (dyadicBlockProduct e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + bitWidth)) ∧
      VarsInRange lo hi (dyadicBlockProduct e cd J M γ x) := by
  unfold dyadicBlockProduct
  refine ⟨(norm_prod_le _ _).trans ?_, VarsInRange.abelianProd fun p _ => block_sum_support_range e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => normOf_nonneg _ _)
    fun p _ => block_sum_norm_le e cd hc (fun k x => (h k x).1) _ _ _).trans ?_
  rw [prod_pow_eq_pow_sum]
  apply le_of_eq
  congr 1
  simp only [Fintype.card_fin, mul_assoc]
  rw [sum_dyadic_block_sizes hM]
  ring

end
end AuxiliaryTheory.SignedSumProduct
