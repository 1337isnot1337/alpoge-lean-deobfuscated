/- Reading edition
Closes HasDecodeBudget under ℕ-sums < 2^(w+1) by binary encoding. For 2 ≤ z, gives
linear IsCheapDecodable budgets for CardLePow-bounded filtered counts and coord reads.
-/

module

public import P.Auxiliary.B.BudgetedDecodableFunctions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma HasDecodeBudget.sum_of_bounded (h : HasDecodeBudget M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    HasDecodeBudget (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, d, hI, hν, hμ⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => binaryDecode _ (∑ j, f j (ν ω) fun b => ω (r j b)), binaryEncode, by simp,
    fun ω => (binaryEncode_binaryDecode (hw _ _)).symm, ?_⟩
  have hSumIndexAux := indicator_forall fun j : ι => circuit_comp_coords (K := B ⊕ I ⊕ Fin (w + 1))
    (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k =>
      x (k.elim (fun b => .inl (.inl (.inl (r j b)))) fun k => k.map Sum.inr (j, ·)))
    (fun _ => DependsOnOneCoord.coord3 _)
    fun u => indicator2 (binaryEncode (fun i => u (.inr (.inr i))) = f j (d fun i => u (.inr (.inl i))) fun b => u (.inl b))
  have k := hasGraphSizeBound.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (reindex_vars hμ (Sum.map Sum.inl id))
    (circuit_substitute_encoded (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) fun b => x (.inl (.inl (r j b))))
      (p := fun x v => binaryEncode (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _) hSumIndexAux
      (circuit_sum_encodings (fun _ _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _))
  refine hasSizeBound_of_pointwise_eq (of_size_le k ?_) fun x => bool_indicator_congr ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    have h0 : 0 < 2 ^ card B := by positivity
    simp only [Fintype.card_sum, Fintype.card_fin, pow_add 2 (card B), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have hM : M ≤ 2 ^ card B * M := Nat.le_mul_of_pos_left _ h0
    have h5 : 2 ^ card B * (2 ^ card I * t) ≤ 2 ^ card B * M * t := by rw [mul_assoc]; gcongr
    generalize 2 ^ card B * (2 ^ card I * t) = u at *
    generalize 2 ^ card B * M = M' at *
    have h3 : t ≤ M' * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M' ≤ M' * t := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc (400 * _)]
    generalize M' * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact ⟨fun h => h ▸ binaryEncode_binaryDecode (hw _ _), eq_binaryDecode_of_encode_eq⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : ValueContext (Fin z) z}

lemma IsCheapDecodable.card_filter2 (h : IsCheapDecodable Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : CardLePow z c' ι) :
    IsCheapDecodable Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  simp only [card_filter]
  have h0 : 0 < z ^ c' := pow_mono_exponent (c := 0) zero_le
  have k : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ 2 * z ^ c' := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  have k' : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ z ^ (2 + c') := k.trans (mul_le_pow_add (self_le_pow_self 2) le_rfl)
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz.out _
  refine (HasDecodeBudget.sum_of_bounded h r (fun j n t => if p j n t then 1 else 0) (Nat.log 2 (z ^ c')) fun n b => ?_).mono
    (k'.trans (pow_mono_exponent (by omega))) ?_
  · rw [← card_filter]
    exact ((card_le_univ _).trans hι).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  · exact (add_le_budget le_rfl ((mul_le_pow_add (mul_le_pow_add (mul_le_pow_add (self_le_pow_self 400) (add_le_pow_add_succ hι (pow_mono_exponent (c := 0) le_rfl))) (mul_le_pow_add hB le_rfl)) k').trans
      pow_le_budget)).trans (budget_mono (by omega))

lemma IsCheapDecodable.coords2 (r : B → R) : IsCheapDecodable Γ (card B * 414 + 412) fun ω b => ω (r b) := IsCheapDecodable.pi_family fun b => IsCheapDecodable.eval_coord (r b)

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
