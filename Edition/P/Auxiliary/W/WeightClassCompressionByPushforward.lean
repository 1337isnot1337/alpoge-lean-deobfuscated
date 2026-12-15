/- Reading edition
Uses a masked pushforward injective on active rows to preserve pair-consistency products,
and compresses inputs of a given dyadic weight class into fewer rows at bounded cost.
-/

module

public import P.Auxiliary.R.RoutingSizeArithmeticAndConstruction
public import P.Auxiliary.D.DyadicWeightClassThresholds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.PairCode
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

abbrev ComplexSubfield (CodeBit Kv : Type) := (Bool ⊕ CodeBit) ⊕ Kv
abbrev act2 {CodeBit Kv : Type} : ComplexSubfield CodeBit Kv := .inl (.inl true)

section
variable {J P V CodeBit Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma scatter_apply_active (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) :
    maskedPushforward S ν v (ν i) = v i := by
  rw [maskedPushforward, Fintype.sum_eq_single i fun j hj => by
    rw [bool_indicator_of_false fun e => hj (h e.1 hi e.2), zero_mul]]
  simp [hi]

lemma scatter_eq_zero_of_unhit {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : maskedPushforward S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [bool_indicator_of_false fun e => h ⟨j, e⟩, zero_mul]

lemma pairConsistency_eq_one_of_inactive {x : P × ComplexSubfield CodeBit Kv → F} (h : ∀ i, x (i, act2) ≠ 1) : pairConsistencyIndicator x = 1 :=
  bool_indicator_of_true ⟨fun i hi => absurd hi (h i), fun i _ m => absurd m.1 (h i)⟩

lemma pairConsistency_scatter (x : J × ComplexSubfield CodeBit Kv → F) (hS : ∀ i, S i = x (i, act2))
    (h : Set.InjOn ν {i | S i = 1}) :
    pairConsistencyIndicator (fun p : P × ComplexSubfield CodeBit Kv => maskedPushforward S ν (fun i => x (i, p.2)) p.1) = pairConsistencyIndicator x := by
  rw [pair_indicator_eq_prod_of_embedding (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p hp => by_contra fun n =>
    zero_ne_one ((scatter_eq_zero_of_unhit (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans
      hp)) fun _ i hi => ?_, Fintype.prod_unique]
  have e := scatter_apply_active h ((hS _).trans hi)
  exact ⟨fun _ => e _, fun _ => e _, fun _ _ _ => rfl, fun j hj =>
    ⟨h ((hS _).trans hi) ((hS _).trans hj), forall_congr' fun _ => by
      dsimp only; rw [e, scatter_apply_active h ((hS _).trans hj)]⟩⟩

lemma prod_scatter_eq [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F)
    (Φ : (V → F) → LaurentPoly) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => maskedPushforward S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h)
    (fun _ _ => mem_univ _) (fun p _ hp => ?_) fun i hi => ?_).symm
  · rw [← h0]; congr 1; funext c
    exact scatter_eq_zero_of_unhit (fun ⟨i, a, b⟩ => hp ⟨i, by simpa using a, b⟩) _
  · congr 1; funext c; exact (scatter_apply_active h (by simpa using hi) (Y · c)).symm
end

lemma exists_weight_class_compression : ∃ c, ∀ (a j k κ : ℕ) (J CodeBit Kv : Type) [Fintype J] [Fintype CodeBit] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × ComplexSubfield CodeBit Kv → F) → J₁ × ComplexSubfield CodeBit Kv → F),
      card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, InThresholdInterval a κ (wt fun i => x (i, act2)) → pairConsistencyIndicator (Y x) = pairConsistencyIndicator x) ∧
      hasGraphSizeBound (c * (j + 1) ^ 2 * 2 ^ j * a * (card CodeBit + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => indicator2 (InThresholdInterval a κ (wt fun i => x (i, act2)))) (Y x) := by
  obtain ⟨c, hc⟩ := localPairing
  refine ⟨60 * c + 300, fun a j k κ J CodeBit Kv _ _ _ hJSpec ha a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  have hJ' : card J ≤ 2 ^ i * (2 ^ κ * a) := hJSpec.trans_eq (by rw [pow_add]; ring)
  obtain ⟨J₁, _, ν, c1, c2, hJOneSpec⟩ := hc J (ComplexSubfield CodeBit Kv) i (2 ^ κ * a) (κ + k) hJ'
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ ha)
  refine ⟨J₁, inferInstance, fun x => if InThresholdInterval a κ (wt fun i => x (i, act2)) then
      fun q => maskedPushforward (fun i => x (i, act2)) (ν fun i => x (i, act2)) (fun i => x (i, q.2)) q.1
    else 0, ?_, fun x hx => ?_, ?_⟩
  · exact c1.trans (by rw [← mul_assoc]; gcongr <;> omega)
  · simp only [hx, ↓reduceIte]; exact pairConsistency_scatter x (fun _ => rfl) (c2 _ hx.le)
  unfold hasGraphSizeBound
  refine hasSizeBound.mono (hasSizeBound.mul (auxSpace_weightClass_indicator (act := fun z i => z (.inl (i, act2)))
    (o := fun z => z (.inr (.inl ()))) (fun _ => DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) hJSpec ha hκ)
    (circuit_ite (DependsOnOneCoord.coord3 (.inr (.inl ())))
    (reindex_vars hJOneSpec (Sum.elim (fun j => .inl (j, act2)) fun q => Sum.elim (fun j => .inl (j, q.2))
      (fun p => .inr (.inr (p, q.2))) q.1))
    (circuit_indicator_eq (f := fun z q => z (.inr (.inr q))) (g := fun _ _ => 0) (fun _ => DependsOnOneCoord.coord3 _)
      fun _ => (DependsOnOneCoord.coord3 (.inr (.inl ()))).map fun _ => 0))) ?_ fun z => ?_
  · have e1 : card J₁ ≤ c * (κ + i + 1) * (2 ^ i * (2 ^ κ * a)) :=
      c1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega))
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have e2 : 0 < 2 ^ i * (2 ^ κ * a) := by positivity
    have hM : κ + i + k + 1 + (card CodeBit + card Kv) ≤ (κ + i + 1) * (card CodeBit + card Kv + k + 1) := by
      nlinarith [Nat.zero_le ((κ + i) * (card CodeBit + card Kv + k))]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    calc _ ≤ (60 * c + 300) * ((κ + i + 1) * ((2 ^ i * (2 ^ κ * a)) *
          ((κ + i + 1) * (card CodeBit + card Kv + k + 1)))) := ?_
      _ = _ := by ring
    generalize 2 ^ i * (2 ^ κ * a) = N at hJ' e1 e2 ⊢
    generalize (κ + i + 1) * (card CodeBit + card Kv + k + 1) = M at hM ⊢
    calc _ ≤ 50 * (2 * N) * (2 * M) + (10 * (c * (κ + i + 1) * N * (3 * M)) +
          10 * (c * (κ + i + 1) * N * (3 * M))) := by gcongr <;> omega
      _ ≤ _ := by nlinarith [Nat.le_mul_of_pos_left (N * M) (show 0 < κ + i + 1 by omega),
        Nat.zero_le (N * M)]
  · have key : ∀ g h : Unit ⊕ J₁ × ComplexSubfield CodeBit Kv → F,
        g = h ↔ g (.inl ()) = h (.inl ()) ∧ ∀ q, g (.inr q) = h (.inr q) :=
      fun _ _ => ⟨fun e => e ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨a, b⟩ => funext fun t => by
        rcases t with _ | q; exacts [a, b q]⟩
    simp only [ite_indicator_eq, indicator_mul, key, Sum.elim_inl, Sum.elim_inr]
    refine bool_indicator_congr ?_
    by_cases hC : InThresholdInterval a κ (wt fun i => z (.inl (i, act2))) <;>
      by_cases ho : z (.inr (.inl ())) = 1 <;>
      simp [hC, ho, InThresholdInterval.le, maskedPushforward, funext_iff, Prod.forall]

end
end AuxiliaryTheory.SignedSumProduct.PairCode
