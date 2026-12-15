/- Reading edition
Defines tagged tensors that duplicate coordinates over a finite set with consistency
constraints. Shows their weighted value equals the original one with tagged weights
shifted by g S times log card M.
-/

module

public import P.Auxiliary.W.WeightedValuationBoundsAPIPart2
import P.Auxiliary.W.WeightedValueSliceBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M]

set_option linter.unusedSectionVars false

theorem ite_eq_of_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

theorem of_ite_zero_ne_zero {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p :=
  (ite_ne_right_iff.1 h).1

def taggedTensor (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then diagonalIndicator S fun v => (z v).2 else
    if ∀ v, (z v).2 = m₀ then 1 else 0

private def truePositions {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) :=
  {i | b (a i)}

private theorem exists_finset_encoder_decoder (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M)
      (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  classical
  refine ⟨fun P μ j => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm j) else m₀,
    fun P ν i => if h : #P = n₁ then (if hi : i ∈ P then ν (P.equivFinOfCardEq h ⟨i, hi⟩) else m₀)
      else m₀, fun P hP => ?_⟩
  simp only [dif_pos hP, funext_iff]
  refine ⟨fun μ μ' => ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩),
    fun h j => h _ ((P.equivFinOfCardEq hP).symm j).2⟩, fun ν ν' => ⟨fun h j => ?_,
    fun h i _ => by simp [h]⟩, fun ν i hi => by simp [hi]⟩
  simpa using h _ ((P.equivFinOfCardEq hP).symm j).2

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem tensor_pow_tagged_eq (z : ∀ v, Fin n → X v × M) :
    scale2 n (taggedTensor b o S m₀ T) z = scale2 n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ truePositions (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ truePositions (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [scale2, taggedTensor, diagonalIndicator, prod_mul_distrib, truePositions, mem_filter, mem_univ, true_and]
  congr 1
  split_ifs with hc
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1
    · rw [ite_eq_left hi]; exact ite_eq_left fun u hu v hWitness => hc.1 u hu v hWitness i hi
    · rw [ite_eq_right hi]; exact ite_eq_left fun v => hc.2 v i hi
  · by_contra h
    have h' := fun i => prod_ne_zero_iff.1 h i (mem_univ i)
    refine hc ⟨fun u hu v hWitness i hi => ?_, fun v i hi => ?_⟩
    · have := h' i; rw [ite_eq_left hi] at this; exact of_ite_zero_ne_zero this u hu v hWitness
    · have := h' i; rw [ite_eq_right hi] at this; exact of_ite_zero_ne_zero this v

private theorem selected_eq_of_tensor_pow_ne_zero (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : scale2 n T x ≠ 0) (v : V) : truePositions (b v) (x v) = truePositions (b o) (x o) := by
  unfold truePositions
  exact filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem frequency_weight_shift_eq (φ : WeightedValuationBounds V) (wt : ∀ v, X v → ℝ) {τ : ∀ v, X v → ℕ}
    {x : ∀ v, Fin n → X v} (h : ∀ v, left_independent_input_proof (fun a => a) (x v) = τ v) :
    frequencyWeight (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) τ =
      frequencyWeight wt τ + #(truePositions (b o) (x o)) * (φ.g S * Real.log (Fintype.card M)) := by
  rw [frequency_weight_eq_sum _ h, frequency_weight_eq_sum _ h]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ hWitness => by simp [hWitness]) (by simp)]
  simp [truePositions, ← sum_filter]

private theorem val_ne_zero_of_ne [Nonempty M] (φ : WeightedValuationBounds V) {Y : V → Type} [∀ v, Fintype (Y v)]
    {R : (∀ v, Y v) → ℚ} (h : R ≠ 0) (k : ℕ) : φ.val (tensor2 R (diagonalIndicator (A := Fin k → M) S)) =
      φ.val R + k * (φ.g S * Real.log (Fintype.card M)) := by
  rw [φ.unit S h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; ring

private theorem tagged_count_eq_of_type_eq {A B : Type} [Fintype A] [Fintype B] (f : A → B) (c : B → Bool)
    {a a' : Fin n → A} (h : left_independent_input_proof (fun x => x) a = left_independent_input_proof (fun x => x) a') :
    #(truePositions c fun i => f (a i)) = #(truePositions c fun i => f (a' i)) := by
  have := congrFun (count_eq_of_identity_count_eq (fun x => c (f x)) h) true
  unfold left_independent_input_proof at this; unfold truePositions; convert this

theorem tagged_tensor_ne_zero (h0 : T ≠ 0) : taggedTensor b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [taggedTensor, diagonalIndicator] using hx⟩

theorem tagged_value_eq_shifted (φ : WeightedValuationBounds V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.weightedValue (taggedTensor b o S m₀ T) (fun v a => wt v a.1) =
      φ.weightedValue T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M)
        else 0 := by
  classical
  haveI : Nonempty M := ⟨m₀⟩
  refine le_antisymm (φ.weighted_value_le (tagged_tensor_ne_zero h0) fun n σ hσ => ?_)
    (φ.weighted_value_le h0 fun n τ hτ => ?_)
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hσ
    have hzt := counts_eq_of_slice_ne_zero hz
    have hx : ∀ v, left_independent_input_proof (fun a => a) (fun i => (z v i).1) = left_independent_input_proof Prod.fst (z v) := fun _ => rfl
    rw [slice_eq_pow_of_counts_eq _ _ hzt, tensor_pow_tagged_eq] at hz
    have hK : coordinateSubmodule (fun _ a => a) T n (fun v => left_independent_input_proof Prod.fst (z v)) ≠ 0 :=
      Function.ne_iff.2 ⟨_, by rw [slice_eq_pow_of_counts_eq _ _ hx]; exact left_ne_zero_of_mul hz⟩
    obtain ⟨enc, dec, hDecode⟩ := exists_finset_encoder_decoder m₀ n #(truePositions (b o) fun i => (z o i).1)
    have := φ.mono (int_restricts_of_masked_pullback (R := coordinateSubmodule (fun _ a => a) (taggedTensor b o S m₀ T) n σ)
      (T := tensor2 (coordinateSubmodule (fun _ a => a) T n fun v => left_independent_input_proof Prod.fst (z v)) (diagonalIndicator (A := Fin _ → M) S))
      (fun v a => (fun i => (a i).1, enc (truePositions (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => left_independent_input_proof (fun a => a) a = σ v ∧ ∀ i ∉ truePositions (b v) (fun i => (a i).1), (a i).2 = m₀)
      (fun y hy => ?hR) (fun y hy => ?hSizePos2)) hσ
    case hR =>
      simp only [tensor2]
      rw [slice_eq_pow_of_counts_eq _ _ fun v => (hy v).1, tensor_pow_tagged_eq,
        slice_eq_pow_of_counts_eq (fun _ a => a) T (z := fun v i => (y v i).1)
          fun v => count_eq_of_identity_count_eq Prod.fst ((hy v).1.trans (hzt v).symm)]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNotRight => ?_)
      have hm := selected_eq_of_tensor_pow_ne_zero hb hNotRight
      have hc := hDecode _ (tagged_count_eq_of_type_eq Prod.fst (b o) ((hy o).1.trans (hzt o).symm))
      unfold diagonalIndicator; beta_reduce
      refine ite_eq_of_iff ⟨fun h u hu v hWitness => ?_, fun h => ⟨fun u hu v hWitness => ?_,
        fun v i hi => (hy v).2 i (by rwa [hm v])⟩⟩
      · rw [hm u, hm v]; exact (hc.1 _ _).2 (h.1 u hu v hWitness)
      · have := h u hu v hWitness; rw [hm u, hm v] at this; exact (hc.1 _ _).1 this
    case hSizePos2 =>
      by_cases ht : ∀ v, left_independent_input_proof (fun a => a) (y v) = σ v
      · rw [slice_eq_pow_of_counts_eq _ _ ht, tensor_pow_tagged_eq]
        by_cases hNotRight : scale2 n T (fun v i => (y v i).1) = 0
        · rw [hNotRight, zero_mul]
        refine mul_eq_zero_of_right _ (ite_eq_right fun h => hy fun v => ⟨ht v, fun i hi => ?_⟩)
        exact h.2 v i (by rwa [← selected_eq_of_tensor_pow_ne_zero hb hNotRight v])
      · exact slice_eq_zero_of_counts_ne _ _ ht
    refine le_trans ?_ (φ.val_typeClass_add_le (fun _ a => a) _ T n _ hK)
    rw [val_ne_zero_of_ne φ hK] at this
    rw [frequency_weight_shift_eq φ wt hx, frequency_weight_eq_sum _ hzt, frequency_weight_eq_sum wt hx]
    linarith
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hτ
    have hzt := counts_eq_of_slice_ne_zero hz
    obtain ⟨enc, dec, hDecode⟩ := exists_finset_encoder_decoder m₀ n #(truePositions (b o) (z o))
    refine Eq.trans_le ?eq (φ.masked_pullback_le_weighted_value
      (R := tensor2 (coordinateSubmodule (fun _ a => a) T n τ) (diagonalIndicator (A := Fin #(truePositions (b o) (z o)) → M) S))
      (fun v a i => (a.1 i, dec (truePositions (b v) a.1) a.2 i)) (fun v a => left_independent_input_proof (fun a => a) a.1 = τ v)
      (fun x hx => ?hR) (fun x hx => ?hSizePos2) (fun x hx => (frequency_weight_eq_sum wt hx).le)
      (tensor_ne_zero hτ (diagonal_ne_zero S)))
    case eq => rw [frequency_weight_shift_eq φ wt hzt, val_ne_zero_of_ne φ hτ]; ring
    case hR =>
      simp only [tensor2]
      rw [slice_eq_pow_of_counts_eq _ _ hx, tensor_pow_tagged_eq]
      dsimp only
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0x => ?_)
      have hm := selected_eq_of_tensor_pow_ne_zero hb h0x
      have hc := hDecode _ (tagged_count_eq_of_type_eq (fun a => a) (b o) (Eq.trans (hx o) (hzt o).symm))
      unfold diagonalIndicator; beta_reduce
      refine ite_eq_of_iff ⟨fun h => ⟨fun u hu v hWitness i _ => by rw [hm u, hm v, h u hu v hWitness],
        fun v i hi => by rw [hm v]; exact hc.2.2 _ i hi⟩, fun h u hu v hWitness => (hc.2.1 _ _).1 ?_⟩
      intro i hi
      have := h.1 u hu v hWitness i hi
      rwa [hm u, hm v] at this
    case hSizePos2 =>
      simp only [tensor2]
      rw [slice_eq_zero_of_counts_ne _ _ hx, zero_mul]

end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
