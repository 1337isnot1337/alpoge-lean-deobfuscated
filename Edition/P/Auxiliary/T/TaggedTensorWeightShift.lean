/- Reading edition
Combines matching upper and lower bounds to show that tagging a nonzero tensor adds a
logarithmic weight at selected entries when its Boolean labels agree on the support.
-/

module

public import P.Auxiliary.W.WeightedTypeFunctionalCalculus
import P.Auxiliary.W.WeightedValuationBoundsByAmplification

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]

set_option linter.unusedSectionVars false

theorem ite_eq_of_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem of_ite_zero_ne_zero {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def taggedTensor (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then diagonalIndicator S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def totalMultiplicity {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem card_selected_eq_true_count {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(totalMultiplicity b a) = left_independent_input_proof b a true := by
  unfold totalMultiplicity left_independent_input_proof
  congr

private theorem exists_encode_finset_prod (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem tensor_pow_tagged_eq (z : ∀ v, Fin n → X v × M) :
    scale2 n (taggedTensor b o S m₀ T) z = scale2 n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ totalMultiplicity (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ totalMultiplicity (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [scale2, taggedTensor, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, diagonalIndicator, ite_eq_left fun u hu v hWitness => h.1 u hu v hWitness i (by simp [totalMultiplicity, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [totalMultiplicity, hi])]
  · by_contra hNonzero
    have h1 := fun i => prod_ne_zero_iff.1 hNonzero i (mem_univ i)
    refine h ⟨fun u hu v hWitness i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [totalMultiplicity] using hi), diagonalIndicator] at h2
      exact of_ite_zero_ne_zero h2 u hu v hWitness
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [totalMultiplicity] using hi)] at h2
      exact of_ite_zero_ne_zero h2 v

private theorem selected_eq_of_tensor_pow_ne_zero (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : scale2 n T x ≠ 0) (v : V) : totalMultiplicity (b v) (x v) = totalMultiplicity (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem sum_weights_add_selected (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(totalMultiplicity (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ hWitness => by simp [hWitness]) (by simp)]
  simp [totalMultiplicity, ← sum_filter]

theorem tagged_tensor_ne_zero (h0 : T ≠ 0) : taggedTensor b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [taggedTensor, diagonalIndicator] using hx⟩

private theorem log_card_fin_fun (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem tagged_value_le_shifted (φ : WeightedValuationBounds V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.weightedValue (taggedTensor b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.weightedValue T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.weighted_value_le (tagged_tensor_ne_zero h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := counts_eq_of_slice_ne_zero hz
  set τ : ∀ v, X v → ℕ := fun v => left_independent_input_proof Prod.fst (z v)
  set n₁ := #(totalMultiplicity (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, hRep2⟩ := exists_encode_finset_prod m₀ n n₁
  have hFiberAtX (x : ∀ v, Fin n → X v × M) (hx : ∀ v, left_independent_input_proof (fun a => a) (x v) = σ v) :
      coordinateSubmodule (fun _ a => a) T n τ (fun v i => (x v i).1) = scale2 n T fun v i => (x v i).1 :=
    slice_eq_pow_of_counts_eq _ _ fun v => count_eq_of_identity_count_eq Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : coordinateSubmodule (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := pow_ne_zero_of_slice_ne_zero hz
    rw [tensor_pow_tagged_eq] at h1
    exact hFiberAtX z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : coordinateSubmodule (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : IntRestricts (coordinateSubmodule (fun _ a => a) (taggedTensor b o S m₀ T) n σ)
      (tensor2 (coordinateSubmodule (fun _ a => a) T n τ) (diagonalIndicator (A := Fin n₁ → M) S)) := by
    refine int_restricts_of_masked_pullback (fun v a => (fun i => (a i).1, enc (totalMultiplicity (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => left_independent_input_proof (fun a => a) a = σ v ∧ ∀ i ∉ totalMultiplicity (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [slice_eq_pow_of_counts_eq _ _ fun v => (hx v).1, tensor_pow_tagged_eq, tensor2, hFiberAtX x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNonzero => ?_)
      have hm := selected_eq_of_tensor_pow_ne_zero hb hNonzero
      have hcard : #(totalMultiplicity (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, card_selected_eq_true_count, card_selected_eq_true_count]
        exact congrFun (count_eq_of_identity_count_eq (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [diagonalIndicator, hm, (hRep2 _ hcard).1]
      exact ite_eq_of_iff (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra hNonzero
      have h1 := pow_ne_zero_of_slice_ne_zero hNonzero
      rw [tensor_pow_tagged_eq] at h1
      exact hx fun v => ⟨counts_eq_of_slice_ne_zero hNonzero v, selected_eq_of_tensor_pow_ne_zero hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.val_typeClass_add_le (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', log_card_fin_fun] at h1
  rw [frequency_weight_eq_sum _ (counts_eq_of_slice_ne_zero hτ), sum_weights_add_selected] at h2
  rw [frequency_weight_eq_sum _ hσ]
  linarith

private theorem shifted_value_le_tagged (φ : WeightedValuationBounds V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.weightedValue T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.weightedValue (taggedTensor b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.weighted_value_le h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := counts_eq_of_slice_ne_zero hz
  set n₁ := #(totalMultiplicity (b o) (z o)) with hn₁
  obtain ⟨_, dec, hRep2⟩ := exists_encode_finset_prod m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.masked_pullback_le_weighted_value (T := taggedTensor b o S m₀ T) (wt := fun v a => wt v a.1) (w := frequencyWeight wt τ)
    (R := tensor2 (coordinateSubmodule (fun _ a => a) T n τ) (diagonalIndicator (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (totalMultiplicity (b v) a.1) a.2 i)) (fun v a => left_independent_input_proof (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [tensor2, slice_eq_zero_of_counts_ne _ T hx, zero_mul])
    (fun x hx => (frequency_weight_eq_sum wt hx).le) (tensor_ne_zero hp (diagonal_ne_zero S))
  · rw [log_card_fin_fun] at h1
    rw [frequency_weight_eq_sum _ hτ, sum_weights_add_selected, ← frequency_weight_eq_sum wt hτ]
    linarith
  · rw [tensor2, slice_eq_pow_of_counts_eq _ T hx, tensor_pow_tagged_eq]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNonzero => ?_)
    have hm := selected_eq_of_tensor_pow_ne_zero hb hNonzero
    have hcard : #(totalMultiplicity (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [card_selected_eq_true_count, card_selected_eq_true_count, count_eq_of_identity_count_eq (b o) ((hx o).trans (hτ o).symm)]
    simp only [diagonalIndicator, hm, (hRep2 _ hcard).2.1]
    exact ite_eq_of_iff (and_iff_left fun v => (hRep2 _ hcard).2.2 _).symm

theorem tagged_value_eq_shifted (φ : WeightedValuationBounds V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.weightedValue (taggedTensor b o S m₀ T) (fun v a => wt v a.1) =
      φ.weightedValue T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (tagged_value_le_shifted φ h0 hb wt) (shifted_value_le_tagged φ h0 hb wt)

end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
