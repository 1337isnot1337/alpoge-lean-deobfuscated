/- Reading edition
Collects inequalities for a weighted tensor valuation, covering truncation to minimal
degree, slice-by-slice comparison, scalar powers lowering value by k, constant weight
shifts, label replication adding a logarithmic term, and integer transforms.
-/

module

public import P.Auxiliary.L.LabeledTensorValueTransferPart2
import P.Auxiliary.W.WeightedValueSliceBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
open PartitionTensorValues
variable {V : Type} [Fintype V] [DecidableEq V] (φ : WeightedValuationBounds V)

section Fibres2
variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem weightedValue_min_degree_le {S T : (∀ v, X v) → ℚ} (d : ∀ v, X v → ℕ) (e : ℕ)
    (hT : ∀ x, T x ≠ 0 → e ≤ ∑ v, d v (x v))
    (hS : ∀ x, S x = if ∑ v, d v (x v) = e then T x else 0) (h0 : S ≠ 0) (wt : ∀ v, X v → ℝ) :
    φ.weightedValue S wt ≤ φ.weightedValue T wt := by
  classical
  refine φ.weighted_le_of_poly_map (A := fun v a b => if a = b then Polynomial.X ^ d v a else 0) (e := e)
    (degeneration_iff_factorization.2 fun x => ?_) h0 fun x z _ hA => ?_
  · rw [hS, polynomialLocalApply, sum_eq_single x (fun z _ hz => ?_) (by simp)]
    · by_cases hx : T x = 0
      · exact ⟨0, by simp [hx]⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hT x hx)
      refine ⟨Polynomial.X ^ k * Polynomial.C (T x), ?_, by cases k <;> simp [hk]⟩
      simp [Polynomial.map_pow, prod_pow_eq_pow_sum, hk, pow_add, mul_assoc]
    obtain ⟨v, hValuesNe⟩ := Function.ne_iff.1 hz
    rw [prod_eq_zero (mem_univ v) (by simp [Ne.symm hValuesNe]), zero_mul]
  · obtain rfl : x = z := funext fun v => of_not_not fun h => hA v (by simp [h])
    exact le_rfl

theorem weighted_val_le_of_slice_bounds {Λ : V → Type} [∀ v, Fintype (Λ v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (c : ∀ v, X v → Λ v) (c' : ∀ v, Y v → Λ v) (β β' : ∀ v, Λ v → ℝ)
    (h0 : S ≠ 0)
    (h : ∀ n τ, coordinateSubmodule c S n τ ≠ 0 → coordinateSubmodule c' T n τ ≠ 0 ∧
      φ.val (coordinateSubmodule c S n τ) + frequencyWeight β τ ≤ φ.val (coordinateSubmodule c' T n τ) + frequencyWeight β' τ) :
    (φ.weightedValue S fun v a => β v (c v a)) ≤ φ.weightedValue T fun v a => β' v (c' v a) := by
  refine le_of_mul_le_mul_add_log (C := φ.G * ∑ v, (Fintype.card (Λ v) : ℝ)) (n := 1) fun m _ => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.exists_typeClass_lower_bound c β h0 m
  obtain ⟨hT, hST⟩ := h m τ hτ
  have := φ.val_typeClass_add_le c' β' T m τ hT
  rw [mul_one, mul_assoc]
  linarith

theorem val_pow_smul_eq_sub {a : ℚ} (ha : a ≠ 0)
    (h : ∀ T : (∀ v, X v) → ℚ, T ≠ 0 → φ.val (a • T) = φ.val T - 1)
    {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (k : ℕ) : φ.val (a ^ k • T) = φ.val T - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, h _ (smul_ne_zero (pow_ne_zero k ha) h0), ih]
    push_cast
    ring

end Fibres2

section Local3
variable {N N' : LabeledTensor2 V} (o : V)

theorem val_add_const_weight (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) (c : ℝ) :
    N.val φ o (fun a => w a + c) = N.val φ o w + c := by
  refine le_antisymm (LabeledTensor2.val_le_add_of_weights φ o h0 fun _ => le_rfl) ?_
  have := LabeledTensor2.val_le_add_of_weights φ o h0 (w := w) (w' := fun a => w a + c) (c := -c) fun _ => by simp
  linarith

section unit
variable {o} {M : Type} [Fintype M] {S : Finset V} (ho : o ∈ S) (m₀ : M)

omit [Fintype V] [Fintype M] in
include ho in
theorem replicated_labels_injective (N : LabeledTensor2 V) :
    Function.Injective fun (p : N.U × M) (v : V) => (N.l p.1 v, if v ∈ S then p.2 else m₀) :=
  fun p q h => Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v)))
    (by simpa [ho] using congrArg Prod.snd (congrFun h o))

def replicateLabels (N : LabeledTensor2 V) : LabeledTensor2 V where
  U := N.U × M
  X := N.X × M
  c p := N.c p.1
  l p v := (N.l p.1 v, if v ∈ S then p.2 else m₀)
  inj := replicated_labels_injective ho m₀ N

theorem val_replicateLabels (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (replicateLabels ho m₀ N).val φ o (fun a => w a.1) =
    N.val φ o w + φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨u, hu⟩ := h0
  refine (LabeledTensor2.val_eq_measure (N := N.cat (fun _ => true) ho m₀) (w := fun a : N.X × M => w a.1) φ o
    (fun p => ⟨p, Or.inl rfl⟩) (fun q => ⟨q.1, rfl⟩) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    ⟨(u, m₀), hu⟩ fun _ => rfl).trans
    ((LabeledTensor2.val_cat (b := fun _ => true) φ ho m₀ (fun _ _ => rfl) ⟨u, hu⟩ w).trans ?_)
  simpa using val_add_const_weight φ o ⟨u, hu⟩ w (φ.g S * Real.log (Fintype.card M))

end unit

open Classical in
theorem val_le_of_integer_transform (A : V → N'.X → N.X → ℤ) (k : N'.U → N.U → ℤ)
    (hA : ∀ u x, ∏ v, A v (x v) (N.l u v) = ∑ u', if x = N'.l u' then k u' u else 0)
    (hc : ∀ u', N'.c u' = ∑ u, k u' u * N.c u) (h0 : ∃ u, N'.c u ≠ 0) {w' : N'.X → ℝ}
    {w : N.X → ℝ} (hw : ∀ u' u, k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  unfold LabeledTensor2.val
  refine φ.weighted_le_of_int_map A (fun x => ?_) (LabeledTensor2.to_tensor_ne_zero_of_coeff_ne_zero h0) fun x z hz hA' => ?_
  · simp only [localApply, LabeledTensor2.toTensor2, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte, ← Int.cast_prod, hA, Int.cast_sum,
      Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, hc]
  · obtain ⟨u, rfl⟩ := LabeledTensor2.exists_label_of_tensor_ne_zero hz
    have hp : ∏ v, A v (x v) (N.l u v) ≠ 0 := prod_ne_zero_iff.2 fun v _ => hA' v
    rw [hA u x] at hp
    obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero hp
    obtain rfl : x = N'.l u' := of_not_not fun hx => by simp [hx] at hu'
    simpa using hw u' u (by simpa using hu')

end Local3
end AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
