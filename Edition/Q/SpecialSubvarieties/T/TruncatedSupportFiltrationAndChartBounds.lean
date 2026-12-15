/- Reading edition
Defines the filtration by polynomials supported on low Witt levels. Verifies that one-unit
and chart Witt vectors satisfy degree bounds under several filtrations, yielding weighted
degree and order bounds after the matrix action.
-/

module
public import Q.SpecialSubvarieties.W.WittEvaluationNaturality
public import Q.SpecialSubvarieties.S.ShiftedTeichmullerVanishing

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace PolySpaces
def truncatedSupportFiltration (k : Type*) [Field k] (n m : ℕ) : Filtration2 (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem mem_truncatedSupportFiltration_iff {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (truncatedSupportFiltration k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl
theorem truncatedSupportFiltration_mono (m : ℕ) : Monotone (truncatedSupportFiltration k n m).F := by
  exact fun _ _ _ => le_rfl
theorem algebraMap_mem_truncatedSupport (m : ℕ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (truncatedSupportFiltration k n m).F 0 := by
  exact mem_truncatedSupportFiltration_iff.2 (Subalgebra.algebraMap_mem _ c)
theorem X_mem_truncatedSupport {m : ℕ} {v : V n} (hWitness : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (truncatedSupportFiltration k n m).F x := by
  exact mem_truncatedSupportFiltration_iff.2 (X_mem_supported.2 hWitness)
theorem coeffFactor_support_bound (m : ℕ) (i : Fin n) :
    HasWittDegreeBound (truncatedSupportFiltration k n m) 0 m (oneUnitWitt p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  rw [mem_truncatedSupportFiltration_iff]
  simp only [oneUnitWitt, WittVector.coeff_mk]
  split_ifs
  exacts [Subalgebra.one_mem _, X_mem_supported.2 hj]
private theorem chart_bound_of_base_variable_mem {Φ : Filtration2 (MvPolynomial (V n) k)} {γ : ℤ} {m : ℕ} (e : Fin n → ℕ)
    (i0 i : Fin n) (h0 : (X (i, 0) : MvPolynomial (V n) k) ∈ Φ.F γ)
    (h1 : ∀ i, HasWittDegreeBound Φ 0 m (oneUnitWitt p fun j => (X (i, j) : MvPolynomial (V n) k))) :
    HasWittDegreeBound Φ γ m (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h := (HasWittDegreeBound.teichmuller2 (p := p) (m := m) h0).mul ((h1 i0).pow (e i))
  unfold chart2
  split_ifs
  · simpa using h
  · simpa using h.mul (h1 i)
theorem chart_support_bound (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    HasWittDegreeBound (truncatedSupportFiltration k n m) 0 m (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  exact chart_bound_of_base_variable_mem e i0 i (X_mem_truncatedSupport (Nat.zero_le m) 0) (coeffFactor_support_bound m)
end PolySpaces

open PolySpaces in
theorem arithmeticAction_eval_supported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (act2 B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, HasWittDegreeBound (truncatedSupportFiltration k n m) 0 m (z i) := fun i j hj => mem_truncatedSupportFiltration_iff.2 (hz i j hj)
  have h := Filtration2.aeval_mem_of_weight_le (truncatedSupportFiltration k n m) (truncatedSupportFiltration_mono m) (algebraMap_mem_truncatedSupport m) (fun _ : V n => (0 : ℤ))
    (fun v => (act2 B z v.1).coeff v.2) 0 P (fun v h => by
      have := HasWittDegreeBound.act2 (algebraMap_mem_truncatedSupport (n := n) m) B hz' v.1 v.2 (mem_supported.1 hP h)
      rw [mem_truncatedSupportFiltration_iff] at this ⊢
      exact this) (fun a _ => by simp [Finsupp.weight_apply])
  rw [mem_truncatedSupportFiltration_iff] at h
  exact h
theorem wittVariables_coeff_supported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (wittVariables p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk]
  exact X_mem_supported.2 hj
open PolySpaces in
theorem chart_coeff_supported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := by
  exact fun j hj => mem_truncatedSupportFiltration_iff.1 (chart_support_bound m e i0 i j hj)
namespace PolySpaces
variable {s : ℕ}

theorem arithmeticAction_eval_mem_filtration (Φ : Filtration2 (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, WittFilteredShifted Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : WeightedDegeneration (linearSlotWeight p) s P) :
    ev k (act2 B z) P ∈ Φ.F s := by
  refine Filtration2.aeval_mem_of_weight_le Φ hm hk (fun v => (linearSlotWeight p v : ℤ)) (fun v => (act2 B z v.1).coeff v.2) s P
    (fun v _ => ?_) (mem_weightFiltration_iff.1 (mem_weightFiltration_iff_degree.2 hP))
  convert WittFilteredShifted.act2 hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl using 2
  simp only [linearSlotWeight]
  push_cast
  ring
theorem algebraMap_mem_weight_filtration_zero (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (weightFiltration2 k u).F 0 := by
  rw [MvPolynomial.algebraMap_eq]
  exact C_mem_weightFiltration u c
theorem coeffFactor_chart_weight_bound (m : ℕ) (i : Fin n) :
    WittFilteredShifted (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)) 0 m
      (oneUnitWitt p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  simp only [oneUnitWitt, WittVector.coeff_mk]
  split_ifs with h
  · subst h
    simpa using (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)).one
  · convert X_mem_weightFiltration (R := k) (fun v : V n => (tailSlotWeight p v : ℤ)) (i, j) using 2
    simp [tailSlotWeight, h]
theorem chart_shifted_weight_bound (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    WittFilteredShifted (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)) 1 m
      (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := weightFiltration_monotone (R := k) (fun v : V n => (tailSlotWeight p v : ℤ))
  have h1 : WittFilteredShifted (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    HasWittDegreeBound.toR hm (HasWittDegreeBound.teichmuller2 (by
      simpa [tailSlotWeight] using X_mem_weightFiltration (R := k) (fun v : V n => (tailSlotWeight p v : ℤ)) (i, 0)))
  have h := WittFilteredShifted.mul hm h1 (WittFilteredShifted.pow hm (coeffFactor_chart_weight_bound m i0) (e i))
  unfold chart2
  split_ifs
  · simpa using h
  · simpa using WittFilteredShifted.mul hm h (coeffFactor_chart_weight_bound m i)
theorem coeffFactor_neg_slot_weight_bound (m : ℕ) (i one_le_I_two : Fin n) :
    HasWittDegreeBound (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)) 0 m
      (oneUnitWitt p fun j => (X (one_le_I_two, j) : MvPolynomial (V n) k)) := by
  intro j _
  simp only [oneUnitWitt, WittVector.coeff_mk]
  split_ifs with h
  · simpa using (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)).one
  · convert X_mem_weightFiltration (R := k) (fun v : V n => -(w0 i v : ℤ)) (one_le_I_two, j) using 2
    simp [w0, h]
theorem chart_neg_slot_weight_bound (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    HasWittDegreeBound (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)) (if i' = i then -1 else 0) m
      (chart2 p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  refine chart_bound_of_base_variable_mem e i0 i' ?_ (coeffFactor_neg_slot_weight_bound m i)
  convert X_mem_weightFiltration (R := k) (fun v : V n => -(w0 i v : ℤ)) (i', 0) using 2
  by_cases h : i' = i <;> simp [w0, h]
end PolySpaces

open PolySpaces in
theorem arithmeticAction_weighted_degree_le (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : WeightedDegeneration (linearSlotWeight p) s P) : WeightedDegeneration (linearSlotWeight p) s (ev k (act2 B (wittVariables p k)) P) := by
  refine mem_weightFiltration_iff_degree.1 (arithmeticAction_eval_mem_filtration (weightFiltration2 k fun v : V n => (linearSlotWeight p v : ℤ))
    (weightFiltration_monotone _) (algebraMap_mem_weight_filtration_zero _) B _ (fun i m j _ => ?_) hP)
  simp only [wittVariables, WittVector.coeff_mk]
  convert X_mem_weightFiltration (R := k) (fun v : V n => (linearSlotWeight p v : ℤ)) (i, j) using 2
  simp only [linearSlotWeight]
  push_cast
  ring
open PolySpaces in
theorem chart_eval_weighted_degree_le (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : WeightedDegeneration (linearSlotWeight p) s P) :
    WeightedDegeneration (tailSlotWeight p) s (ev k (act2 B (chart2 p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  exact mem_weightFiltration_iff_degree.1 (arithmeticAction_eval_mem_filtration (weightFiltration2 k fun v : V n => (tailSlotWeight p v : ℤ))
    (weightFiltration_monotone _) (algebraMap_mem_weight_filtration_zero _) B _ (fun i m => chart_shifted_weight_bound m e i0 i) hP)
open PolySpaces in
theorem chart_eval_slot_weight_ge (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : WeightedOrderAtLeast (copyWeight p i) μ (ev k (act2 B (wittVariables p k)) P)) :
    WeightedOrderAtLeast (w0 i) μ (ev k (act2 B (chart2 p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set c := chart2 p e i0 (X : V n → MvPolynomial (V n) k)
  have e1 : ev k (act2 B c) P = ev k c (ev k (act2 B (wittVariables p k)) P) := by
    rw [ev_map_eq]
    simp only [map_arithmeticAction, map_ev_wittVariables]
  have h := Filtration2.aeval_mem_of_weight_le (weightFiltration2 k fun v : V n => -(w0 i v : ℤ)) (weightFiltration_monotone _) (algebraMap_mem_weight_filtration_zero _)
    (fun v : V n => -(copyWeight p i v : ℤ)) (fun v => (c v.1).coeff v.2) (-(μ : ℤ))
    (ev k (act2 B (wittVariables p k)) P) (fun v _ => by
      convert chart_neg_slot_weight_bound (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl using 2
      by_cases hWitness : v.1 = i <;> simp [copyWeight, hWitness]) (mem_weightFiltration_iff.1 (mem_negWeightFiltration_iff_order.2 hP))
  rw [e1]
  exact mem_negWeightFiltration_iff_order.1 h
end WittAuxiliary
