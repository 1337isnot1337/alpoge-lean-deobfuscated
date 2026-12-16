/- Reading edition
Expands fixedMultiplicityTensor into word products and sums all words to
oppositeSideDelta when L 0 + L 1 + L 2 = oppositeSideDelta Q. For μ ≤ τ 0, factors
out the first μ zero positions, leaving a remainder independent of those coordinates.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion.WordProducts
variable {k : ℕ} {Q : Type} (L : Fin 3 → (CellSide → Q) → ℚ)

def wordProduct (w : Fin k → Fin 3) (z : CellSide → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

theorem tensor_sum_eq_sum_words (τ : Fin 3 → ℕ) :
    fixedMultiplicityTensor L k τ = ∑ w : Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then wordProduct L w else 0 := by
  funext z
  rw [Finset.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

theorem tensor_power_eq_sum_words [DecidableEq Q] (h : L 0 + L 1 + L 2 = oppositeSideDelta Q) :
    oppositeSideDelta (Fin k → Q) = ∑ w : Fin k → Fin 3, wordProduct L w := by
  funext z
  have hsum : ∀ y, ∑ c, L c y = oppositeSideDelta Q y := fun y => by rw [Fin.sum_univ_three, ← h]; rfl
  simp only [Finset.sum_apply, wordProduct]
  rw [← Fintype.prod_sum fun (i : Fin k) c => L c fun l => z l i]
  simp only [hsum, oppositeSideDelta, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun H i d => congrFun (H d) i, fun H d => funext fun i => H i d⟩

theorem sum_abs_word_eq_prod [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(wordProduct L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum fun i z => |(L (w i) z : ℝ)|]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [wordProduct, Rat.cast_prod, abs_prod]
  rfl

def IsInitialZeroSet (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem exists_initial_zero_set (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) : ∃ M, #M = μ ∧ IsInitialZeroSet w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [IsInitialZeroSet]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, hlt⟩ := ih (by omega)
    have hNonempty : (({i | w i = 0} : Finset (Fin k)) \ M).Nonempty := sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨a, ha, hMin⟩ := exists_min_image _ id hNonempty
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, id, and_imp] at ha hMin
    refine ⟨insert a M, by rw [card_insert_of_notMem ha.2, hM], forall_mem_insert .. |>.2 ⟨ha.1, h0⟩, ?_⟩
    intro i hi hw
    rw [mem_insert, not_or] at hi
    exact forall_mem_insert .. |>.2 ⟨lt_of_le_of_ne (hMin i hw hi.2) (Ne.symm hi.1), hlt i hi.2 hw⟩

theorem IsInitialZeroSet.eq_of_card_eq {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : IsInitialZeroSet w M) (h' : IsInitialZeroSet w M')
    (hc : #M = #M') : M = M' := by
  by_contra hNonzero
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs : M ⊆ M' => hNonzero (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs : M' ⊆ M => hNonzero (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem tensor_sum_eq_sum_initial_zero_sets (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    fixedMultiplicityTensor L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * restrictedMultiplicityTensor L k τ M z := by
  simp only [restrictedMultiplicityTensor, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · obtain ⟨M, hM, hf⟩ := exists_initial_zero_set w (hμ.trans_eq (hw 0).symm)
    rw [sum_eq_single_of_mem M (mem_powersetCard_univ.2 hM), ite_eq_left ⟨hw, hf⟩, ← prod_mul_prod_compl M]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hf.1 i hi])
    · intro M' hM' hNe
      rw [ite_eq_right fun H => hNe (IsInitialZeroSet.eq_of_card_eq H.2 hf ((mem_powersetCard_univ.1 hM').trans hM.symm)),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [ite_eq_right fun H => hw H.1, mul_zero]).symm

theorem remaining_factor_congr (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CellSide → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : restrictedMultiplicityTensor L k τ M z = restrictedMultiplicityTensor L k τ M z' := by
  refine sum_congr rfl fun w _ => if_congr Iff.rfl (prod_congr rfl fun i hi => ?_) rfl
  rw [funext fun l => h l i (mem_compl.1 hi)]

end TensorWordExpansion.WordProducts

end AuxiliaryTheory
