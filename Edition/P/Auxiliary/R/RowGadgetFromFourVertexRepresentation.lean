/- Reading edition
Builds a row gadget side-factor family from a four-vertex representation by flattening
assignments over binary vectors, reindexing sums, and constructing split and two-row
operators with bounded cube complexity.
-/

module
public import P.Auxiliary.F.FourVertexSideFactorization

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

variable {D j l s : ℕ} {p : GadgetParams}

def flattenAssignment (e : Fin (2 ^ l) ≃ BinaryVector l) (a : VertexInputIndex → LatticeExpression l) :
    Fin (2 ^ l) ⊕ BlockCoordinate 4 (2 ^ l) ⊕ Bool × BlockCoordinate (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_fin_pow_eq_sum_cube (e : Fin (2 ^ l) ≃ BinaryVector l) (f : (Fin (2 ^ l) → F) → LaurentPoly) :
    ∑ θ, f θ = ∑ θ : LatticeExpression l, f fun k => θ (e k) := by
  exact ((Equiv.arrowCongr e (Equiv.refl F)).symm.sum_comp f).symm
lemma sum_block_assignments_eq_sum_lattice (e : Fin (2 ^ l) ≃ BinaryVector l) (f : (Fin 4 → BlockCoordinate (4 + 1) (2 ^ l) → F) → LaurentPoly) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → LatticeExpression l, f fun v q => u v q.1 (e q.2) := by
  exact (Equiv.sum_comp
    { toFun := fun u v q => u v q.1 (e q.2), invFun := fun u v a b => u v (a, e.symm b)
      left_inv := fun u => by ext; simp, right_inv := fun u => by ext; simp } f).symm

variable [Val]

lemma exists_split_operators (h : HasFourVertexRepresentation D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly) (G : Bool → (Fin 4 → Fin 4 → LatticeExpression l) → LaurentPoly),
      (∀ c v, IsBoundedCubeFunction D j s (A c v)) ∧ (∀ b, IsBoundedCubeFunction D j s fun a : Fin 4 × Fin 4 → LatticeExpression l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, IsSplitGadget D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, fourVertexContraction (A c) x) fun b => G b x := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ l) ≃ BinaryVector l) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨A, G, hA, hG, hAn, hGn, hu, hz, ht⟩ := h
  refine ⟨fun c v a => A c v (flattenAssignment e a), fun b x => G b fun z => x z.1 z.2.1 (e z.2.2), fun c v => ⟨?_, fun a => hAn c v _⟩,
    fun b => ⟨reindex_vars (hG b) fun z => ((z.1, z.2.1), e z.2.2), fun a => ⟨(ht fun z => a (z.1, z.2.1) (e z.2.2)).varsInRange (some b), hGn b _⟩⟩,
    fun c c' v v' y y' h1 h2 h3 => hu c c' v v' _ _ h1 h2 fun k => congrFun h3 (e k),
    fun c v y hy b q hq => funext fun w => by simpa [flattenAssignment] using hz c v _ hy b (q, e.symm w) hq, fun x => ?_⟩
  · exact congr_fun2 (reindex_vars (hA c v) (Sum.elim (fun k => (none, e k)) (Sum.elim (fun q => (some (.inl q.1), e q.2))
      fun q => (some (.inr (q.1, q.2.1)), e q.2.2)))) fun x => congrArg (A c v) (funext fun i => by rcases i with k | q | q <;> rfl)
  · convert ht (fun z => x z.1 z.2.1 (e z.2.2)) using 2
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    rename_i st
    rcases st with _ | b
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [fourVertexContraction, sum_fin_pow_eq_sum_cube e]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [sum_block_assignments_eq_sum_lattice e]
      rfl
    · rfl

def isActiveSlot (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_active_options (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, isActiveSlot hi p.2} = card (Fin (sideSharedArity hi (.inl hi))) := by
  rw [Fintype.card_fin]
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [isActiveSlot, sideSharedArity]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [isActiveSlot, sideSharedArity]

lemma exists_two_row_operators (h : HasFourVertexRepresentation D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly) (G : Bool → (Fin 4 → Fin 4 → LatticeExpression l) → LaurentPoly),
      (∀ hi v, IsBoundedCubeFunction D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, IsBoundedCubeFunction D j s fun a : Fin 4 × Fin 4 → LatticeExpression l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ isActiveSlot hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, IsSplitGadget D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (fourVertexContraction (B false) x + fourVertexContraction (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hu, hz, ht⟩ := exists_split_operators h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G,
    fun hi v => ?_, hG, fun hi v y hy q hq => ?_, fun x => ?_⟩
  · cases hi
    · exact (hA _ v).mono (by omega)
    · exact (IsBoundedCubeFunction.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · cases hi
    · exact hz _ v y hy true q (by have := q.isLt; simp [isActiveSlot] at hq; simp; omega)
    · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c : Fin 4, A c.castSucc v y ≠ 0 from hy)
      exact hz _ v y hc false q (by have := c.isLt; simp [isActiveSlot] at hq; simp; omega)
  · convert ht x using 2
    rename_i st
    rcases st with _ | b
    · show _ + _ = ∑ c, fourVertexContraction (A c) x
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      calc _ = ∑ θ : LatticeExpression l, ∑ u : Fin 4 → Fin 5 → LatticeExpression l, ∑ c : Fin 4,
              ∏ v, A c.castSucc v (evaluate2 θ (x v) fun c' => u (sharedEdgeIndex v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun u _ =>
              prod_sum_eq_sum_prod_of_unique_index (fun c v => A c.castSucc v (evaluate2 θ (x v) fun c' => u (sharedEdgeIndex v c')))
                fun c c' v v' h1 h2 => Fin.castSucc_injective _ (hu _ _ v v' (evaluate2 θ (x v) fun b => u (sharedEdgeIndex v b)) (evaluate2 θ (x v') fun b => u (sharedEdgeIndex v' b)) h1 h2 rfl)
        _ = ∑ θ : LatticeExpression l, ∑ c : Fin 4, ∑ u : Fin 4 → Fin 5 → LatticeExpression l,
              ∏ v, A c.castSucc v (evaluate2 θ (x v) fun c' => u (sharedEdgeIndex v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    · rfl

theorem exists_row_gadget (h : HasFourVertexRepresentation D j p 4 (2 ^ l) s) :
    ∃ A : SideFactorFamily (LatticeExpression l), IsEqualityFactorization D j p A ∧ ∀ row st side, IsBoundedCubeFunction D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, h0, ht⟩ := exists_two_row_operators h
  have cut : ∀ hi, HasBoundedSideFactorization D j (5 * 2 ^ l + 2 * (132 + 40 * s)) hi (Fin (sideSharedArity hi (.inl hi))) (fourVertexContraction (B hi)) :=
    fun hi => HasBoundedSideFactorization.cut2 (hB hi) (isActiveSlot hi) (h0 hi) (card_active_options hi)
  let ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → LatticeExpression l) → LaurentPoly := fun st => st.elim (fun hi => fourVertexContraction (B hi)) G
  have hR : ∀ row st, HasBoundedSideFactorization D j (1000 * (s + 2 ^ l)) row (Fin (sideSharedArity row st)) (ψ st) := by
    intro row st
    have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rcases st with hi | b
    · by_cases hr : row = hi
      · subst hr
        exact (cut row).mono (by omega)
      · refine (HasBoundedSideFactorization.of_bounded_tensor_card_eight (cut hi).combinedTensor (by simp [sideSharedArity, hr])).mono ?_
        cases hi <;> simp [sideSharedArity] <;> omega
    · exact (HasBoundedSideFactorization.of_bounded_tensor_card_eight (hG b) (by simp [sideSharedArity])).mono (by omega)
  unfold HasBoundedSideFactorization at hR
  choose A hA hAEq using hR
  exact ⟨A, ⟨ψ, ht, hAEq⟩, hA⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
