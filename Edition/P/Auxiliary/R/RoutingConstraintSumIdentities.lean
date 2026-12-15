/- Reading edition
Proves summation identities for routing and output constraints, reindexing sums through
section and retraction maps and collapsing sums over switch assignments into the evaluated
value of the routing structure.
-/

module
public import P.Auxiliary.W.WiringCellLabelsAndRouting
public import P.Auxiliary.L.LayeredChainInterpolationSum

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

lemma sum_indicator_section {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → LaurentPoly) :
    ∑ b, indicator2 (b = s (r b)) * f (r b) = ∑ y, f y := by
  symm
  refine Fintype.sum_of_injective s (fun a b e => by simpa [h] using congrArg r e) _ _ (fun b hb => ?_) (fun y => ?_)
  · rw [bool_indicator_of_false (fun e => hb ⟨_, e.symm⟩), zero_mul]
  · rw [h, bool_indicator_of_true rfl, one_mul]

namespace Wiring
variable {𝓛 : LayeredLayout} {p : Wiring 𝓛} {w : BinaryVector 𝓛.T × (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) → LatticeExpression (𝓛.l + 1)}

lemma endpoint_indicator_factorization (s : F) (γ : 𝓛.ControlAssignment) (sg : 𝓛.CellAssignment) :
    p.routingConstraint s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = indicator2 (sg = p.slice2 w s) *
      indicator2 (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.cellLabel w (Fin.cons s j) (g, .inr r)) := by
  rw [indicator_mul]; apply bool_indicator_congr
  simp only [funext_iff, slice2, cellLabel, Prod.forall]
  exact ⟨fun h => ⟨fun g a b j => (h g j).1 a b, fun g j r => (h g j).2 r⟩,
    fun h g j => ⟨fun a b => h.1 g a b j, fun r => h.2 g j r⟩⟩

def tags (β : BinaryVector 𝓛.T → 𝓛.AuxIndex × BinaryVector (𝓛.l + 1) → F) (t : BinaryVector 𝓛.T × Fin 𝓛.firstRadius) : LatticeExpression (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma constraints_eq_tag_indicators (κ : BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) (β : BinaryVector 𝓛.T → 𝓛.AuxIndex × BinaryVector (𝓛.l + 1) → F) :
    p.outputConstraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (indicator2 (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.cellLabel w (Fin.cons 0 j) (g, .inr r)) *
        indicator2 (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.cellLabel w (Fin.cons 1 j) (g, .inr r))) =
    indicator2 (β = p.auxAssignment w (tags β)) * indicator2 (∀ t, p.layerOf (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  simp only [outputConstraint, indicator_mul]
  apply bool_indicator_congr
  constructor
  · rintro ⟨hb, h0, h1⟩
    refine ⟨funext fun g => funext fun ⟨k, j⟩ => ?_, fun t ht => funext fun j => (hb t.1 j).1 t.2 ht⟩
    rcases k with r | r | a
    · show β g (.inl r, j) = p.cellLabel w j (g, .inr r)
      rw [← Fin.cons_self_tail j]
      rcases @zmod2_eq_zero_or_one Val.empty2 (j 0) with h | h <;> rw [h]
      exacts [h0 _ _ _, h1 _ _ _]
    · rfl
    · exact (hb g j).2 a
  · rintro ⟨hβ, ht⟩
    refine ⟨fun g j => ⟨fun r hr => congrFun (ht (g, r) hr) j, fun a => ?_⟩, fun g j r => ?_, fun g j r => ?_⟩ <;>
      exact (congrFun (congrFun hβ g) _).trans rfl

lemma prod_cells_eq_prod_join_shifted_unit (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (E : (𝓛.GateInput → F) → LaurentPoly) {y : BinaryVector 𝓛.T × Fin 𝓛.firstRadius → LatticeExpression (𝓛.l + 1)}
    {γ : 𝓛.ControlAssignment} (hγ : ∀ g k, γ g (.inr k) = p.auxAssignment w y g k) :
    ∏ c, 𝓛.leadingCoefficientSpace (prodGates E) (p.layerInput c (γ, (𝓛.splitCellAssignment c (p.slice2 w 0)).1, (𝓛.splitCellAssignment c (p.slice2 w 1)).1)) =
      ∏ j, E (p.joinShiftedUnit w y j) := by
  simp only [aux_space_eval hp hψ hγ, prodGates]
  rw [Fintype.prod_prod_type]; simp only [Fintype.prod_prod_type]
  exact Finset.prod_comm

lemma sum_aux_states_eq_val (hp : p.withinBounds) (hψ : p.IsInjectiveLayerRouting) (E : (𝓛.GateInput → F) → LaurentPoly) (κ : BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : BinaryVector 𝓛.T → 𝓛.AuxIndex × BinaryVector (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.CellAssignment,
      p.outputConstraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.routingConstraint 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.routingConstraint 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.leadingCoefficientSpace (prodGates E) (p.layerInput c (fun g => Sum.elim (κ g) (β g),
            (𝓛.splitCellAssignment c (sg c.castSucc)).1, (𝓛.splitCellAssignment c (sg c.succ)).1)) *
          indicator2 ((𝓛.splitCellAssignment c (sg c.castSucc)).2 = (𝓛.splitCellAssignment c (sg c.succ)).2) = p.val E w := by
  change _ = ∑ y, indicator2 (∀ t, p.layerOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.joinShiftedUnit w y j)
  rw [← sum_indicator_section (p.auxAssignment w) tags (fun y => rfl)
    (fun y => indicator2 (∀ t, p.layerOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.joinShiftedUnit w y j))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← mul_assoc, ← constraints_eq_tag_indicators κ β]
  trans ∑ sg : Fin (𝓛.H + 2) → 𝓛.CellAssignment, (p.outputConstraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (indicator2 (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.cellLabel w (Fin.cons 0 j) (g, .inr r)) *
        indicator2 (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.cellLabel w (Fin.cons 1 j) (g, .inr r)))) *
      (indicator2 (sg 0 = p.slice2 w 0) * indicator2 (sg (.last _) = p.slice2 w 1) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.leadingCoefficientSpace (prodGates E) (p.layerInput c (fun g => Sum.elim (κ g) (β g),
            (𝓛.splitCellAssignment c (sg c.castSucc)).1, (𝓛.splitCellAssignment c (sg c.succ)).1)) *
          indicator2 ((𝓛.splitCellAssignment c (sg c.castSucc)).2 = (𝓛.splitCellAssignment c (sg c.succ)).2))
  · refine Finset.sum_congr rfl fun sg _ => ?_
    rw [endpoint_indicator_factorization, endpoint_indicator_factorization]; simp only [Sum.elim_inr]; ring
  rw [← Finset.mul_sum, 𝓛.sum_replacement_paths_eq_prod (p.slice2 w 0) (p.slice2 w 1)
    (fun c o o' => 𝓛.leadingCoefficientSpace (prodGates E) (p.layerInput c (fun g => Sum.elim (κ g) (β g), o, o'))), constraints_eq_tag_indicators κ β]
  by_cases h : β = p.auxAssignment w (tags β)
  · rw [prod_cells_eq_prod_join_shifted_unit hp hψ E (fun g k => congrFun (congrFun h g) k)]
  · rw [bool_indicator_of_false h]; ring
end Wiring

end
end AuxiliaryTheory.SignedSumProduct
