/- Reading edition
Combines adjacent swap compatibility with inversion induction and agreement of generator
actions to establish compatibility for the specified permutation lifts.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

namespace ArithmeticCore.MilnorWood2.Monodromy
open _root_.ArithmeticCore.MilnorWood2.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma walkEndpoint_eq_of_gen (hW : wordActionLaws) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.InvolutionGroup (d + 2)))
    (h : ∀ v i, walkEndpoint ε v (φ (gen i)) = walkEndpoint ε' v (φ (gen i))) (v : V) (g : Order.InvolutionGroup (d + 2)) :
    walkEndpoint ε v g = walkEndpoint ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.InvolutionGroup (d + 2)),
      walkEndpoint η w (x * y) = walkEndpoint η (walkEndpoint η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hSquareOne : ∀ (η : Fin (d + 2) → Sym2 V) w, walkEndpoint η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, hSquareOne, hSquareOne]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc walkEndpoint ε v (φ x)⁻¹ = walkEndpoint ε' (walkEndpoint ε' (walkEndpoint ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, hSquareOne]
      _ = walkEndpoint ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, hSquareOne]

theorem lift_compatibility_of_adjacent_swaps : swapsImplyLiftCompatibility := by
  intro hSquare hReflect hW hC hSC d V _ _ ε π φ ε' hφ hε hEpsSpec
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', IsPermutationLift π ψ ∧ (∀ i, ¬(ε'' i).IsDiag) ∧
      IsLabelingIsomorphism ψ ε ε'' := by
    refine hReflect (d + 2) _ ⟨1, ε, ?_, hε, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [subsetWord, wordProduct2]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hnd, hPsiSpec19⟩
      obtain ⟨σ, hσ⟩ := (hSquare (d + 2) a b).1 hab
      have hAbNe : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (edgeSwap (ε'' a))),
        ((hSquare (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Sym2.isDiag_map (edgeSwap (ε'' i)).injective]
          exact hnd b
        · by_cases hib : i = b
          · subst hib
            rw [Function.update_of_ne hia, Function.update_self]
            exact hnd a
          · rw [Function.update_of_ne hia, Function.update_of_ne hib]
            exact hnd i
      · refine ((hC d V ε).2.1 ψ ε'' hPsiSpec19).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
        · rw [Function.update_of_ne hAbNe.symm, Function.update_self]
        · rw [Function.update_self]
        · intro i hia hib
          rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hnd, hPsiSpec19⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have hSquareEq : ∀ v g, walkEndpoint ε' v g = walkEndpoint ε'' v g := by
    refine walkEndpoint_eq_of_gen hW φ fun v i => ?_
    rw [hEpsSpec v i, (hPsiSpec19.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have hReflectEq : ∀ i, edgeSwap (ε' i) = edgeSwap (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, hSquareEq]
  rw [(hC d V ε'').2.2 ε' hnd hReflectEq]
  exact hPsiSpec19

end ArithmeticCore.MilnorWood2.Monodromy
