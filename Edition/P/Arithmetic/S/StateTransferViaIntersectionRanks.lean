/- Reading edition
Proves the state transfer input by expressing dimensions of subspaces below a fixed
submodule through intersections with an independent family of finite-dimensional pieces.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem state_transfer_statement : KernelImageSplitGoal := by
  intro hE L V V' _ _ _ _ _ e ζ T T' W f h hf
  have := h.fin
  have hRankNullity : ∀ U ≤ W, finrank L U = finrank L ↥(U ⊓ LinearMap.ker f) + finrank L (U.map f) := fun U hU => by
    have := Submodule.finiteDimensional_of_le hU
    rw [← (f.domRestrict U).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, add_comm]
  have hPowCommute : ∀ (k : ℕ), ∀ v ∈ W, (T' ^ k) (f v) = f ((T ^ k) v) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      exact fun v hWitness => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← hf v hWitness, ih _ (h.map v hWitness)]
  have r1 : IsCyclicOperator e ζ T (W ⊓ LinearMap.ker f) := ⟨h.pos, h.prim, inferInstance, fun v hWitness => ⟨h.map v hWitness.1,
    (hf v hWitness.1).trans ((congrArg T' hWitness.2).trans (map_zero _))⟩, fun v hWitness => h.pow v hWitness.1⟩
  have r2 : IsCyclicOperator e ζ T' (W.map f) := ⟨h.pos, h.prim, inferInstance,
    by rintro _ ⟨v, hWitness, rfl⟩; exact ⟨_, h.map v hWitness, hf v hWitness⟩, by rintro _ ⟨v, hWitness, rfl⟩; rw [hPowCommute e v hWitness, h.pow v hWitness]⟩
  have eq := (sum_eq_sum_iff_of_le (s := range e) (f := eigenspaceDim ζ T W)
    (g := fun j => eigenspaceDim ζ T (W ⊓ LinearMap.ker f) j + eigenspaceDim ζ T' (W.map f) j) fun j _ => by
      rw [eigenspaceDim, hRankNullity _ inf_le_left, inf_right_comm]
      refine Nat.add_le_add_left (Submodule.finrank_mono ?_) _
      rintro _ ⟨v, hWitness, rfl⟩
      exact ⟨⟨v, hWitness.1, rfl⟩, End.mem_eigenspace_iff.2 (by rw [← hf v hWitness.1, End.mem_eigenspace_iff.1 hWitness.2, map_smul])⟩).1
    (by rw [sum_add_distrib, (hE L V e ζ T _ h).1, (hE L V e ζ T _ r1).1, (hE L V' e ζ T' _ r2).1, hRankNullity W le_rfl])
  refine ⟨r1, r2, fun j => ?_⟩
  have := eq _ (mem_range.2 (Nat.mod_lt j h.pos))
  unfold eigenspaceDim at this ⊢
  rwa [pow_eq_pow_mod j h.prim.pow_eq_one]

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
