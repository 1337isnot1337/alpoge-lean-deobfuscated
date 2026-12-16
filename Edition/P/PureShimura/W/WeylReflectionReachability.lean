/- Reading edition
Shows weight vectors are related to their reflections by Cartan matrix columns and that
this relation is transitive, then derives the minuscule reduction statement from it.
-/

import P.PureShimura.H.HodgeRepresentationAssemblyStatements
import P.PureShimura.T.TypeDMinusculeWeightReduction
import P.PureShimura.R.RootReflectionsAndMinusculeWeights
import P.PureShimura.M.MinusculeWeightsClassicalTypes

set_option autoImplicit false
namespace PureShimura2.LieFrameReduction.T
open Matrix Finset PureShimura2.Lie PureShimura2.LT
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {x y z : IntVector r}

theorem reflection_step_related (x : IntVector r) (i : Fin r) : wronskianDet2 A x (x - A *ᵥ Pi.single i (x i)) :=
  ⟨_, IsInvariantFamily.z.s 0 i, by rw [zero_vecMul, sub_zero, zero_add]⟩
theorem related_trans2 (a : wronskianDet2 A x y) (b : wronskianDet2 A y z) : wronskianDet2 A x z := by
  obtain ⟨m, o, rfl⟩ := a
  obtain ⟨m', o', rfl⟩ := b
  refine ⟨m + m', ?_, by rw [mulVec_add, sub_sub]⟩
  induction o' with
  | z => rwa [add_zero]
  | s k i _ h => rw [← add_assoc, sub_sub, ← vecMul_transpose, ← add_vecMul]; exact h.s _ i
theorem selectorValue : MinusculeSetsNormalize := fun r A 𝓜 hActive sym l m z => by
  obtain ⟨N, hNSpec⟩ := exists_dualPairing hActive sym
  have h : ExpansionTermIndex A := ⟨sym, hActive.two, hActive.neg, hNSpec.pos, by simpa using l, fun S _ n c =>
    coe_eq_univ.1 (hActive.con S n fun i a j => c i a j (mem_univ j))⟩
  have hMinuscule : ∀ μ ∈ 𝓜, MultiIndex2 A μ := fun μ a v q => m μ a v (hNSpec.isRoot_of_norm_eq_two q.1)
  suffices HasRealizationUpToPerm A 𝓜 by
    obtain ⟨e, f, a, t⟩ := this
    refine ⟨e, f, fun μ k => (h.withTensor e).induction_on_congruent (fun x => ⟨0, .z, by rw [mulVec_zero, sub_zero]⟩) (fun x _ i => related_trans2 (reflection_step_related x i))
      (fun x y i p => ?_) ((hMinuscule μ k).withTensor e) ?_ (a μ k), t⟩
    · convert related_trans2 p (reflection_step_related _ i) using 1
      rw [sub_sub, ← mulVec_add, ← Pi.single_add, Pi.sub_apply, show (A.submatrix e e *ᵥ Pi.single i (y i)) i = 2 * y i from
        (dotProduct_single _ _ _).trans (congrArg (· * _) (hActive.two _)), show y i + (y i - 2 * y i) = 0 by ring, Pi.single_zero,
        mulVec_zero, sub_zero]
    obtain ⟨_, _, _, _, _, _, t⟩ := t
    exact (t.mu _ ⟨μ, k, rfl⟩).1
  have k : ∀ {n} {X : Matrix (Fin n) (Fin n) ℤ}, Is A X →
      (∀ {𝓝}, ExpansionTermIndex X → (∀ μ ∈ 𝓝, MultiIndex2 X μ) → (∃ x ∈ 𝓝, x ≠ 0) → HasRealizationUpToPerm X 𝓝) → HasRealizationUpToPerm A 𝓜 := fun ⟨e, q⟩ t => by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
    subst q
    obtain ⟨x, a, d⟩ := z
    exact of_submatrix_reindex e.symm (t (h.withTensor _) (Set.forall_mem_image.2 fun x a => (hMinuscule x a).withTensor _)
      ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e i))⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 1 := ⟨r - 2, by omega⟩
  rcases cartan_matrix_classification _ A hActive with q | q | q | ⟨l, q⟩ | q | q | q | q | q
  · exact k q typeA_minuscule_reduction
  · exact k q fun h => (typeB_not_symmetric h).elim
  · exact k q fun h => (typeC_not_symmetric h).elim
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact k q typeD_minuscule_reduction
  exacts [k q e6_minuscule_reduction, k q e7_minuscule_reduction, k q e8_minuscule_reduction, k q fun h => absurd h.sym (by decide), k q fun h => absurd h.sym (by decide)]

end PureShimura2.LieFrameReduction.T
