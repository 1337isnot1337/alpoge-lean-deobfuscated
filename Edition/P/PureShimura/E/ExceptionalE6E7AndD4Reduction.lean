/- Reading edition
Uses explicit enumerated root lists to prove minuscule weight reduction for E6 and E7,
characterizes D4 root lattice congruence by two parity conditions, and handles even D4
weight sets.
-/

import P.PureShimura.S.SimplyLacedCartanWeightToolkit

set_option autoImplicit false
set_option synthInstance.maxSize 4000
namespace PureShimura2.LieFrameReduction.T
open Matrix Finset PureShimura2.LT.R CartanMatrix

def finsetOfLists (n : ℕ) (L : List (List ℤ)) (h : (L.map (listToVec n)).Nodup := by decide +kernel) : Finset (IntVector n) := ⟨L.map (listToVec n), h⟩
def minusculeWeightsE6 := finsetOfLists 6
  [[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,1],[0,0,0,1,1,1],[0,1,0,1,1,1],[0,0,1,1,1,1],[0,1,1,1,1,1],[1,0,1,1,1,1],
   [1,1,1,1,1,1],[0,1,1,2,1,1],[1,1,1,2,1,1],[0,1,1,2,2,1],[1,1,2,2,1,1],[1,1,1,2,2,1],[0,1,1,2,2,2],[1,1,2,2,2,1],
   [1,1,1,2,2,2],[1,1,2,3,2,1],[1,1,2,2,2,2],[1,2,2,3,2,1],[1,1,2,3,2,2],[1,2,2,3,2,2],[1,1,2,3,3,2],[1,2,2,3,3,2],
   [1,2,2,4,3,2],[1,2,3,4,3,2],[2,2,3,4,3,2]]
def minusculeWeightsE7 := finsetOfLists 7
  [[0,0,0,0,0,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,1],[0,0,0,0,1,1,1],[0,0,0,1,1,1,1],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],
   [0,1,1,1,1,1,1],[1,0,1,1,1,1,1],[1,1,1,1,1,1,1],[0,1,1,2,1,1,1],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,1,1,1],
   [1,1,1,2,2,1,1],[0,1,1,2,2,2,1],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[0,1,1,2,2,2,2],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],
   [1,1,1,2,2,2,2],[1,2,2,3,2,1,1],[1,1,2,3,2,2,1],[1,1,2,2,2,2,2],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,1,2,3,2,2,2],
   [1,2,2,3,3,2,1],[1,2,2,3,2,2,2],[1,1,2,3,3,2,2],[1,2,2,4,3,2,1],[1,2,2,3,3,2,2],[1,1,2,3,3,3,2],[1,2,3,4,3,2,1],
   [1,2,2,4,3,2,2],[1,2,2,3,3,3,2],[2,2,3,4,3,2,1],[1,2,3,4,3,2,2],[1,2,2,4,3,3,2],[2,2,3,4,3,2,2],[1,2,3,4,3,3,2],
   [1,2,2,4,4,3,2],[2,2,3,4,3,3,2],[1,2,3,4,4,3,2],[2,2,3,4,4,3,2],[1,2,3,5,4,3,2],[2,2,3,5,4,3,2],[1,3,3,5,4,3,2],
   [2,3,3,5,4,3,2],[2,2,4,5,4,3,2],[2,3,4,5,4,3,2],[2,3,4,6,4,3,2],[2,3,4,6,5,3,2],[2,3,4,6,5,4,2],[2,3,4,6,5,4,3]]
theorem e6_minuscule_reduction {𝓜 : Set (IntVector 6)} (h : ExpansionTermIndex E₆) (m : ∀ μ ∈ 𝓜, MultiIndex2 E₆ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : HasRealizationUpToPerm E₆ 𝓜 := by
  have a : E₆ *ᵥ ![2, 0, 4, 3, 2, 1] = (3 : ℤ) • ![0, -1, 1, 0, 0, 0] := by decide +kernel
  refine of_forall_representatives _ (fun x _ => weightLevelSet (.inr rfl) a (b := ![-1, 0, 1, 0, -1, 1])
    (V := !![2, 1, 1, 2, 2, 0; 1, 2, 2, 3, 2, 1; 3, 2, 2, 4, 4, 0; 3, 3, 3, 6, 5, 1; 2, 2, 2, 4, 4, 1; 1, 1, 1, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![5, 4, 3, 2, 0] = univ.erase (1 : Fin 6) := by decide +kernel
  exact h.hInterp (j := 1) (ϖ := Pi.single 5 1) (θ := ![1, 2, 2, 3, 2, 1]) (s := minusculeWeightsE6) (col := {0, 3, 5}) (g := ![5, 4, 3, 2, 0]) (k := 0)
    (β := finsetOfLists 6 [[1,1,1,1,0,0],[0,1,1,1,1,0],[0,1,1,2,1,1],[1,1,1,2,2,1]]) (by unfold StdWeightData Std; decide +kernel)
    (by unfold OddRootBlock firstRadius; decide +kernel) (h.minuscule_of_mulVec_eq_smul three_pos a (by decide +kernel)) l (h.exists_nonzero_witness m z c)
    (by rw [← e]; exact h.triv (chain_of_normal (by decide +kernel) (by decide)) (exists_nonzero_coord_in (j := 2) l (h.exists_nonzero_witness m z c) (by decide +kernel)))
theorem e7_minuscule_reduction {𝓜 : Set (IntVector 7)} (h : ExpansionTermIndex E₇) (m : ∀ μ ∈ 𝓜, MultiIndex2 E₇ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : HasRealizationUpToPerm E₇ 𝓜 := by
  have a : E₇ *ᵥ ![0, 1, 0, 2, 3, 2, 1] = (2 : ℤ) • ![0, 0, -1, 0, 1, 0, 0] := by decide +kernel
  refine of_forall_representatives _ (fun x _ => weightLevelSet (.inl rfl) a (b := ![0, 1, 0, 0, 1, 0, 1])
    (V := !![2, 2, 3, 4, 3, 2, 1; 2, 3, 4, 6, 4, 3, 1; 3, 4, 6, 8, 6, 4, 2; 4, 5, 8, 12, 8, 6, 2;
      3, 3, 6, 9, 6, 5, 1; 2, 2, 4, 6, 4, 4, 1; 1, 1, 2, 3, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![6, 5, 4, 3, 1] = (univ.erase (0 : Fin 7)).erase 2 := by decide +kernel
  exact h.hInterp (j := 0) (ϖ := Pi.single 6 1) (θ := ![2, 2, 3, 4, 3, 2, 1]) (s := minusculeWeightsE7) (col := {0, 3, 5}) (g := ![6, 5, 4, 3, 1]) (k := 0)
    (β := finsetOfLists 7 [[1,0,0,0,0,0,0],[1,1,2,2,2,1,0],[1,1,2,3,2,1,1],[1,2,2,3,2,2,1]]) (by unfold StdWeightData Std; decide +kernel)
    (by unfold OddRootBlock firstRadius; decide +kernel) (h.minuscule_of_mulVec_eq_smul two_pos a (by decide +kernel)) l (h.exists_nonzero_witness m z c)
    (by rw [e]; exact h.stable_of_hypotheses (θ := 0) (β := finsetOfLists 7 [[0,0,1,1,1,0,0],[0,1,1,1,1,1,0],[0,1,1,2,1,1,1]]) (by unfold OddRootBlock firstRadius; decide +kernel) l (h.exists_nonzero_witness m z c))
theorem d4_rootLattice_congr_iff {x y : IntVector 4} : RootLatticeCongruent (D 4) x y ↔ (x 0 + x 2) % 2 = (y 0 + y 2) % 2 ∧ (x 0 + x 3) % 2 = (y 0 + y 3) % 2 := by
  have : D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide
  simp only [RootLatticeCongruent, this, funext_iff, Fin.forall_fin_succ, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨fun ⟨v, e⟩ => ?_, fun e => let d := x - y; ⟨![d 0 + d 1 + (d 2 + d 3) / 2, d 0 + 2 * d 1 + d 2 + d 3,
    d 1 + d 2 + (d 0 + d 3) / 2, d 1 + d 3 + (d 0 + d 2) / 2], ?_⟩⟩
  · simp at e; omega
  simp [d]; omega
theorem d4_minuscule_reduction_even {𝓜 : Set (IntVector 4)} (h : ExpansionTermIndex (D 4)) (m : ∀ μ ∈ 𝓜, MultiIndex2 (D 4) μ) (z : ∃ x ∈ 𝓜, x ≠ 0) (o : ∀ x ∈ 𝓜, (x 0 + x 2) % 2 = 0) :
    HasRealizationUpToPerm (D 4) 𝓜 := by
  refine of_forall_representatives {0, ![1, -1, 1, 0], -![1, -1, 1, 0]} (fun x a => ?_) fun 𝓝 l c => ?_
  · have := o x a
    simp [d4_rootLattice_congr_iff]; omega
  have e : univ.image ![0, 1, 2] = univ.erase (3 : Fin 4) := by decide +kernel
  exact h.hInterp (j := 3) (ϖ := Pi.single 0 1) (θ := 0) (s := finsetOfLists 4 [[0,0,0,0],[1,0,0,0],[1,1,0,0],[1,1,1,0],[1,1,0,1],[1,1,1,1],[1,2,1,1],[2,2,1,1]])
    (col := {1}) (g := ![0, 1, 2]) (k := 0) (β := finsetOfLists 4 [[0,0,0,1],[1,2,1,1]]) (by unfold StdWeightData Std; decide +kernel)
    (by unfold OddRootBlock firstRadius; decide +kernel) (h.minuscule_of_mulVec_eq_smul (v := ![1, 0, 1, 0]) two_pos (by decide +kernel) (by decide +kernel)) l (h.exists_nonzero_witness m z c)
    (by rw [← e]; exact h.triv (chain_of_normal (by decide +kernel) (by decide)) (exists_nonzero_coord_in (j := 0) l (h.exists_nonzero_witness m z c) (by decide +kernel)))

end PureShimura2.LieFrameReduction.T
