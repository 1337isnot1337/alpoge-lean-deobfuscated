/- Reading edition
Shows imported chains form a complete CAT(0) space, identifying geodesic interpolants as
least upper bounds of shifted meets, with volume varying affinely and level sets convex.
-/

module

public import P.Auxiliary.I.ImportedChainMetricSpace
import P.Auxiliary.S.ShiftedMeetSupremumConvexity
import P.Auxiliary.C.CompletenessOfChainSpace

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace ImportedChain
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
theorem filtration_box_structure : CompleteCATZeroSpace (ImportedChain L) := by
  refine { toCompleteSpace := EnvelopeBounds.completeSpace, exists_midpoint := fun F G => ?_ }
  obtain ⟨M, -, hM⟩ := EnvelopeBounds.exists_envelope_dist_sq_le F G (τ := 1 / 2) (by norm_num)
  exact ⟨M, fun H => by have := hM H; linarith⟩
instance : CompleteCATZeroSpace (ImportedChain L) := filtration_box_structure

private theorem eq_geodesic_of_dist_sq_le {F G M : ImportedChain L} {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hM : ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2
      - τ * (1 - τ) * dist F G ^ 2) : M = CompleteCATZeroSpace.interp F G τ := by
  have h1 := hM F
  have h2 := hM G
  simp only [dist_self] at h1 h2
  rw [dist_comm G F] at h2
  have d0 := dist_nonneg (x := F) (y := G)
  apply CompleteCATZeroSpace.eq_geodesic_of_dist_le hτ
  · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hτ.1 d0) two_ne_zero).1 ?_
    linarith
  · rw [dist_comm]
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith [hτ.2]) d0)
      two_ne_zero).1 ?_
    linarith

theorem isLUB_geodesic_pt (F G : ImportedChain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftValuedLattice.shift (τ * s) F.pt ⊓ ShiftValuedLattice.shift (-(1 - τ) * s) G.pt)
    (CompleteCATZeroSpace.interp F G τ).pt := by
  obtain ⟨M, hl, hM⟩ := EnvelopeBounds.exists_envelope_dist_sq_le F G h
  rwa [← eq_geodesic_of_dist_sq_le h hM]
theorem volume_geodesic (F G : ImportedChain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (CompleteCATZeroSpace.interp F G τ).volume3 = (1 - τ) * F.volume3 + τ * G.volume3 := by
  set M := CompleteCATZeroSpace.interp F G τ
  have hF : dist M F = τ * dist F G := by rw [dist_comm]; exact CompleteCATZeroSpace.dist_left_geodesic F G h
  have hG : dist M G = (1 - τ) * dist F G := CompleteCATZeroSpace.dist_geodesic_right F G h
  have key : ∀ s : ℝ, 0 ≤ 2 * s * (M.volume3 - ((1 - τ) * F.volume3 + τ * G.volume3)) := fun s => by
    have c := CompleteCATZeroSpace.dist_sq_interp_le F G (M.shift s) h
    rw [dist_shift_sq, dist_shift_sq, dist_shift_sq, dist_self, hF, hG] at c
    nlinarith
  have a := key 1
  have b := key (-1)
  linarith
theorem volume_level_set_convex {c : ℝ} (ne : ∃ F : ImportedChain L, F.volume3 = c) :
    CompleteCATZeroSpace.ClosedConvexSet {F : ImportedChain L | F.volume3 = c} := by
  refine ⟨isClosed_eq continuous_volume continuous_const, ?_, ne⟩
  intro F hF G hG t ht
  simp only [Set.mem_ofPred_eq] at hF hG ⊢
  rw [volume_geodesic F G ht, hF, hG]
  ring
end ImportedChain

end AuxiliaryTheory
