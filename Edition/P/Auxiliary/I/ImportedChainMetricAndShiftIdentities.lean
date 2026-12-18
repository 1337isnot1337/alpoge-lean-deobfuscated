/- Reading edition
Integrating the two directed shift excesses gives half the squared distance. The
resulting metric on IntegrableChain admits shift identities and an isometry criterion.
-/

module

public import P.Auxiliary.I.IntegrableLatticeChainDistance
import P.Auxiliary.I.ImportedChainLawsAndDistanceMoments

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace IntegrableChain
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]
theorem chainDist_self (F : IntegrableChain L) : chainDist F F = 0 := le_antisymm (by
  simpa using chainDist_le_of_overlaps_zero le_rfl (shiftExcess_self F le_rfl) (shiftExcess_self F le_rfl))
  (chainDist_nonneg F F)
theorem chainDist_comm (F G : IntegrableChain L) : chainDist F G = chainDist G F := by simp only [chainDist, add_comm]
private theorem eq_of_chainDist_nonpos {F G : IntegrableChain L} (h : chainDist F G ≤ 0) : F = G :=
  IntegrableChain.ext (ValuedLattice.eq_of_valDist_eq_zero (le_antisymm
    ((dist_pt_le_sqrt_rank_mul_chainDist F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h))
        (ValuedLattice.valDist_nonneg _ _)))
theorem chainDist_triangle2 (F G H : IntegrableChain L) : chainDist F H ≤ chainDist F G + chainDist G H := by
  rcases le_or_gt (chainDist F G) 0 with h₁ | h₁
  · rw [eq_of_chainDist_nonpos h₁, chainDist_self, zero_add]
  rcases le_or_gt (chainDist G H) 0 with h₂ | h₂
  · rw [eq_of_chainDist_nonpos h₂, chainDist_self, add_zero]
  exact chainDist_triangle_of_pos F G H h₁ h₂
theorem eq_of_chainDist_eq_zero {F G : IntegrableChain L} (h : chainDist F G = 0) : F = G := eq_of_chainDist_nonpos h.le
instance : MetricSpace (IntegrableChain L) where
  dist := chainDist
  dist_self := chainDist_self
  dist_comm := chainDist_comm
  dist_triangle := chainDist_triangle2
  eq_of_dist_eq_zero := eq_of_chainDist_eq_zero
theorem dist_eq_sqrt_shiftExcess (F G : IntegrableChain L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ),
    (shiftExcess F G r + shiftExcess G F r)) := rfl
theorem exists_overlap_measure (F G : IntegrableChain L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftValuedLattice.rank L) ∧
    (∀ r, shiftExcess F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, shiftExcess G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (exists_law F G).imp fun _ h => ⟨h.mass, h.overlap_eq_integral, h.reverse_overlap_eq_integral, h.chainDist_sq_eq_integral⟩
theorem integrableOn_pair (F G : IntegrableChain L) : IntegrableOn (shiftExcess F G) (Set.Ioi 0) := integrableOn_shiftExcess F G
theorem dist_pt_le (F G : IntegrableChain L) : ValuedLattice.dist2 F.pt G.pt ≤ √(ShiftValuedLattice.rank L) * dist F G :=
    dist_pt_le_sqrt_rank_mul_chainDist F G
theorem continuous_volume : Continuous (pointValue : IntegrableChain L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(ShiftValuedLattice.rank L)) fun F G =>
    (ValuedLattice.abs_val_sub_le_valDist F.pt G.pt).trans (dist_pt_le F G)).continuous
theorem dist_shift_shift (s : ℝ) (F G : IntegrableChain L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [dist_eq_sqrt_shiftExcess, shiftExcess, shift_pt, ShiftValuedLattice.shift_comm _ s, ShiftValuedLattice.rel_shift_shift]
theorem dist_shift_sq (s : ℝ) (F G : IntegrableChain L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.pointValue - G.pointValue) + s ^ 2 * ShiftValuedLattice.rank L :=
  chainDist_shift_sq s F G
theorem dist_sq_div_two_eq_integrals (F H : IntegrableChain L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt)) := by
  have low : ∀ β, val (ShiftValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) =
      shiftExcess F H (-β) := fun β => by
    rw [shiftExcess, ← ShiftValuedLattice.rel_shift_shift β, ← ShiftValuedLattice.shift_add, add_neg_cancel,
        ShiftValuedLattice.shift_zero2, ValuedLattice.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (shiftExcess F H), neg_zero, show dist F H ^ 2 = _ from chainDist_sq_eq_integral F H,
    integral_add (integrableOn_pair F H) (integrableOn_pair H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem dist_le_of_mutual_shift_le {F G : IntegrableChain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftValuedLattice.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftValuedLattice.shift δ F.pt) : dist F G ≤ δ * √(ShiftValuedLattice.rank L) :=
  chainDist_le_of_overlaps_zero hδ (ValuedLattice.rel_eq_zero_of_le h₁) (ValuedLattice.rel_eq_zero_of_le h₂)
variable {L' : Type*} [Lattice L'] [ShiftValuedLattice L']
theorem isometry_mapChain (f : L → L') (hi hVal hs hb) : Isometry (mapChain f hi hVal hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [dist_eq_sqrt_shiftExcess, shiftExcess, mapChain, ← hs, ValuedLattice.rel, ← hi, hVal]
end IntegrableChain

end AuxiliaryTheory
