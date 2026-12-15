/- Reading edition
Builds a metric on imported chains from integrated shift overlaps, proving the metric
axioms, a measure representation, shift invariance, a shift expansion formula and isometry
of mapped chains.
-/

module

public import P.Auxiliary.I.ImportedChainsOverShiftValuedLattices
import P.Auxiliary.L.LawOfChainComparison

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace ImportedChain
variable {L : Type*} [Lattice L] [ShiftValuedLattice L]

theorem chainDist_self (F : ImportedChain L) : chainDist F F = 0 := by
  have h := chainDist_le_of_overlaps_zero le_rfl (shiftOverlap_self F le_rfl)
    (shiftOverlap_self F le_rfl)
  simp only [zero_mul] at h
  exact le_antisymm h (chainDist_nonneg F F)

theorem chainDist_comm (F G : ImportedChain L) : chainDist F G = chainDist G F := by
  simp only [chainDist, add_comm (shiftOverlap F G _)]

theorem eq_of_chainDist_eq_zero {F G : ImportedChain L} (h : chainDist F G = 0) : F = G := by
  have h' := dist_pt_le_sqrt_rank_mul_chainDist F G
  rw [h, mul_zero] at h'
  exact ImportedChain.ext (ValuedLattice.eq_of_valDist_eq_zero (le_antisymm h' (ValuedLattice.valDist_nonneg _ _)))

theorem chainDist_triangle2 (F G H : ImportedChain L) : chainDist F H ≤ chainDist F G + chainDist G H := by
  rcases (chainDist_nonneg F G).eq_or_lt with h₁ | h₁
  · obtain rfl := eq_of_chainDist_eq_zero h₁.symm
    simp [chainDist_self]
  rcases (chainDist_nonneg G H).eq_or_lt with h₂ | h₂
  · obtain rfl := eq_of_chainDist_eq_zero h₂.symm
    simp [chainDist_self]
  exact chainDist_triangle F G H h₁ h₂

instance : MetricSpace (ImportedChain L) where
  dist := chainDist
  dist_self := chainDist_self
  dist_comm := chainDist_comm
  dist_triangle := chainDist_triangle2
  eq_of_dist_eq_zero := eq_of_chainDist_eq_zero

theorem dist_eq_sqrt_shiftOverlap (F G : ImportedChain L) :
    dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftOverlap F G r + shiftOverlap G F r)) := rfl

theorem exists_joint_measure (F G : ImportedChain L) :
    ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftValuedLattice.rank L) ∧
    (∀ r, shiftOverlap F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, shiftOverlap G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  obtain ⟨μ, h⟩ := exists_law F G
  exact ⟨μ, h.mass, h.pairing_eq_of_comparable, h.reverse_overlap_eq_integral, h.chainDist_sq_eq_integral⟩

theorem integrableOn_pair (F G : ImportedChain L) : IntegrableOn (shiftOverlap F G) (Set.Ioi 0) :=
  integrableOn_shiftOverlap F G

theorem dist_map_le (F G : ImportedChain L) : ValuedLattice.dist2 F.pt G.pt ≤ √(ShiftValuedLattice.rank L) * dist F G :=
  dist_pt_le_sqrt_rank_mul_chainDist F G

theorem continuous_volume : Continuous (volume3 : ImportedChain L → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √(ShiftValuedLattice.rank L)) fun F G => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact (ValuedLattice.abs_val_sub_le_valDist _ _).trans (dist_map_le F G)).continuous

private theorem shift_overlap_shift (s r : ℝ) (F G : ImportedChain L) :
    shiftOverlap (F.shift s) (G.shift s) r = shiftOverlap F G r := by
  simp only [shiftOverlap, shifted_point_eq, ShiftValuedLattice.shift_comm r s, ShiftValuedLattice.rel_shift_shift]

theorem dist_shift_shift (s : ℝ) (F G : ImportedChain L) : dist (F.shift s) (G.shift s) = dist F G := by
  show chainDist _ _ = chainDist _ _
  simp only [chainDist, shift_overlap_shift]

theorem dist_shift_sq (s : ℝ) (F G : ImportedChain L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.volume3 - G.volume3) + s ^ 2 * ShiftValuedLattice.rank L :=
  chainDist_shift_sq s F G

theorem dist_sq_div_two_eq_integrals (F H : ImportedChain L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftValuedLattice.shift β F.pt)) := by
  have e : ∀ r, shiftOverlap F H r =
      val (ShiftValuedLattice.shift (-r) F.pt) - val (H.pt ⊓ ShiftValuedLattice.shift (-r) F.pt) := fun r => by
    rw [shiftOverlap, ← ShiftValuedLattice.rel_shift_shift (-r), ShiftValuedLattice.shift_neg_shift2, ValuedLattice.rel, inf_comm]
  rw [show dist F H = chainDist F H from rfl, chainDist_sq_eq_integral,
    integral_add (integrableOn_shiftOverlap F H) (integrableOn_shiftOverlap H F)]
  simp only [e]
  rw [integral_comp_neg_Ioi (f := fun β => val (ShiftValuedLattice.shift β F.pt) -
    val (H.pt ⊓ ShiftValuedLattice.shift β F.pt)), neg_zero]
  simp only [shiftOverlap, ValuedLattice.rel]
  ring

theorem dist_le_of_mutual_shift_le {F G : ImportedChain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftValuedLattice.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftValuedLattice.shift δ F.pt) : dist F G ≤ δ * √(ShiftValuedLattice.rank L) :=
  chainDist_le_of_overlaps_zero hδ (ValuedLattice.rel_eq_zero_of_le h₁) (ValuedLattice.rel_eq_zero_of_le h₂)

variable {L' : Type*} [Lattice L'] [ShiftValuedLattice L']

theorem isometry_mapChain (f : L → L') (hi hWitness hs hb) : Isometry (mapChain f hi hWitness hs hb) :=
  Isometry.of_dist_eq fun F G => by
    have e : ∀ (A B : ImportedChain L) r,
        shiftOverlap (mapChain f hi hWitness hs hb A) (mapChain f hi hWitness hs hb B) r = shiftOverlap A B r := fun A B r => by
      simp only [shiftOverlap, mapChain, ValuedLattice.rel, ← hs, ← hi, hWitness]
    show chainDist _ _ = chainDist _ _
    simp only [chainDist, e]
end ImportedChain

end AuxiliaryTheory
