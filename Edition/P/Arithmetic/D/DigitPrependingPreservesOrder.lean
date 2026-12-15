/- Reading edition
Uses the line decomposition and independence of the first digit and tail to show that
scaled digit prepending preserves symmetry, partition bounds and order.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.I.IndependentDigitPartitionDecomposition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {j : ℕ}

private theorem linePoint_one {m : ℕ} (E₁ E₂ : SampleDomain → ZMod m) : linearCombo E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [linearCombo]

private theorem linePoint_zero2 {m : ℕ} (E₁ E₂ : SampleDomain → ZMod m) : linearCombo E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [linearCombo]

private theorem slot_compression_down_nondegenerate_indep2 {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    Uniform2 (slotCompression p 0 ∘ L) ∧ Uniform2 (down3 p j ∘ L) ∧ Indep (slotCompression p 0 ∘ L) (down3 p j ∘ L) :=
  nondegenerate_pair_iff.1 (nondegenerate_comp_bijective hL (digit_zero_down_bijective j))

private theorem symmetric_pre {c : ℝ≥0} {x : LevelFunction W j} (hx : EquivariantPolarFamily x) : EquivariantPolarFamily (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := slot_compression_down_nondegenerate_indep2 hL
  · simp only [pre]
    rw [smul_box2, smul_comm, smul_partitionElement g e.1, hx.eqv g _ L₁]
    rfl
  · exact (invariantPart_and_polar_box_of_indep ind ((polar_partitionElement e.1).smul c) ((stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer e.1)) (hx.eqv.perm_apply_eq_of_fixes_torsion L₁)).2
      (hx.outputNode _ L₁)

omit [W.IsDense] in
private theorem symmetric_smul_partition (c : ℝ≥0) : EquivariantPolarFamily fun E : SampleDomain → ZMod (p ^ j) => c • partitionValue W E :=
  ⟨fun g E hE => by rw [smul_comm, smul_partitionElement g hE.1], fun _ hE => (polar_partitionElement hE.1).smul c⟩

omit [W.IsDense] in
private theorem pre_smul_partition (c : ℝ≥0) {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    pre c (fun E : SampleDomain → ZMod (p ^ j) => c • partitionValue W E) L = c • partitionValue W L := by
  have split : partitionValue W L = partitionValue W (slotCompression p 0 ∘ L) ⊞₂ partitionValue W (down3 p j ∘ L) :=
    (partitionElement_eq_of_refines (fun _ _ e => (digit_zero_down_bijective j).1 e) (determined_comp (fun y => (slotCompression p 0 y, down3 p j y)) L)).trans
      (partitionElement_pair_of_indep (slot_compression_down_nondegenerate_indep2 hL).2.2).1
  simp only [pre]
  rw [split, smul_box]

private theorem pre_mono (hLineDecomposition : PreLineDecomposition) {c : ℝ≥0} {x x' : LevelFunction W j} (hx : EquivariantPolarFamily x) (hF : Le x fun E => c • partitionValue W E)
    (hx' : EquivariantPolarFamily x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := hLineDecomposition hx hF hx' L L' hL 1
  have zero := hLineDecomposition hx hF hx' L L' hL 0
  rw [linePoint_one, linePoint_one, h _ _ (nondegenerate_pair_comp_balanced hL (balanced_down j) (balanced_down j))] at one
  rw [linePoint_zero2, linePoint_zero2] at zero
  rw [one, zero]

theorem pre_bounds_of_addition (hPreLineDecomposition : PreLineDecomposition) : PreTransformBounds := by
  intro p _ _ W _ j c x hx hF
  refine ⟨symmetric_pre hx, fun L L' hL => ?_, fun x' hx' h => pre_mono hPreLineDecomposition hx hF hx' h⟩
  have := pre_mono hPreLineDecomposition hx hF (symmetric_smul_partition c) hF L L' hL
  rwa [pre_smul_partition c (nondegenerate_pair_iff.1 hL).2.1] at this

end ArithmeticCore.E.PreliminaryApproximation
