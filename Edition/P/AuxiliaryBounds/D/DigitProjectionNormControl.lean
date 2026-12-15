/- Reading edition
Splits a prime power residue into independent digit and prefix components and uses
cancellation along opposite filtrations to bound the stabilizer projection of a controlled
approximation.
-/

module
public import P.AuxiliaryBounds.P.PrefixPartitionSumsAndGrowthFunctions
import P.PrimeCoordinates.I.IndependenceAndDeterminacy
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.AuxiliaryBounds.B.BoxSumAndNondegeneratePairLemmas
import P.PrimeCoordinates.R.RenamingGroupFixedProjection

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.PeriodBound
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates

section DisjointCopySystem
variable {Γ Δ : Type}

private theorem indep_shifted_prefix {Z : SampleDomain → Γ} {familySeq : ℕ → SampleDomain → Δ} {g : ℕ → RenamingGroup} (h : IndependentCopiesOver Z familySeq g)
    (N : ℕ) : Indep (fun ω (l : Fin (N + 1)) => familySeq l ω) Z := by
  induction N with
  | zero =>
    refine (EquivariantIndependence.indep_fst_of_indep_pair (h.ind 0)).mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    rw [Fin.fin_one_eq_zero l]
    exact e
  | succ N ih =>
    refine ((h.ind (N + 1)).box_assoc2 ih.symm).2.symm.mono (fun _ _ e => funext fun l => ?_)
      fun _ _ e => e
    refine Fin.lastCases ?_ (fun l => ?_) l
    exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) l]

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] [Fintype Δ]

theorem norm_stabilizer_proj_le_of_controlled_approx {Z : SampleDomain → Γ} {e : SampleDomain → Δ} (he : Uniform2 e) (ind : Indep e Z) {Ξ x a b : W.M.F}
    (hOpposite6 : Invariant2 Z Ξ) (hx : Invariant2 (pair2 Z e) x) (hN : InFixedPolar a) (ha : Invariant2 e a) (hb : Invariant2 Z b)
    (controlled_approx_of_same_point : ControlledApprox Ξ x (a ⊞₂ b))
    (of_equiv2 : ∀ {Θ : Type} (V : SampleDomain → Θ), Indep V Z →
      ∃ targetElement, Filtration2.IsOpposite Ξ targetElement ∧ Filtration2.CancelsOnSteps Ξ targetElement b ∧ ∀ y, Invariant2 V y → Filtration2.CancelsOnSteps Ξ targetElement y) :
    norm2 (stabilizerProj Z x) ≤ norm2 b := by
  obtain ⟨familySeq, g, rfl, h⟩ := EventMeasure.exists_shift_sequence_of_indep he ind
  have ly := (independent_copy_average_limits h (EventMeasure.fixed_box (ha.mono (EquivariantIndependence.snd_factors_through_pair Z _))
    (hb.mono (EquivariantIndependence.fst_factors_through_pair _ (familySeq 0))))).2
  rw [proj_box_eq_of_indep ind (fun _ _ e => e) hN ha hb, EventMeasure.stabilizer_proj_eq_of_fixed2 hb] at ly
  have bound := EvalBounds.norm_sq_add_asymptotic_dist_sq_le_of_limit (Ξ := Ξ) (independent_copy_average_limits h hx).2 ly fun N => by
    obtain ⟨targetElement, o, hLevelSpec, hLevelEq⟩ := of_equiv2 _ (indep_shifted_prefix h N)
    refine ⟨Ξ, targetElement, o, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smul_box2, hb _ (h.keep i)]
      refine (DigitPartitions.flat_cancels_on_steps o).box _ (hLevelEq _ ?_) _ hLevelSpec
      have hSmulMem : Invariant2 (familySeq i) (g i • a) := by simpa only [h.move] using ha.smul (g i)
      exact hSmulMem.mono fun ω ω' e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [ControlledApprox, ← hOpposite6 _ (h.keep i), EvalBounds.asymptotic_dist_smul_renaming]
      exact controlled_approx_of_same_point
  nlinarith [normOf_nonneg (stabilizerProj Z x), normOf_nonneg b, sq_nonneg (asymptoticDist Ξ (stabilizerProj Z x) b)]

end DisjointCopySystem

section Top
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))}

private theorem digit_prefix_pair_injective :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (slotCompression p j x, reduce2 p j x) := fun x y e =>
  DigitPartitionGeometry.eq_of_digits_eq fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (DigitPartitionGeometry.reduce_eq_iff_low_digits_eq j.le_succ).1 (congrArg Prod.snd e) i hi
    · exact congrArg Prod.fst e

private theorem digit_prefix_pair_bijective :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (slotCompression p j x, reduce2 p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨digit_prefix_pair_injective, by simp only [Fintype.card_prod, ZMod.card, pow_succ, mul_comm]⟩

theorem indep_slot_compression_reduction (hL : Uniform2 L) : Indep (slotCompression p j ∘ L) (reduce2 p j ∘ L) :=
  EvalBounds.indep_of_nondegenerate_pair (DigitPartitionGeometry.nondegenerate_comp_bijective hL digit_prefix_pair_bijective)

theorem determined_by_reduction_slot_compression (L : SampleDomain → ZMod (p ^ (j + 1))) :
    determinedBy L (pair2 (reduce2 p j ∘ L) (slotCompression p j ∘ L)) :=
  fun _ _ e => digit_prefix_pair_injective (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem prefix_partition_sum_fixed_by_reduction (hL : Uniform2 L) : Invariant2 (reduce2 p j ∘ L) (prefixPartitionSum W (j + 1) L) :=
  (stabilizer_fixed_closed_subcone _).1.coneSum fun i hi => (partitionElement_fixedByStabilizer (hL.1.comp _)).mono fun _ _ e => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa only [Function.comp, reduce_reduce hi j.le_succ] using congrArg (reduce2 p i) e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem weighted_digit_sum_succ2 (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) :
    digitWeightedSum D (j + 1) γ L = D.digitCone (γ j) (slotCompression p j ∘ L) ⊞₂ digitWeightedSum D j γ (reduce2 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (DigitPartitionGeometry.nondegenerate_digit_family hL)
  unfold digitWeightedSum
  rw [DigitPartitionGeometry.box_sum_range_succ flat fun i hi => mem (γ i) ⟨i, hi⟩ (hγ i), box_comm]
  refine congrArg _ (DigitPartitions.finsetBoxSum_congr fun i hi => congrArg _ (funext fun ω => ?_))
  exact (digit_reduce (Finset.mem_range.1 hi) j.le_succ _).symm

theorem exists_opposite_orthogonal_on (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) {Θ : Type} (V : SampleDomain → Θ)
    (hV : Indep V (reduce2 p j ∘ L)) : ∃ targetElement, Filtration2.IsOpposite (prefixPartitionSum W (j + 1) L) targetElement ∧
      Filtration2.CancelsOnSteps (prefixPartitionSum W (j + 1) L) targetElement (digitWeightedSum D j γ (reduce2 p j ∘ L)) ∧
      ∀ y, Invariant2 V y → Filtration2.CancelsOnSteps (prefixPartitionSum W (j + 1) L) targetElement y := by
  obtain ⟨I, hI⟩ := hV.1.pair2 hV.2.1
  obtain ⟨d, J, hIJ, hd, dep⟩ := EventMeasure.exists_nondegenerate_disjoint_support (ZMod p) I
  have hDep := indep_of_disjoint_supports dep hI hIJ.symm
  let f := (Equiv.ofBijective _ (digit_prefix_pair_bijective (p := p) (j := j))).symm
  let L' := fun ω => f (d ω, reduce2 p j (L ω))
  have low : reduce2 p j ∘ L' = reduce2 p j ∘ L := funext fun ω => congrArg Prod.snd (f.symm_apply_apply _)
  have hL' : Uniform2 L' := EvalBounds.nondegenerate_comp_equiv
    (nondegenerate_pair_iff.2 ⟨hd, hL.comp (balanced_reduce j.le_succ), EquivariantIndependence.indep_snd_of_indep_pair hDep⟩) f
  have hIndep : Indep L' V :=
    ((hDep.box_assoc2 hV).2.mono (EquivariantIndependence.factors_through_self V) (EquivariantIndependence.determined_comp f _)).symm
  obtain ⟨B, hB, off⟩ := hL'.exists_representative_of_blocks hIndep
  obtain ⟨o, -, -, hOpposite, hCancel⟩ := prefix_sum_opposite_and_cancellation (D := D) hL' hB
  have hPrefixSumEq : prefixPartitionSum W (j + 1) L' = prefixPartitionSum W (j + 1) L := by
    rw [(prefix_partition_sum_succ (W := W) hL').2, (prefix_partition_sum_succ (W := W) hL).2, low]
  rw [← hPrefixSumEq, ← low]
  refine ⟨_, o, ?_, fun y hy => hCancel y (hy.agreeOff off)⟩
  rw [show digitWeightedSum D j γ (reduce2 p j ∘ L') = _ from weighted_digit_sum_up_eq_zero_extend j.le_succ hγ hL']
  exact hOpposite _ fun i => by split_ifs; exacts [hγ i, isAdmissibleWeight.const 0]

theorem norm_stabilizer_proj_le_weighted_digit_sum (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) {x : W.M.F} (hx : Invariant2 L x)
    (controlled_approx_of_same_point : ControlledApprox (prefixPartitionSum W (j + 1) L) x (digitWeightedSum D (j + 1) γ L)) :
    norm2 (stabilizerProj (reduce2 p j ∘ L) x) ≤ norm2 (digitWeightedSum D j γ (reduce2 p j ∘ L)) := by
  have he : Uniform2 (slotCompression p j ∘ L) := DigitPartitionGeometry.nondegenerate_slot_pair hL j.lt_succ_self
  obtain ⟨𝒦, -, mem, hFlatSpec, -⟩ := D.flat (DigitPartitionGeometry.nondegenerate_digit_family hL)
  rw [weighted_digit_sum_succ2 hγ hL] at controlled_approx_of_same_point
  exact norm_stabilizer_proj_le_of_controlled_approx he (indep_slot_compression_reduction hL) (prefix_partition_sum_fixed_by_reduction hL) (hx.mono (determined_by_reduction_slot_compression L))
    (hFlatSpec _ (mem (γ j) ⟨j, j.lt_succ_self⟩ (hγ j))).1 ((D.eqv _ (hγ j)).perm_apply_eq_of_fixes_torsion he)
    ((equivariant_polar_weighted_digit_sum hγ).eqv.perm_apply_eq_of_fixes_torsion (hL.comp (balanced_reduce j.le_succ))) controlled_approx_of_same_point
    fun V hV => exists_opposite_orthogonal_on hγ hL V hV

end Top

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.PeriodBound
