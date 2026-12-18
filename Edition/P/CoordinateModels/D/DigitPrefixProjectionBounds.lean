/- Reading edition
Averaging independent copies bounds stabilizer projections under controlled approximation and
opposite cancellation. The prefix projection at depth j is bounded in norm by the j-digit sum.
-/

module
public import P.PrimeCoordinates.D.DigitFiltrationsAndGrowthFunctions
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts
import P.PrimeCoordinates.I.IndependentDigitPartitionDecomposition
import P.PrimeCoordinates.B.BoxSumsAndControlledApproximation
import P.PrimeCoordinates.B.BarycenterLimitsAndIndependentLabels
import P.PrimeCoordinates.R.RenamingOrbitsAndStabilizerProjections

@[expose] public section
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.DigitShearGeometry
open MetricCone PrimeCoordinates

section DisjointCopySystem
variable {Γ Δ : Type}

private theorem indep_initial_copies {Z : SampleDomain → Γ} {copies : ℕ → SampleDomain → Δ} {g : ℕ → RenamingGroup} (h : IndependentCopiesOver Z copies g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => copies l ω) Z := by
  induction N with
  | zero => exact (EquivariantIndependence.indep_fst_of_indep_pair (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (copies (N + 1)) (pair2 (fun ω (l : Fin (N + 1)) => copies l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.pair_reassoc ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] [Fintype Δ]

theorem norm_projection_le_of_controlled_approx {Z : SampleDomain → Γ} {e : SampleDomain → Δ} (he : Uniform2 e) (ind : Indep e Z) {Ξ x a b : W.M.F} (hInvXi : Invariant2 Z Ξ)
    (hx : Invariant2 (pair2 Z e) x) (hN : InFixedPolar a) (ha : Invariant2 e a) (hb : Invariant2 Z b) (hApprox : ControlledApprox Ξ x (a ⊞₂ b))
    (hOppositeCancel : ∀ {Θ : Type} (V : SampleDomain → Θ), Indep V Z →
      ∃ targetFiltration, Filtration2.IsOpposite Ξ targetFiltration ∧ Filtration2.CancelsOnSteps Ξ targetFiltration b ∧ ∀ y, Invariant2 V y → Filtration2.CancelsOnSteps Ξ targetFiltration y) : norm2 (stabilizerProj Z x) ≤ norm2 b := by
  obtain ⟨copies, g, rfl, hCopies⟩ := EventMeasure.exists_independent_copies_over he ind
  have hFirstPart := (independent_copy_average_limits hCopies hx).2
  have hSecondPart := (independent_copy_average_limits hCopies (EventMeasure.fixed_box (ha.mono (EquivariantIndependence.snd_factors_through_pair Z _)) (hb.mono (EquivariantIndependence.fst_factors_through_pair Z _)))).2
  rw [proj_box_eq_of_indep ind (EquivariantIndependence.factors_through_self Z) hN ha hb, EventMeasure.stabilizer_proj_eq_of_fixed2 hb] at hSecondPart
  have d3 := WeightedDigitApproximation.norm_sq_add_asymptoticDist_sq_le (Ξ := Ξ) hFirstPart hSecondPart fun N => by
    obtain ⟨targetFiltration, hIsOpp, hCancelB, keep⟩ := hOppositeCancel _ (indep_initial_copies hCopies N)
    refine ⟨Ξ, targetFiltration, hIsOpp, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smul_box2, hb _ (hCopies.keep i)]
      refine (DigitPartitions.isBoxCone_cancels_on_steps hIsOpp).box _ (keep _ ?_) _ hCancelB
      exact (hCopies.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [ControlledApprox, ← hInvXi _ (hCopies.keep i), WeightedDigitApproximation.asymptoticDist_rename]
      exact hApprox
  exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end DisjointCopySystem

section Top
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))}

theorem indep_last_digit_prefix (hL : Uniform2 L) : Indep (basePDigit p j ∘ L) (reduce2 p j ∘ L) :=
  (DigitPartitionGeometry.indep_digits_of_disjoint hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (DigitPartitionGeometry.digit_determinedBy_of_mem (by simp))
    (DigitPartitionGeometry.determinedBy_digits_of_eq fun _ _ e => (DigitPartitionGeometry.reduce_eq_iff_low_digits_eq j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem determinedBy_prefix_last_digit (L : SampleDomain → ZMod (p ^ (j + 1))) : determinedBy L (pair2 (reduce2 p j ∘ L) (basePDigit p j ∘ L)) :=
  fun _ _ e => DigitPartitionGeometry.eq_of_digits_eq fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (DigitPartitionGeometry.reduce_eq_iff_low_digits_eq j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem prefixPartitionSum_fixedByPrefix (hL : Uniform2 L) : Invariant2 (reduce2 p j ∘ L) (prefixPartitionSum W (j + 1) L) :=
  (stabilizer_fixed_closed_subcone _).1.coneSum fun i hi => (partitionElement_fixedByStabilizer (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← reduce_reduce le j.le_succ, ← reduce_reduce le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem weightedDigitSum_succ (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) :
    weightedDigitConeSum D (j + 1) γ L = D.weightedSupport (γ j) (basePDigit p j ∘ L) ⊞₂ weightedDigitConeSum D j γ (reduce2 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (DigitPartitionGeometry.nondegenerate_digit_family hL)
  rw [weightedDigitConeSum, DigitPartitionGeometry.box_sum_range_succ flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), box_comm]
  refine congrArg _ (DigitPartitions.finsetBoxSum_congr fun i hi => congrArg _ (funext fun ω => ?_))
  exact (digit_reduce (Finset.mem_range.1 hi) j.le_succ _).symm

theorem exists_opposite_orthogonal_on (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) {Θ : Type} (V : SampleDomain → Θ)
    (hV : Indep V (reduce2 p j ∘ L)) : ∃ targetFiltration, Filtration2.IsOpposite (prefixPartitionSum W (j + 1) L) targetFiltration ∧
      Filtration2.CancelsOnSteps (prefixPartitionSum W (j + 1) L) targetFiltration (weightedDigitConeSum D j γ (reduce2 p j ∘ L)) ∧ ∀ y, Invariant2 V y → Filtration2.CancelsOnSteps (prefixPartitionSum W (j + 1) L) targetFiltration y := by
  obtain ⟨e, he, ind⟩ := exists_uniform_indep (ZMod p) (hV.2.1.pair2 hV.1)
  obtain ⟨g, move, keep⟩ := EquivariantIndependence.exists_renaming_fixing_of_indep (DigitPartitionGeometry.nondegenerate_digit hL j.lt_succ_self) he (indep_last_digit_prefix hL) (EquivariantIndependence.indep_fst_of_indep_pair ind)
  have hL' := hL.rename2 g
  have low : reduce2 p j ∘ rename2 g L = reduce2 p j ∘ L := keep
  have top : basePDigit p j ∘ rename2 g L = e := move
  have hRenamedIndep : Indep (rename2 g L) V := (ind.pair_reassoc hV.symm).1.mono
    (fun _ _ e => determinedBy_prefix_last_digit (rename2 g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.exists_representative_of_blocks hRenamedIndep
  obtain ⟨hOpp, -, -, hCancelSum, hCancel⟩ := digit_sums_opposite_and_cancel (D := D) hL' hB
  have hPrefixSumInvariant : prefixPartitionSum W (j + 1) (rename2 g L) = prefixPartitionSum W (j + 1) L := by
    rw [← prefix_partition_sum_equivariant _ g L hL, prefixPartitionSum_fixedByPrefix hL g keep]
  rw [hPrefixSumInvariant] at hOpp hCancelSum hCancel
  refine ⟨_, hOpp, ?_, fun y hy => hCancel y (hy.isAdapted_of_localOffBlock off)⟩
  have up : weightedDigitConeSum D j γ (reduce2 p j ∘ rename2 g L) = _ := weighted_digit_sum_up j.le_succ hγ hL'
  rw [← low, up]
  refine hCancelSum _ fun i => ?_
  split_ifs
  exacts [hγ i, isAdmissibleWeight.const 0]

theorem norm_prefix_stabilizerProj_le (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hL : Uniform2 L) {x : W.M.F} (hx : Invariant2 L x)
    (hApprox : ControlledApprox (prefixPartitionSum W (j + 1) L) x (weightedDigitConeSum D (j + 1) γ L)) :
    norm2 (stabilizerProj (reduce2 p j ∘ L) x) ≤ norm2 (weightedDigitConeSum D j γ (reduce2 p j ∘ L)) := by
  have top := DigitPartitionGeometry.nondegenerate_digit hL j.lt_succ_self
  rw [weightedDigitSum_succ hγ hL] at hApprox
  exact norm_projection_le_of_controlled_approx top (indep_last_digit_prefix hL) (prefixPartitionSum_fixedByPrefix hL) (hx.mono (determinedBy_prefix_last_digit L)) ((D.equivariantPolarFamily (hγ j)).inFixedPolar _ top)
    ((D.eqv _ (hγ j)).invariant_of_uniform top) ((weighted_digit_sum_symmetric hγ).eqv.invariant_of_uniform (hL.comp (balanced_reduce j.le_succ))) hApprox
    (exists_opposite_orthogonal_on hγ hL)
end Top

end AuxiliaryTheory.CoordinateModels.DigitShearGeometry
