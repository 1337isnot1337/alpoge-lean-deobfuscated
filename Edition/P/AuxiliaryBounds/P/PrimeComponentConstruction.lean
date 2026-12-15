/- Reading edition
Proves that residue and modular pairs are determined by the original variables and inherit
locality and independence. Prime components are shown to be fixed and polar. Norm,
support-weight, and logarithmic cardinality bounds are combined for them.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusPrimeData
public import P.AuxiliaryBounds.C.CompositeResiduePartitionIdentity
public import P.AuxiliaryBounds.S.ShellStepPrimeComponents
public import P.AuxiliaryBounds.W.WeightedModulusCardinalityBounds
public import P.AuxiliaryBounds.M.MixedRowEntropyAndStabilizers
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
public import P.AuxiliaryBounds.F.FirstMomentOfBoxSums
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace CompositeModulusData
variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) {X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus}

theorem residuePair_determinedBy (p : Place2 L) (i : κ × Fin D.N) : determinedBy (D.residuePair2 X p i) (X i) := by
  intro o o' h
  simp only [residuePair2, coarseLift, fineDigits, Setup2.galoisIntegerLift, h]

theorem modularPair_determinedBy (i : κ × Fin D.N) : determinedBy (D.modularPair X i) (X i) := by
  intro o o' h
  simp only [modularPair, coarseLift, fineDigits, Setup2.galoisIntegerLift, h]

theorem residuePair_family_determinedBy (p : Place2 L) : determinedBy (fun o i => D.residuePair2 X p i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.residuePair_determinedBy p i o o' (congrFun h i)

theorem modularPair_family_determinedBy : determinedBy (fun o i => D.modularPair X i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.modularPair_determinedBy i o o' (congrFun h i)

theorem nondegenerate_split (hX : Uniform2 fun o i => X i o) : (∀ i, Uniform2 (X i)) ∧ mutuallyIndep X := nondegenerate_family_iff.mp hX

theorem loc_residuePair (hX : Uniform2 fun o i => X i o) (p : Place2 L) (i : κ × Fin D.N) : Loc (D.residuePair2 X p i) :=
  ((D.nondegenerate_split hX).1 i).1.of_determined (D.residuePair_determinedBy p i)

theorem indep_residuePair (hX : Uniform2 fun o i => X i o) (p : Place2 L) : mutuallyIndep (D.residuePair2 X p) :=
  ZeroEstimates.mutuallyIndep.of_determinedBy (D.nondegenerate_split hX).2 (D.residuePair_determinedBy p)

theorem loc_modularPair_family (hX : Uniform2 fun o i => X i o) : Loc fun o i => D.modularPair X i o :=
  Loc.stack fun i => ((D.nondegenerate_split hX).1 i).1.of_determined (D.modularPair_determinedBy i)

open Classical in
theorem primeComponent_inFixedPolar (hX : Uniform2 fun o i => X i o) (p : Place2 L) : InFixedPolar (D.primeComponent X p) := by
  unfold primeComponent
  split_ifs
  · exact admissibleDefect.in_fixed_polar_mix_rows w.toLocalExpansionData _ _ (D.indep_residuePair hX p) (D.loc_residuePair hX p)
  · exact (polar_partitionElement (D.loc_modularPair_family hX)).smul _

open Classical in
theorem primeComponent_fixedByStabilizer (hX : Uniform2 fun o i => X i o) (p : Place2 L) : Invariant2 (fun o i => X i o) (D.primeComponent X p) := by
  unfold primeComponent
  split_ifs
  · exact (admissibleDefect.mixRows_fixedByStabilizer w.toLocalExpansionData _ _ (D.loc_residuePair hX p)).mono (D.residuePair_family_determinedBy p)
  · exact AuxiliaryTheory.PrimeCoordinates.EventMeasure.fixed_smul ((partitionElement_fixedByStabilizer (D.loc_modularPair_family hX)).mono D.modularPair_family_determinedBy) _

open Classical in
theorem primeComponent_regular (hX : Uniform2 fun o i => X i o) (p : Place2 L) : InAdaptedPathRange w.toLocalExpansionData (D.primeComponent X p) := by
  unfold primeComponent
  split_ifs
  · exact admissibleDefect.mix_rows_admissible w.toLocalExpansionData _ _ (D.indep_residuePair hX p) (D.loc_residuePair hX p)
  · exact (partition_element_output (D.loc_modularPair_family hX)).smul _

theorem boundedGraph_properties (hX : Uniform2 fun o i => X i o) :
    (D.jointPartitionElement X).mean2 = 0 ∧ InFixedPolar (D.jointPartitionElement X) ∧ Invariant2 (fun o i => X i o) (D.jointPartitionElement X) :=
  ⟨(polar_partitionElement (D.loc_modularPair_family hX)).mean2, polar_partitionElement (D.loc_modularPair_family hX), (partitionElement_fixedByStabilizer (D.loc_modularPair_family hX)).mono D.modularPair_family_determinedBy⟩


theorem one_le_beta2 : 1 ≤ D.g.β := (one_le_pow₀ D.one_le_radius2).trans D.hRPowLeBeta

theorem two_le_T : (2 : ℝ) ≤ D.sc.T := by
  have h : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  exact h.trans D.hLogQBound5

theorem beta_mul_T_pos : 0 < D.g.β * D.sc.T := mul_pos (by linarith [D.one_le_beta2]) (by linarith [D.two_le_T])

theorem log_card_le_z : Real.log (Fintype.card (ResidueVector w.D commonModulus)) ≤ D.z := by
  have h : Real.log (Fintype.card (ResidueVector w.D commonModulus)) = (Fintype.card w.D : ℝ) * Real.log commonModulus := by
    show Real.log (Fintype.card (w.D → ZMod commonModulus)) = _
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  rw [h]; exact D.hCardMulLogQLeZ

theorem z_nonneg : 0 ≤ D.z := by
  have h : (1 : ℝ) ≤ Fintype.card (ResidueVector w.D commonModulus) := by exact_mod_cast Fintype.card_pos
  exact (Real.log_nonneg h).trans D.log_card_le_z

open Classical in
theorem norm_primeComponent_le (hX : Uniform2 fun o i => X i o) {p : Place2 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    norm2 (D.primeComponent X p) ≤ min (D.primeWeight3 p) (D.g.β * D.sc.T) * Real.sqrt (Fintype.card κ * D.N * D.z) := by
  set m := min (D.primeWeight3 p) (D.g.β * D.sc.T) with hm
  have hz := D.z_nonneg
  have hcard : (Fintype.card (κ × Fin D.N) : ℝ) = Fintype.card κ * D.N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hA : 0 ≤ (Fintype.card κ : ℝ) * D.N * D.z := by positivity
  have hsq : (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
    rw [mul_pow, Real.sq_sqrt hA]
  have hHeightLe : ∀ i, H (X i) ≤ D.z := fun i => by
    rw [((D.nondegenerate_split hX).1 i).H]; exact D.log_card_le_z
  by_cases hP : p ∈ D.Ps
  · have hm0 : 0 ≤ m := le_min (by simp only [primeWeight3, if_pos hP]; exact D.hSupWeightNonneg p) D.beta_mul_T_pos.le
    have hs : ∀ i : κ × Fin D.N, ((D.s i.1 p).toNNReal : ℝ) ≤ m := fun i => by
      rw [Real.coe_toNNReal']
      refine max_le (le_min ?_ ?_) hm0
      · simp only [primeWeight3, if_pos hP]; exact D.hLeSupWeight _ _
      · rcases D.hWeightRange i.1 p with h | h
        · rw [h]; exact D.beta_mul_T_pos.le
        · exact h.2
    have key : norm2 (D.primeComponent X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [primeComponent, if_pos hP]
      rw [admissibleDefect.norm_sq_mix_rows w.toLocalExpansionData _ _ (D.indep_residuePair hX p) (D.loc_residuePair hX p)]
      calc ∑ i, ((D.s i.1 p).toNNReal : ℝ) ^ 2 * H (D.residuePair2 X p i)
          ≤ ∑ _i : κ × Fin D.N, m ^ 2 * D.z := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : H (D.residuePair2 X p i) ≤ D.z :=
              (entropy_le_of_measurable ((D.nondegenerate_split hX).1 i).1 (D.residuePair_determinedBy p i)).trans (hHeightLe i)
            exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hs i) 2) h1 (entropy_nonneg _) (sq_nonneg _)
        _ = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by positivity) two_ne_zero).1 key
  · have hQ : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hP
    have ha₂ : 0 ≤ D.a₂ := (div_nonneg (by linarith [D.one_le_beta2]) (by linarith [D.two_le_T])).trans D.hATwoLower
    have hMEq : m = D.a₂ := by
      simp only [hm, primeWeight3, if_neg hP, if_pos hQ]; exact min_eq_left D.hATwoUpper
    have key : norm2 (D.primeComponent X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [primeComponent, if_neg hP]
      rw [MetricCone.normOf_smul, mul_pow, jointPartitionElement, normFromZero_partitionElement_sq (D.loc_modularPair_family hX), Real.coe_toNNReal _ ha₂, hMEq]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc H (fun o i => D.modularPair X i o) ≤ H (fun o i => X i o) := entropy_le_of_measurable (hX.1) D.modularPair_family_determinedBy
        _ = (Fintype.card (κ × Fin D.N) : ℝ) * Real.log (Fintype.card (ResidueVector w.D commonModulus)) := by
            rw [hX.H, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
        _ ≤ (Fintype.card (κ × Fin D.N) : ℝ) * D.z :=
            mul_le_mul_of_nonneg_left D.log_card_le_z (Nat.cast_nonneg _)
        _ = Fintype.card κ * D.N * D.z := by rw [hcard]
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by rw [hMEq]; positivity) two_ne_zero).1 key

open Classical in
theorem supportWeight_le_sum (hX : Uniform2 fun o i => X i o) :
    w.supportWeight (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * (min (D.primeWeight3 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)) :=
  supportWeight_localPointOfFamily_le (D.primeComponent X) _ fun p hp => by
    rw [center_eq_self_of_firstMoment_zero (D.primeComponent_inFixedPolar hX p).mean2]
    exact D.norm_primeComponent_le hX hp

open Classical in
theorem primeComponent_eq_reduced_sum (hX : Uniform2 fun o i => X i o) {p : Place2 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    coneSum Finset.univ (fun i : κ × Fin D.N => (D.hComm4 i.1 p).toNNReal • partitionValue w.W (fun o =>
      (Ideal.Quotient.mk (D.hCouplingError p) (w.galoisIntegerLift 1 (fun o => reduceCoords (targetModulus i.1) (X i o)) o),
        coordinateQuotient2 (D.Ω i.1) (reduceCoords (targetModulus i.1) (X i o)), highResidues (targetModulus i.1) (D.v' i.1) (X i o)))) = D.primeComponent X p :=
  CompositeResiduePartitions.residue_partition_sum_eq_local_term D hX hp

open Classical in
theorem primeComponent_eq_sigma_sum (hX : Uniform2 fun o i => X i o) {p : Place2 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    coneSum Finset.univ (fun i : κ × Fin D.N => (D.hComm4 i.1 p).toNNReal • partitionValue w.W (fun o =>
      (Ideal.Quotient.mk (D.hCouplingError p) (w.galoisIntegerLift D.σ (X i) o), coordinateQuotient2 (D.Ω i.1) (X i o), ()))) = D.primeComponent X p :=
  ShellStepIntegrals.boxSum_slotWeight_eq_primeComponent D hX hp

open Classical in
theorem weighted_log_card_le (hX : Uniform2 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ i : κ × Fin D.N, D.hComm4 i.1 p * Real.log (Nat.card (D.ResiduePair i.1)) ≤
      weightedSum8 (D.ν X) (partitionValue w.W fun o i => highResidues (targetModulus i.1) (D.v' i.1) (X i o)) +
        weightedSum8 (D.ν X) (partitionValue w.W fun o i => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o)) :=
  ModulusCountingData.weighted_log_card_le_support_sum D hX

end CompositeModulusData
end ZeroEstimates.Field.Quantitative2
