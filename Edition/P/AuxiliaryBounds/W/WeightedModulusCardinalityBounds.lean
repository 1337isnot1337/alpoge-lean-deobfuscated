/- Reading edition
Shows the chosen moduli and auxiliary valuations are nonzero, then bounds a prime-weighted
sum of log cardinalities by two weighted support sums of partition elements under a
nondegeneracy hypothesis.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusPrimeData
public import P.AuxiliaryBounds.M.MixedRowEntropyAndStabilizers
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ModulusCountingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) {X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus}

theorem moduli_ne_zero (α : κ) : D.M α ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : targetModulus α ≠ 0 := NeZero.ne _
  have h2 : commonModulus ≠ 0 := NeZero.ne _
  rw [D.hModulusProduct α] at h1
  rw [D.hQFactorization α] at h2
  simp only [CompositeModulusData.M, CompositeModulusData.N₀, ne_eq, mul_eq_zero, not_or] at h1 h2 ⊢
  tauto

theorem base_valuation_ne_zero : D.v₁ ≠ 0 := by
  intro h
  have h1 := D.hTPowLeVOne
  rw [h, Nat.cast_zero] at h1
  have : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.hundred_le_T]) c
  linarith

open Classical in
theorem weighted_log_card_le_support_sum (hX : Uniform2 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ i : κ × Fin D.N, D.hComm4 i.1 p * Real.log (Nat.card (D.ResiduePair i.1)) ≤
      weightedSum8 (D.ν X) (partitionValue w.W fun o i => highResidues (targetModulus i.1) (D.v' i.1) (X i o)) +
        weightedSum8 (D.ν X) (partitionValue w.W fun o i => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o)) := by
  haveI : NeZero w.m0 := ⟨w.reduction8.hMZeroPos3.ne'⟩
  haveI : NeZero D.v₁ := ⟨base_valuation_ne_zero D⟩
  haveI : ∀ α, NeZero (D.M α) := fun α => ⟨(moduli_ne_zero D α).1⟩
  haveI : ∀ α, NeZero (D.v' α) := fun α => ⟨(moduli_ne_zero D α).2⟩
  haveI : ∀ α, NeZero (D.v₁ * D.v' α) := fun α => ⟨mul_ne_zero (base_valuation_ne_zero D) (moduli_ne_zero D α).2⟩
  have hWEq : ∀ α, targetModulus α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.hModulusProduct α]; simp only [CompositeModulusData.M, CompositeModulusData.N₀]; ring
  have hConstantMulVEq : ∀ α, commonModulus = targetModulus α * D.v' α := D.hQFactorization
  have hXFamilyNondeg := nondegenerate_family_iff.mp hX
  have hCopySumMapEq : ∀ α (x y : ResidueVector w.D commonModulus),
      outerResidues w.m0 (D.M α) (D.v₁ * D.v' α) x = outerResidues w.m0 (D.M α) (D.v₁ * D.v' α) y →
      lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) x = lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) y ∧
        highResidues (targetModulus α) (D.v' α) x = highResidues (targetModulus α) (D.v' α) y := by
    intro α x y hxy
    have h := ker_outer_eq_ker_lowOuter_high (D := w.D) (hWEq α) (hConstantMulVEq α)
    have h' : Setoid.ker (fun x : ResidueVector w.D commonModulus =>
        (lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) x, highResidues (targetModulus α) (D.v' α) x)) x y := by
      rw [← h]; exact Setoid.ker_def.mpr hxy
    exact Prod.ext_iff.mp (Setoid.ker_def.mp h')
  have htop : ∀ i : κ × Fin D.N, Uniform2 fun o => highResidues (targetModulus i.1) (D.v' i.1) (X i o) := fun i =>
    nondegenerate_snd_of_pair (nondegenerate_low_high_pair (hWEq i.1) (hConstantMulVEq i.1) (hXFamilyNondeg.1 i))
  have hNondegEach : ∀ i : κ × Fin D.N, Uniform2 fun o => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o) := fun i =>
    nondegenerate_snd_of_pair (nondegenerate_mid_lowOuter_pair (hWEq i.1) (hConstantMulVEq i.1) (hXFamilyNondeg.1 i))
  have hcard : ∀ α, Real.log (Nat.card (D.ResiduePair α)) =
      Real.log (Fintype.card (w.D → ZMod (D.v' α))) +
        Real.log (Fintype.card ((w.D → ZMod D.v₁) × ResidueVector w.D w.m0)) := by
    intro α
    have e : Nat.card (D.ResiduePair α) = Fintype.card (w.D → ZMod (D.v' α)) *
        Fintype.card ((w.D → ZMod D.v₁) × ResidueVector w.D w.m0) := by
      rw [Nat.card_eq_fintype_card]
      simp only [CompositeModulusData.ResiduePair, ResidueVector, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      ring
    rw [e, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hLocalFamily : ∀ {Γ : κ × Fin D.N → Type} (Z : ∀ i, SampleDomain → Γ i), mutuallyIndep Z → (∀ i, Loc (Z i)) →
      (∀ i, determinedBy (D.fineDigits X i) (Z i)) → ∀ (t : κ × Fin D.N → ℝ) (p : Place2 L),
      ∑ i, t i * Real.log (Nat.card (D.ResiduePair i.1)) ≤
        (w.stageFactor p).b (partitionValue w.W fun o i => highResidues (targetModulus i.1) (D.v' i.1) (X i o))
            ((w.stageFactor p).nu2 (mixRows w.W Z fun i => (t i).toNNReal)) +
          (w.stageFactor p).b (partitionValue w.W fun o i => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o))
            ((w.stageFactor p).nu2 (mixRows w.W Z fun i => (t i).toNNReal)) := by
    intro Γ Z hDataZ hL hR t p
    have hT := admissibleDefect.entropy_sum_le_stage_pairing w.toLocalExpansionData Z (fun i => (t i).toNNReal) hDataZ hL
      (A := fun i o => highResidues (targetModulus i.1) (D.v' i.1) (X i o)) htop
      (fun i o o' h => (hCopySumMapEq i.1 _ _ (hR i o o' h)).2) p
    have hC := admissibleDefect.entropy_sum_le_stage_pairing w.toLocalExpansionData Z (fun i => (t i).toNNReal) hDataZ hL
      (A := fun i o => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o)) hNondegEach
      (fun i o o' h => (hCopySumMapEq i.1 _ _ (hR i o o' h)).1) p
    refine le_trans ?_ (add_le_add hT hC)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcard i.1, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))
  have hWeightedLogCardBound : ∀ p ∈ D.Ps ∪ D.P₂, ∑ i : κ × Fin D.N, D.hComm4 i.1 p * Real.log (Nat.card (D.ResiduePair i.1)) ≤
      (w.stageFactor p).b (partitionValue w.W fun o i => highResidues (targetModulus i.1) (D.v' i.1) (X i o)) ((w.stageFactor p).nu2 (D.primeComponent X p)) +
        (w.stageFactor p).b (partitionValue w.W fun o i => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o))
          ((w.stageFactor p).nu2 (D.primeComponent X p)) := by
    intro p hp
    by_cases hPs : p ∈ D.Ps
    · have hDataZ : mutuallyIndep (D.residuePair2 X p) := ZeroEstimates.mutuallyIndep.of_determinedBy hXFamilyNondeg.2 fun i o o' h => by
        simp only [CompositeModulusData.residuePair2, CompositeModulusData.coarseLift, CompositeModulusData.fineDigits, Setup2.galoisIntegerLift, h]
      have hR : ∀ i, determinedBy (D.fineDigits X i) (D.residuePair2 X p i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.primeComponent X p = mixRows w.W (D.residuePair2 X p) fun i => (D.hComm4 i.1 p).toNNReal := by
        simp only [CompositeModulusData.primeComponent, CompositeModulusData.hComm4, hPs, if_true]
      rw [ht]
      exact hLocalFamily _ hDataZ hDataZ.1 hR _ p
    · have hP₂ : p ∈ D.P₂ := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hPs
        · exact h
      have hDataZ : mutuallyIndep (D.modularPair X) := ZeroEstimates.mutuallyIndep.of_determinedBy hXFamilyNondeg.2 fun i o o' h => by
        simp only [CompositeModulusData.modularPair, CompositeModulusData.coarseLift, CompositeModulusData.fineDigits, Setup2.galoisIntegerLift, h]
      have hR : ∀ i, determinedBy (D.fineDigits X i) (D.modularPair X i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.primeComponent X p = mixRows w.W (D.modularPair X) fun i => (D.hComm4 i.1 p).toNNReal := by
        have e : (fun i : κ × Fin D.N => (D.hComm4 i.1 p).toNNReal) =
            D.a₂.toNNReal • (1 : κ × Fin D.N → ℝ≥0) := by
          funext i
          simp [CompositeModulusData.hComm4, hPs, hP₂]
        rw [e, ZeroEstimates.mix_rows_smul, ZeroEstimates.mix_rows_one_eq_partition_element w.W hDataZ hDataZ.1]
        simp only [CompositeModulusData.primeComponent, hPs, if_false, CompositeModulusData.jointPartitionElement]
      rw [ht]
      exact hLocalFamily _ hDataZ hDataZ.1 hR _ p
  have hwt : ∀ p : Place2 L, 0 ≤ w.logPrimeWeight p := fun p => by
    unfold Ext.logPrimeWeight
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hb : ∀ y, weightedSum8 (D.ν X) y =
      ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * (w.stageFactor p).b y ((w.stageFactor p).nu2 (D.primeComponent X p)) := by
    intro y
    unfold weightedSum8
    rw [CompositeModulusData.ν, localPointOfFamily_supp]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [localPointOfFamily_apply _ hp]
  rw [hb, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hWeightedLogCardBound p hp) (hwt p)

end ZeroEstimates.Field.Quantitative2.ModulusCountingData
