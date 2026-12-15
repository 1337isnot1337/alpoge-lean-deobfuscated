/- Reading edition
Defines a double box-then-cut operation, proves it preserves fixed points and is
nonexpansive, and computes a cut identity. Together these show the threshold lift of
reweighted stacks approximates boxed approximants.
-/

module

public import P.Zeta.T.ThresholdModulusLift
import P.Zeta.R.RegularizedFamilyProperties
import P.Zeta.C.CutOutCompatibilityLemmas
import P.Zeta.M.ModulusChangeForApproximants
import P.Zeta.B.BoxAssociativityGramBounds
import P.Zeta.R.ReweightAlgebra
import P.ZeroEstimates.C.CATZeroBoxDistributivityEstimate
import P.Zeta.S.StackedModulusShiftDistances
import P.Zeta.C.CATZeroMidpointPerturbation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ThresholdLiftApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ModulusShiftComparison

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private def doubleBoxCut (V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (x : w.A.M.F) : w.A.M.F :=
  cut2 w.A.toEquivariantModel 2 ((x ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) ⊞₂
    (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).2))

private theorem fixed_smul_first_partition {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) (c : ℝ≥0) :
    Invariant2 V (c • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) := by
  have hu := (DigitPartitions.nondegenerate_and_indep_of_prod hV).1
  exact Invariant2.mono ((StructuralData.scaledPartitionFamily (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem fixed_smul_second_partition {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) (c : ℝ≥0) :
    Invariant2 V (c • partitionValue w.A.toEquivariantModel (fun o => (V o).2)) := by
  have hu := (DigitPartitions.nondegenerate_and_indep_of_prod hV).2.1
  exact Invariant2.mono ((StructuralData.scaledPartitionFamily (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem doubleBoxCut_nonexpansive {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) {x y : w.A.M.F}
    (hx : Invariant2 V x) (hy : Invariant2 V y) : dist (doubleBoxCut V x) (doubleBoxCut V y) ≤ dist x y := by
  have h1 := fixed_smul_first_partition (w := w) hV 2
  have h2 := fixed_smul_second_partition (w := w) hV 2
  have fx := EquivariantPartitions.fixed_box (EquivariantPartitions.fixed_box hx h1) h2
  have compatibility_of_successive_data := EquivariantPartitions.fixed_box (EquivariantPartitions.fixed_box hy h1) h2
  refine (dist_weight_cut_le (fx.fixed_by_finite_coord_stabilizer hV.1) (compatibility_of_successive_data.fixed_by_finite_coord_stabilizer hV.1) 2).trans ?_
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem doubleBoxCut_dist_le_first_box {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) {x y : w.A.M.F}
    (hx : Invariant2 V x) (hy : Invariant2 V y) :
    dist (doubleBoxCut V x) (doubleBoxCut V y) ≤
      dist (x ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).1))
        (y ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) := by
  have h1 := fixed_smul_first_partition (w := w) hV 2
  have h2 := fixed_smul_second_partition (w := w) hV 2
  have fx := EquivariantPartitions.fixed_box (EquivariantPartitions.fixed_box hx h1) h2
  have compatibility_of_successive_data := EquivariantPartitions.fixed_box (EquivariantPartitions.fixed_box hy h1) h2
  refine (dist_weight_cut_le (fx.fixed_by_finite_coord_stabilizer hV.1) (compatibility_of_successive_data.fixed_by_finite_coord_stabilizer hV.1) 2).trans ?_
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem doubleBoxCut_fixed {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) {x : w.A.M.F}
    (hx : Invariant2 V x) : Invariant2 V (doubleBoxCut V x) :=
  weight_cut_preserves_fixed hV.1 (EquivariantPartitions.fixed_box (EquivariantPartitions.fixed_box hx (fixed_smul_first_partition (w := w) hV 2)) (fixed_smul_second_partition (w := w) hV 2)) 2

private theorem cut_box_partition_eq {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hThetaNonneg7 : 0 < θ)
    (ζ' : ∀ α, CellStableFamily w sc (q' α) (a α)) {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) :
    cut2 w.A.toEquivariantModel θ ((θ • partitionValue w.A.toEquivariantModel V ⊞₂ (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2)) ⊞₂
      θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) =
      θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2) := by
  have hIndep : Indep (fun o => (V o).1) (fun o => (V o).2) := (DigitPartitions.nondegenerate_and_indep_of_prod hV).2.2
  have hNondegFst5 : Uniform2 fun o => (V o).1 := (DigitPartitions.nondegenerate_and_indep_of_prod hV).1
  have hXNondeg7 : Uniform2 fun o => (V o).2 := (DigitPartitions.nondegenerate_and_indep_of_prod hV).2.1
  have hPartitionSplit3 : partitionValue w.A.toEquivariantModel V = partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => (V o).2) :=
    (partitionElement_pair_of_indep hIndep).1
  have hStackFixed3 : Invariant2 (fun o => (V o).2) ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2)) :=
    (StructuralData.stack fun α => (ζ' α).toStructuralData).fix _ hXNondeg7
  have hScaledFixed4 : Invariant2 (fun o => (V o).2) (θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2)) :=
    (StructuralData.scaledPartitionFamily (w := w) θ).fix _ hXNondeg7
  have hBoxFixed := EquivariantPartitions.fixed_box hScaledFixed4 hStackFixed3
  have hGramPairBox := (gram_pair_of_indep_fixed hIndep.symm hBoxFixed).2
  have hGramPairStack := (gram_pair_of_indep_fixed hIndep.symm hStackFixed3).2
  have hPartitionPairSnd := (partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hIndep).2
  have e1 : θ • partitionValue w.A.toEquivariantModel V ⊞₂ (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2) =
      θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ (θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2) ⊞₂
        (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2)) := by
    rw [hPartitionSplit3, smul_box]
    refine box_assoc_of_gram_subadditive2 ?_
    rw [inner_smul_left2, inner_smul_left2, inner_smul_left2, inner_smul_right2, inner_comm _ (_ ⊞₂ _), hGramPairBox, hPartitionPairSnd, inner_comm, hGramPairStack]
    simp
  have e2 : (θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ (θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2) ⊞₂
        (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2))) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1) =
      (θ + θ) • partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ (θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2) ⊞₂
        (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2)) := by
    rw [box_comm (θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1)), box_assoc_of_gram_subadditive2, smul_box_smul_same, box_comm]
    rw [smul_box_smul_same, inner_smul_right2, inner_smul_right2, hGramPairBox]
    simp
  rw [e1, e2, weight_cut_scaled_partition_box hNondegFst5 hIndep hBoxFixed le_add_self, add_tsub_cancel_right]
  congr 1
  have hN := BlockIndex3.ReweightAlgebra.cut_reweight_controlled θ θ hThetaNonneg7 le_rfl (StructuralData.stack fun α => (ζ' α).toStructuralData) _ hXNondeg7
  rw [tsub_self] at hN
  have hN' := dist_le_zero.1 hN
  rw [box_comm]
  refine hN'.trans ?_
  show (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2) ⊞₂ (0 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => id ((V o).2)) = _
  rw [MetricCone.zero_smul2, box_zero]

theorem thresholdLift_reweight_approx {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, CellStableFamily w sc (q α) (a α)) (ζ' : ∀ α, CellStableFamily w sc (q' α) (a α)) (hζ : ∀ α, CellApproximationBounds (ζ α))
    (hζ' : ∀ α, CellApproximationBounds (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.VanishingWeights sc (Q α) (a α)) :
    ControlledApprox (thresholdLift θ q' (reweight θ id (StructuralData.stack fun α => (ζ α).toStructuralData)))
      (StructuralData.box (StructuralData.scaledPartitionFamily θ) (StructuralData.stack fun α => (ζ' α).toStructuralData)) (lowDigitSum sc 3 * √(Fintype.card σ)) := by
  intro V hV
  obtain ⟨hNondegFst5, hXNondeg7, hIndep⟩ := DigitPartitions.nondegenerate_and_indep_of_prod hV
  have hNondegFst : Uniform2 fun o => (V o).1 := hNondegFst5
  have hNondegSnd : Uniform2 fun o => (V o).2 := hXNondeg7
  have hIndepComponents : Indep (fun o => (V o).1) (fun o => (V o).2) := hIndep
  obtain ⟨hNondegCombined, -, hDX⟩ := DigitPartitions.nondegenerate_and_indep_of_prod (nondegenerate_update_unimodular hV)
  have hNondegCombined2 : Uniform2 fun o => liftAdd (V o).1 (V o).2 := hNondegCombined
  have hIndepMul : Indep (fun o => liftAdd (V o).1 (V o).2) (fun o => (V o).2) := hDX
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hThetaNonneg7 : 0 < θ := by
    have : (0 : ℝ) < θ := lt_of_lt_of_le (inv_pos.2 hTPos) hθ₀
    exact_mod_cast this
  set P := (StructuralData.stack fun α => (ζ α).toStructuralData).Y (fun o => liftAdd (V o).1 (V o).2) with hPEq
  set P' := (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2) with hPPrimeDef
  set u := θ • partitionValue w.A.toEquivariantModel V with huEq
  have hFixP : Invariant2 (fun o => liftAdd (V o).1 (V o).2) P := (StructuralData.stack fun α => (ζ α).toStructuralData).fix _ hNondegCombined2
  have hFixVP : Invariant2 V P := Invariant2.mono hFixP fun ω ω' h => by rw [h]
  have hFixPPrime : Invariant2 (fun o => (V o).2) P' := (StructuralData.stack fun α => (ζ' α).toStructuralData).fix _ hNondegSnd
  have hFixVPPrime : Invariant2 V P' := Invariant2.mono hFixPPrime fun ω ω' h => by rw [h]
  have hFixU : Invariant2 V u := (StructuralData.scaledPartitionFamily (w := w) θ).fix V hV
  have hPartitionPairEq : partitionValue w.A.toEquivariantModel (pair2 (fun o => liftAdd (V o).1 (V o).2) (fun o => (V o).2)) =
      partitionValue w.A.toEquivariantModel (fun o => liftAdd (V o).1 (V o).2) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => (V o).2) :=
    (partitionElement_pair_of_indep hIndepMul).1
  have hPartitionPairEq2 : partitionValue w.A.toEquivariantModel (pair2 (fun o => liftAdd (V o).1 (V o).2) (fun o => (V o).2)) =
      partitionValue w.A.toEquivariantModel V := partitionElement_shift_fst V
  have hip := gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) hIndepMul hFixP
  have hPartitionSplit3 : partitionValue w.A.toEquivariantModel V =
      partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => (V o).2) := (partitionElement_pair_of_indep hIndepComponents).1
  have hM : (P ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => id (liftAdd (V o).1 (V o).2))) ⊞₂
      θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2) = u ⊞₂ P := by
    have e : (fun o => id (liftAdd (V o).1 (V o).2)) = fun o => liftAdd (V o).1 (V o).2 := rfl
    rw [e, box_assoc_of_gram_subadditive2, ← smul_box, ← hPartitionPairEq, hPartitionPairEq2, box_comm]
    rw [← smul_box, ← hPartitionPairEq, inner_smul_right2, inner_smul_right2, inner_smul_right2, hip.1, hip.2]
    simp
  show dist (cut2 w.A.toEquivariantModel θ (doubleBoxCut V ((P ⊞₂ θ • partitionValue w.A.toEquivariantModel
      (fun o => id (liftAdd (V o).1 (V o).2))) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2)) ⊞₂
      θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1))) (θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ P') ≤ _
  rw [hM]
  have hinj : Function.Injective fun x : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (x.1, x.2) :=
    fun x y h => by simpa using h
  have hDoubleUFixed : doubleBoxCut V ((2 : ℝ≥0) • u) = (2 : ℝ≥0) • u := by
    have e : (2 : ℝ≥0) • u = (StructuralData.box (StructuralData.scaledPartitionFamily (w := w) (2 * θ)) (StructuralData.scaledPartitionFamily (w := w) (2 * θ))).Y V := by
      show _ = (2 * θ) • partitionValue w.A.toEquivariantModel (fun o => (V o).1) ⊞₂ (2 * θ) • partitionValue w.A.toEquivariantModel (fun o => (V o).2)
      rw [huEq, smul_smul, hPartitionSplit3, smul_box]
    rw [e]
    exact regularize_Y_eq_of_split 2 hinj _ V hV hIndepComponents ((StructuralData.scaledPartitionFamily (w := w) (2 * θ)).fix _ hNondegFst)
      ((StructuralData.scaledPartitionFamily (w := w) (2 * θ)).fix _ hNondegSnd) ((StructuralData.scaledPartitionFamily (w := w) (2 * θ)).mean _ hNondegFst)
      ((StructuralData.scaledPartitionFamily (w := w) (2 * θ)).mean _ hNondegSnd) rfl
  have hDoublePPrimeFixed : doubleBoxCut V ((2 : ℝ≥0) • P') = (2 : ℝ≥0) • P' := by
    have e : (2 : ℝ≥0) • P' = (TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced
        (StructuralData.smul (2 : ℝ≥0) (StructuralData.stack fun α => (ζ' α).toStructuralData))).Y V := rfl
    rw [e]
    exact regularize_Y_eq_of_split 2 hinj _ V hV hIndepComponents (ImportedChain.fixedByStabilizer_zero _)
      ((StructuralData.smul (2 : ℝ≥0) (StructuralData.stack fun α => (ζ' α).toStructuralData)).fix _ hNondegSnd) Filtration2.first_moment_eq_zero2
      ((StructuralData.smul (2 : ℝ≥0) (StructuralData.stack fun α => (ζ' α).toStructuralData)).mean _ hNondegSnd) (zero_box _).symm
  have h2u : Invariant2 V ((2 : ℝ≥0) • u) := (stabilizer_fixed_closed_subcone V).1.smul 2 u hFixU
  have hFixDoubleP : Invariant2 V ((2 : ℝ≥0) • P) := (stabilizer_fixed_closed_subcone V).1.smul 2 P hFixVP
  have hFixDoublePPrime : Invariant2 V ((2 : ℝ≥0) • P') := (stabilizer_fixed_closed_subcone V).1.smul 2 P' hFixVPPrime
  have hFixBoxUP : Invariant2 V (u ⊞₂ P) := EquivariantPartitions.fixed_box hFixU hFixVP
  have hmid := box_eq_mid_two_smul u P
  have ha : dist (doubleBoxCut V (u ⊞₂ P)) ((2 : ℝ≥0) • u) ≤
      dist (CompleteCATZeroSpace.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • u) := by
    rw [← hmid]
    conv_lhs => rw [← hDoubleUFixed]
    exact doubleBoxCut_nonexpansive hV hFixBoxUP h2u
  have hb : dist (doubleBoxCut V (u ⊞₂ P)) (doubleBoxCut V ((2 : ℝ≥0) • P)) ≤
      dist (CompleteCATZeroSpace.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P) := by
    rw [← hmid]
    exact doubleBoxCut_nonexpansive hV hFixBoxUP hFixDoubleP
  have hStackEstimate := dist_stacked_add_partition_le hT ζ ζ' hζ hζ' hq hQ hLogQBound4 _J hV
  have hDoublePDistBound : dist (doubleBoxCut V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P') ≤ 2 * (√(Fintype.card σ) * lowDigitSum sc 2) := by
    have hBoxDistBound : dist ((2 : ℝ≥0) • P ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).1))
        ((2 : ℝ≥0) • P' ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) =
        2 * dist (P ⊞₂ partitionValue w.A.toEquivariantModel (fun o => (V o).1)) (P' ⊞₂ partitionValue w.A.toEquivariantModel (fun o => (V o).1)) := by
      rw [← smul_box, ← smul_box, MetricCone.dist_smul_smul]
      norm_num
    calc dist (doubleBoxCut V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P')
        = dist (doubleBoxCut V ((2 : ℝ≥0) • P)) (doubleBoxCut V ((2 : ℝ≥0) • P')) := by rw [hDoublePPrimeFixed]
      _ ≤ _ := doubleBoxCut_dist_le_first_box hV hFixDoubleP hFixDoublePPrime
      _ = _ := hBoxDistBound
      _ ≤ _ := by linarith
  have hdc := dist_scaled_partition_stack_shift_le hθ ζ ζ' hζ hζ' hV
  have hd : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P) ≤ dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') +
      2 * √(6 * Fintype.card σ / sc.T) := by
    rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul]
    push_cast
    linarith
  have hε₁ : 0 ≤ 2 * (√(Fintype.card σ) * lowDigitSum sc 2) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hTPos.le _))
  have hε₂ : 0 ≤ 2 * √(6 * Fintype.card σ / sc.T) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hsq := dist_sq_mid_perturb_le hε₁ hε₂ ha hb hDoublePDistBound hd
  rw [← box_eq_mid_two_smul u P'] at hsq
  rw [← cut_box_partition_eq hThetaNonneg7 ζ' hV]
  have hFixSum : Invariant2 V (doubleBoxCut V (u ⊞₂ P) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) :=
    EquivariantPartitions.fixed_box (doubleBoxCut_fixed hV hFixBoxUP) (fixed_smul_first_partition (w := w) hV θ)
  have huF : Invariant2 V ((u ⊞₂ P') ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) :=
    EquivariantPartitions.fixed_box (EquivariantPartitions.fixed_box hFixU hFixVPPrime) (fixed_smul_first_partition (w := w) hV θ)
  refine (dist_weight_cut_le (hFixSum.fixed_by_finite_coord_stabilizer hV.1) (huF.fixed_by_finite_coord_stabilizer hV.1) θ).trans ?_
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  have hUPPrimeEstimate := dist_scaled_partition_stack_le hθ hT ζ' hζ' hq hQ hLogQBound4 _J hV
  have hDoubleUPPrimeDist : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') ≤ 2 * √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
    rw [MetricCone.dist_smul_smul]
    push_cast
    linarith
  refine le_trans ?_ (sqrt_product_le_low_digit_sum_mul_sqrt hT (Nat.cast_nonneg _) hDoubleUPPrimeDist dist_nonneg)
  exact Real.le_sqrt_of_sq_le hsq

end ZetaTheory.PrimePowerApproximation.ThresholdLiftApprox
