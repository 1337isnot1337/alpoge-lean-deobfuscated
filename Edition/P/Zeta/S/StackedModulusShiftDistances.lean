/- Reading edition
Proves invariance of partition elements under coordinate shifts and bounds
single-coordinate and stacked distances between shifted-modulus families and scaled
partition elements.
-/

module

public import P.Zeta.T.ThresholdModulusLift
import P.Zeta.R.RegularizedFamilyProperties
import P.Zeta.C.CutOutCompatibilityLemmas
import P.Zeta.M.ModulusChangeForApproximants
import P.Zeta.B.BoxAssociativityGramBounds
import P.Zeta.G.GramBoxEstimates
import P.Zeta.R.ReweightAlgebra
import P.ZeroEstimates.I.IndependentBoxSumIdentities
import P.ZeroEstimates.C.CATZeroBoxDistributivityEstimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ModulusShiftComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem nondegenerate_update_unimodular {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) :
    Uniform2 fun o => (liftAdd (V o).1 (V o).2, (V o).2) := by
  let e : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
    { toFun := fun a => (liftAdd a.1 a.2, a.2)
      invFun := fun a => (fun α => a.1 α - ((a.2 α).val : ZMod (q α)), a.2)
      left_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [liftAdd]
      right_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [liftAdd] }
  exact nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv e) V hV

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
theorem partitionElement_shift_fst (V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    partitionValue w.A.toEquivariantModel (fun o => (liftAdd (V o).1 (V o).2, (V o).2)) = partitionValue w.A.toEquivariantModel V := by
  refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · rw [h]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ h2
    funext α
    have := congrFun h1 α
    simp only [liftAdd] at this
    rw [h2] at this
    exact add_right_cancel this

theorem dist_stacked_add_partition_le {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hT : isAdmissible2 sc)
    (ζ : ∀ α, CellStableFamily w sc (q α) (a α)) (ζ' : ∀ α, CellStableFamily w sc (q' α) (a α)) (hζ : ∀ α, CellApproximationBounds (ζ α))
    (hζ' : ∀ α, CellApproximationBounds (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.VanishingWeights sc (Q α) (a α))
    {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) :
    dist ((StructuralData.stack fun α => (ζ α).toStructuralData).Y (fun o => liftAdd (V o).1 (V o).2) ⊞₂
        partitionValue w.A.toEquivariantModel (fun o => (V o).1))
      ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => (V o).1)) ≤
      √(Fintype.card σ) * lowDigitSum sc 2 := by
  classical
  have hFstNondeg : Uniform2 fun o => (V o).1 := (DigitPartitions.nondegenerate_and_indep_of_prod hV).1
  have hFstNondeg3 : Uniform2 fun o => liftAdd (V o).1 (V o).2 := (DigitPartitions.nondegenerate_and_indep_of_prod (nondegenerate_update_unimodular hV)).1
  have hW : Uniform2 fun o α => ((V o).1 α, (V o).2 α) := by
    have h := nondegenerate_comp_balanced
      (TransferCertificate.uniform_fibers_equiv (TransferCertificate.piProdEquiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)))) V hV
    exact h
  obtain ⟨hWComponents, hWIndep⟩ := nondegenerate_family_iff.mp hW
  obtain ⟨hZComponents, hZIndep2⟩ := nondegenerate_family_iff.mp hFstNondeg
  obtain ⟨hDComponents, -⟩ := nondegenerate_family_iff.mp hFstNondeg3
  have hFamilyIndep := ZeroEstimates.finset_box_sum_partition_eq_joint w.A hZIndep2 fun k => (hZComponents k).1
  have hA : ∀ k, Invariant2 (fun o => ((V o).1 k, (V o).2 k)) ((ζ k).Y fun o => liftAdd (V o).1 (V o).2 k) ∧
      ((ζ k).Y fun o => liftAdd (V o).1 (V o).2 k).mean2 = 0 := fun k =>
    ⟨Invariant2.mono ((ζ k).fix _ (hDComponents k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [liftAdd, h.1, h.2],
      (ζ k).mean _ (hDComponents k)⟩
  have hB : ∀ k, Invariant2 (fun o => ((V o).1 k, (V o).2 k)) ((ζ' k).Y fun o => (V o).2 k) ∧
      ((ζ' k).Y fun o => (V o).2 k).mean2 = 0 := fun k =>
    ⟨Invariant2.mono ((ζ' k).fix _ (DigitPartitions.nondegenerate_and_indep_of_prod (hWComponents k)).2.1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.2],
      (ζ' k).mean _ (DigitPartitions.nondegenerate_and_indep_of_prod (hWComponents k)).2.1⟩
  have hF : ∀ k, Invariant2 (fun o => ((V o).1 k, (V o).2 k)) (partitionValue w.A.toEquivariantModel fun o => (V o).1 k) ∧
      (partitionValue w.A.toEquivariantModel fun o => (V o).1 k).mean2 = 0 := fun k =>
    ⟨Invariant2.mono (partitionElement_fixedByStabilizer (hZComponents k).1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.1],
      by simpa [StructuralData.scaledPartitionFamily] using (StructuralData.scaledPartitionFamily (w := w) (1 : ℝ≥0)).mean _ (hZComponents k)⟩
  have e1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have hHalfEstimateA := ZeroEstimates.box_sum_box_add_two_smul w.A hWIndep _ _ hA hF (1 / 2)
  have hHalfEstimateB := ZeroEstimates.box_sum_box_add_two_smul w.A hWIndep _ _ hB hF (1 / 2)
  rw [e1, one_smul] at hHalfEstimateA hHalfEstimateB
  simp only [one_smul] at hHalfEstimateA hHalfEstimateB
  have hsq := ZeroEstimates.dist_finset_box_sum_sq_eq_sum_of_indep w.A hWIndep _ _
    (fun k => ⟨EquivariantPartitions.fixed_box (hA k).1 (hF k).1, by rw [Filtration2.degree_box, (hA k).2, (hF k).2, add_zero]⟩)
    (fun k => ⟨EquivariantPartitions.fixed_box (hB k).1 (hF k).1, by rw [Filtration2.degree_box, (hB k).2, (hF k).2, add_zero]⟩)
  have hk : ∀ k, dist ((ζ k).Y (fun o => liftAdd (V o).1 (V o).2 k) ⊞₂ partitionValue w.A.toEquivariantModel fun o => (V o).1 k)
      ((ζ' k).Y (fun o => (V o).2 k) ⊞₂ partitionValue w.A.toEquivariantModel fun o => (V o).1 k) ≤ lowDigitSum sc 2 := fun k =>
    ZetaTheory.PrimePowerApproximation.dist_coarsen_modulus_le (hq k) (hQ k) (hLogQBound4 k) hT (J k) (hζ k) (hζ' k) (hWComponents k)
  have hP : (StructuralData.stack fun α => (ζ α).toStructuralData).Y (fun o => liftAdd (V o).1 (V o).2) ⊞₂
      partitionValue w.A.toEquivariantModel (fun o => (V o).1) = coneSum Finset.univ fun k =>
        (ζ k).Y (fun o => liftAdd (V o).1 (V o).2 k) ⊞₂ partitionValue w.A.toEquivariantModel fun o => (V o).1 k := by
    rw [← hHalfEstimateA, hFamilyIndep]
    rfl
  have hP' : (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2) ⊞₂
      partitionValue w.A.toEquivariantModel (fun o => (V o).1) = coneSum Finset.univ fun k =>
        (ζ' k).Y (fun o => (V o).2 k) ⊞₂ partitionValue w.A.toEquivariantModel fun o => (V o).1 k := by
    rw [← hHalfEstimateB, hFamilyIndep]
    rfl
  rw [hP, hP']
  have e2 : 0 ≤ lowDigitSum sc 2 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hs : dist (coneSum Finset.univ fun k =>
        (ζ k).Y (fun o => liftAdd (V o).1 (V o).2 k) ⊞₂ partitionValue w.A.toEquivariantModel fun o => (V o).1 k)
      (coneSum Finset.univ fun k => (ζ' k).Y (fun o => (V o).2 k) ⊞₂ partitionValue w.A.toEquivariantModel fun o => (V o).1 k) ^ 2 ≤
      (√(Fintype.card σ) * lowDigitSum sc 2) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _k : σ, lowDigitSum sc 2 ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
      _ = _ := by simp [Finset.card_univ]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) e2) two_ne_zero).mp hs

theorem nondegenerate_pair_components {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) :
    (∀ α, Uniform2 fun o => ((V o).1 α, (V o).2 α)) ∧ mutuallyIndep fun α o => ((V o).1 α, (V o).2 α) := by
  have hW : Uniform2 fun o => (TransferCertificate.piProdEquiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (V o) :=
    nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv TransferCertificate.piProdEquiv) V hV
  exact (nondegenerate_family_iff (E := fun α o => ((V o).1 α, (V o).2 α))).mp hW

theorem dist_sq_scaled_partition_shift_le {q₀ qScale2 : ℕ} [NeZero q₀] [NeZero qScale2] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    {cellData4 : CellStableFamily w sc q₀ a₀} {model2 : CellStableFamily w sc qScale2 a₀} (hFirstModel : CellApproximationBounds cellData4) (hZetaEq2 : CellApproximationBounds model2)
    {Z : SampleDomain → ZMod q₀} {X : SampleDomain → ZMod qScale2} (hIndep : Uniform2 fun o => (Z o, X o))
    (hDX : Uniform2 fun o => (Z o + ((X o).val : ZMod q₀), X o)) :
    dist (θ • partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) (cellData4.Y fun o => Z o + ((X o).val : ZMod q₀)) ^ 2 ≤
      dist (θ • partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) (model2.Y X) ^ 2 + 6 / sc.T := by
  obtain ⟨hFstNondeg3, hXNondeg7, hDXIndep⟩ := DigitPartitions.nondegenerate_and_indep_of_prod hDX
  obtain ⟨-, -, hComponentsIndep⟩ := DigitPartitions.nondegenerate_and_indep_of_prod hIndep
  have hShiftedZNondeg : Uniform2 fun o => Z o + ((X o).val : ZMod q₀) := hFstNondeg3
  have hXNondeg : Uniform2 X := hXNondeg7
  have hSumXIndep : Indep (fun o => Z o + ((X o).val : ZMod q₀)) X := hDXIndep
  have hXZIndep : Indep X Z := Indep.symm hComponentsIndep
  have hShiftedZFixed : Invariant2 (fun o => Z o + ((X o).val : ZMod q₀)) (cellData4.Y fun o => Z o + ((X o).val : ZMod q₀)) :=
    cellData4.fix _ hShiftedZNondeg
  have hXFixed : Invariant2 X (model2.Y X) := model2.fix _ hXNondeg
  have e1 : partitionValue w.A.toEquivariantModel (fun o => (Z o, X o)) =
      partitionValue w.A.toEquivariantModel (pair2 (fun o => Z o + ((X o).val : ZMod q₀)) X) := by
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [pair2, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      simp only [Prod.mk.injEq]
      exact ⟨add_right_cancel h1, h2⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [pair2, h1, h2]
  have e2 : partitionValue w.A.toEquivariantModel (fun o => (Z o, X o)) = partitionValue w.A.toEquivariantModel (pair2 X Z) := by
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [pair2, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · simp only [Prod.mk.injEq] at h
      simp only [pair2, h.1, h.2]
  have iA := (gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) hSumXIndep hShiftedZFixed).1
  have hModelComponent := (gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) hXZIndep hXFixed).1
  rw [← e1] at iA
  rw [← e2] at hModelComponent
  have hWeightedStepBound := hFirstModel.norm_sq_eq_weighted_step_sum _ hShiftedZNondeg
  have hShiftedZEstimate := hFirstModel.hGramClose _ hShiftedZNondeg
  have hNormSq12 := hZetaEq2.norm_sq_eq_weighted_step_sum _ hXNondeg
  have pB := hZetaEq2.hGramClose _ hXNondeg
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, inner_smul_left2, inner_smul_left2, inner_comm (partitionValue _ _) (cellData4.Y _),
    inner_comm (partitionValue _ _) (model2.Y X), iA, hModelComponent]
  have hT : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hThetaNonneg7 : (0 : ℝ) ≤ θ := θ.2
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at hWeightedStepBound hShiftedZEstimate hNormSq12 pB
  have hInvTBound3 : 0 < 1 / sc.T := by positivity
  have hSixDivTEq : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [hSixDivTEq]
  nlinarith [mul_le_mul_of_nonneg_left (show pairing2 (model2.Y X) (partitionValue w.A.toEquivariantModel X) -
    pairing2 (cellData4.Y fun o => Z o + ((X o).val : ZMod q₀)) (partitionValue w.A.toEquivariantModel fun o => Z o + ((X o).val : ZMod q₀)) ≤
      2 * (1 / sc.T) by linarith) hThetaNonneg7]

theorem dist_sq_scaled_partition_le {q₀ qScale2 Q₀ : ℕ} [NeZero q₀] [NeZero qScale2] [NeZero Q₀] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : isAdmissible2 sc) {model2 : CellStableFamily w sc qScale2 a₀} (hZetaEq2 : CellApproximationBounds model2)
    (hq : (qScale2 : ℝ) * sc.T ^ 4 ≤ q₀) (hQ : (q₀ : ℝ) * sc.T ^ 10 ≤ Q₀)
    (hLogQBound4 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.VanishingWeights sc Q₀ a₀)
    {Z : SampleDomain → ZMod q₀} {X : SampleDomain → ZMod qScale2} (hIndep : Uniform2 fun o => (Z o, X o)) :
    dist (θ • partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) (model2.Y X) ^ 2 ≤ 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) := by
  have hXNondeg7 : Uniform2 X := (DigitPartitions.nondegenerate_and_indep_of_prod hIndep).2.1
  have hNormSq12 := hZetaEq2.norm_sq_eq_weighted_step_sum X hXNondeg7
  obtain ⟨E, hE, -⟩ := exists_nondegenerate_indep (ZMod Q₀) hIndep.1
  have hG := GramBoxEstimates.crossEnergy_self_le J hE
  have hTComponent := hT.2.1
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hPairNormSqEqLog : norm2 (partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) ^ 2 = Real.log ((q₀ : ℝ) * qScale2) := by
    rw [normFromZero_partitionElement_sq hIndep.1, Uniform2.H hIndep, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    rfl
  have hQZeroPos : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hQScalePos : (0 : ℝ) < qScale2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne qScale2)
  have hOneLeTFourth : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
  have hOneLeTTenth : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have hQScaleLeQZero : (qScale2 : ℝ) ≤ q₀ := le_trans (le_mul_of_one_le_right hQScalePos.le hOneLeTFourth) hq
  have hQZeroLeCapitalQZero : (q₀ : ℝ) ≤ Q₀ := le_trans (le_mul_of_one_le_right hQZeroPos.le hOneLeTTenth) hQ
  have l1 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log hQZeroPos hQZeroLeCapitalQZero).trans hLogQBound4
  have hLogQScaleLeLogQZero : Real.log qScale2 ≤ Real.log q₀ := Real.log_le_log hQScalePos hQScaleLeQZero
  rw [Real.log_mul hQZeroPos.ne' hQScalePos.ne'] at hPairNormSqEqLog
  have hd : dist (θ • partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) (model2.Y X) ≤
      norm2 (θ • partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) + norm2 (model2.Y X) := by
    have := dist_triangle (θ • partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) 0 (model2.Y X)
    rwa [dist_comm _ (0 : w.A.M.F), ThreeTermComparison2.dist_zero_eq_normFromZero, ThreeTermComparison2.dist_zero_eq_normFromZero] at this
  rw [normOf_smul] at hd
  have hThetaNonneg7 : (0 : ℝ) ≤ θ := θ.2
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at hNormSq12
  have hInvTBound3 : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos4]; linarith
  have n0 : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) := by
    rw [← ThreeTermComparison2.dist_zero_eq_normFromZero]; exact dist_nonneg
  have n1 : 0 ≤ norm2 (model2.Y X) := by
    rw [← ThreeTermComparison2.dist_zero_eq_normFromZero]; exact dist_nonneg
  have d0 := dist_nonneg (x := θ • partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) (y := model2.Y X)
  have hThetaNormSqLe : ((θ : ℝ) * norm2 (partitionValue w.A.toEquivariantModel (fun o => (Z o, X o)))) ^ 2 ≤
      2 * sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_pow]
    have : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (norm2 (partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))))]
  nlinarith [sq_nonneg ((θ : ℝ) * norm2 (partitionValue w.A.toEquivariantModel (fun o => (Z o, X o))) - norm2 (model2.Y X))]

theorem dist_scaled_partition_stack_shift_le {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (ζ : ∀ α, CellStableFamily w sc (q α) (a α)) (ζ' : ∀ α, CellStableFamily w sc (q' α) (a α)) (hζ : ∀ α, CellApproximationBounds (ζ α))
    (hζ' : ∀ α, CellApproximationBounds (ζ' α)) {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) :
    dist (θ • partitionValue w.A.toEquivariantModel V) ((StructuralData.stack fun α => (ζ α).toStructuralData).Y (fun o => liftAdd (V o).1 (V o).2)) ≤
      dist (θ • partitionValue w.A.toEquivariantModel V) ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2)) +
        √(6 * Fintype.card σ / sc.T) := by
  classical
  obtain ⟨hLocalConditions, hSplit16⟩ := nondegenerate_pair_components hV
  obtain ⟨hCoordNondeg5, -⟩ := nondegenerate_pair_components (nondegenerate_update_unimodular hV)
  have hPartitionSplit3 : partitionValue w.A.toEquivariantModel V =
      coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [ZeroEstimates.finset_box_sum_partition_eq_joint w.A hSplit16 (fun α => (hLocalConditions α).1)]
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have hDistUXLe : θ • partitionValue w.A.toEquivariantModel V =
      coneSum Finset.univ fun α => θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [hPartitionSplit3, ZeroEstimates.smul_box_sum]
  have hx : ∀ α, Invariant2 (fun o => ((V o).1 α, (V o).2 α))
      (θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α))).mean2 = 0 :=
    fun α => ⟨(StructuralData.scaledPartitionFamily (w := w) θ).fix _ (hLocalConditions α), (StructuralData.scaledPartitionFamily (w := w) θ).mean _ (hLocalConditions α)⟩
  have hB : ∀ α, Invariant2 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).mean2 = 0 := by
    intro α
    have hX' : Uniform2 fun o => (V o).2 α := (DigitPartitions.nondegenerate_and_indep_of_prod (hLocalConditions α)).2.1
    refine ⟨Invariant2.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have hDecomp23 := ZeroEstimates.dist_finset_box_sum_sq_eq_sum_of_indep w.A hSplit16 _ _ hx hB
  have hYEq8 : (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2) =
      coneSum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  have hA : ∀ α, Invariant2 (fun o => ((V o).1 α, (V o).2 α)) ((ζ α).Y fun o => liftAdd (V o).1 (V o).2 α) ∧
      ((ζ α).Y fun o => liftAdd (V o).1 (V o).2 α).mean2 = 0 := by
    intro α
    have hD' : Uniform2 fun o => liftAdd (V o).1 (V o).2 α := (DigitPartitions.nondegenerate_and_indep_of_prod (hCoordNondeg5 α)).1
    refine ⟨Invariant2.mono ((ζ α).fix _ hD') (fun ω ω' h => ?_), (ζ α).mean _ hD'⟩
    simp only [Prod.mk.injEq] at h
    simp only [liftAdd, h.1, h.2]
  have dA := ZeroEstimates.dist_finset_box_sum_sq_eq_sum_of_indep w.A hSplit16 _ _ hx hA
  have hCombinedYEq : (StructuralData.stack fun α => (ζ α).toStructuralData).Y (fun o => liftAdd (V o).1 (V o).2) =
      coneSum Finset.univ fun α => (ζ α).Y fun o => liftAdd (V o).1 (V o).2 α := rfl
  rw [hCombinedYEq, hYEq8, hDistUXLe]
  have hsum : (∑ α, dist (θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α)))
      ((ζ α).Y fun o => liftAdd (V o).1 (V o).2 α) ^ 2) ≤
      (∑ α, dist (θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α))) ((ζ' α).Y fun o => (V o).2 α) ^ 2) +
        Fintype.card σ * (6 / sc.T) := by
    calc _ ≤ ∑ α, (dist (θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α)))
          ((ζ' α).Y fun o => (V o).2 α) ^ 2 + 6 / sc.T) :=
          Finset.sum_le_sum fun α _ => dist_sq_scaled_partition_shift_le hθ (hζ α) (hζ' α) (hLocalConditions α) (hCoordNondeg5 α)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← dA, ← hDecomp23] at hsum
  have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hs0 : 0 ≤ 6 * (Fintype.card σ : ℝ) / sc.T := by positivity
  have hs := Real.sq_sqrt hs0
  have hsn := Real.sqrt_nonneg (6 * (Fintype.card σ : ℝ) / sc.T)
  have e : (Fintype.card σ : ℝ) * (6 / sc.T) = 6 * (Fintype.card σ : ℝ) / sc.T := by ring
  rw [e] at hsum
  nlinarith [dist_nonneg (x := coneSum Finset.univ fun α => θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α)))
      (y := coneSum Finset.univ fun α => (ζ α).Y fun o => liftAdd (V o).1 (V o).2 α),
    dist_nonneg (x := coneSum Finset.univ fun α => θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α)))
      (y := coneSum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α)]

theorem dist_scaled_partition_stack_le {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : isAdmissible2 sc) (ζ' : ∀ α, CellStableFamily w sc (q' α) (a α)) (hζ' : ∀ α, CellApproximationBounds (ζ' α))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.VanishingWeights sc (Q α) (a α))
    {V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : Uniform2 V) :
    dist (θ • partitionValue w.A.toEquivariantModel V) ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2)) ≤
      √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
  classical
  obtain ⟨hLocalConditions, hSplit16⟩ := nondegenerate_pair_components hV
  obtain ⟨hCoordNondeg5, -⟩ := nondegenerate_pair_components (nondegenerate_update_unimodular hV)
  have hPartitionSplit3 : partitionValue w.A.toEquivariantModel V =
      coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [ZeroEstimates.finset_box_sum_partition_eq_joint w.A hSplit16 (fun α => (hLocalConditions α).1)]
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have hDistUXLe : θ • partitionValue w.A.toEquivariantModel V =
      coneSum Finset.univ fun α => θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [hPartitionSplit3, ZeroEstimates.smul_box_sum]
  have hx : ∀ α, Invariant2 (fun o => ((V o).1 α, (V o).2 α))
      (θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • partitionValue w.A.toEquivariantModel (fun o => ((V o).1 α, (V o).2 α))).mean2 = 0 :=
    fun α => ⟨(StructuralData.scaledPartitionFamily (w := w) θ).fix _ (hLocalConditions α), (StructuralData.scaledPartitionFamily (w := w) θ).mean _ (hLocalConditions α)⟩
  have hB : ∀ α, Invariant2 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).mean2 = 0 := by
    intro α
    have hX' : Uniform2 fun o => (V o).2 α := (DigitPartitions.nondegenerate_and_indep_of_prod (hLocalConditions α)).2.1
    refine ⟨Invariant2.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have hDecomp23 := ZeroEstimates.dist_finset_box_sum_sq_eq_sum_of_indep w.A hSplit16 _ _ hx hB
  have hYEq8 : (StructuralData.stack fun α => (ζ' α).toStructuralData).Y (fun o => (V o).2) =
      coneSum Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  rw [hYEq8, hDistUXLe, ← Real.sqrt_sq dist_nonneg, hDecomp23]
  apply Real.sqrt_le_sqrt
  calc _ ≤ ∑ _α : σ, 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => dist_sq_scaled_partition_le hθ hT (hζ' α) (hq α) (hQ α) (hLogQBound4 α) (J α) (hLocalConditions α)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ZetaTheory.ModulusShiftComparison
