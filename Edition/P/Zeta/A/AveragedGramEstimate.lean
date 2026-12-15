/- Reading edition
Proves squaring rules for real powers of T, states a Gram bound for averaged harmonic
balance outputs controlled by the seventh low digit sum, and proves it by combining
earlier profile estimates.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.L.LayerFamilyLiftExistence
public import P.Zeta.L.LiftStackApproximation
public import P.Zeta.M.MatrixBlockGramEstimate
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.I.IndependentBoxSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.AveragedGram

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

theorem rpow_sq_eq {T : ℝ} (hT : 0 ≤ T) (a : ℝ) : (T ^ a) ^ 2 = T ^ (2 * a) := by
  rw [← Real.rpow_natCast (T ^ a) 2, ← Real.rpow_mul hT]
  congr 1
  push_cast
  ring

theorem rpow_tower_sq_mul_le {T L : ℝ} (hT : 1 ≤ T) (hLNonneg5 : 0 ≤ L) (hL : 2 * L ≤ T ^ (1 / 1000 : ℝ)) :
    (T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 * L ≤ (T ^ (-((1 / 3 : ℝ) ^ 7))) ^ 2 := by
  have hTPos : 0 < T := lt_of_lt_of_le one_pos hT
  rw [rpow_sq_eq hTPos.le, rpow_sq_eq hTPos.le]
  have hL' : L ≤ T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg hTPos.le (1 / 1000 : ℝ)
    linarith
  calc T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * L ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * T ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hL' (Real.rpow_nonneg hTPos.le _)
    _ = T ^ (2 * -((1 / 3 : ℝ) ^ 6) + 1 / 1000) := (Real.rpow_add hTPos _ _).symm
    _ ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 7)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

def averagedGramBound : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero smallModulus] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → sc.T ^ C * smallModulus ≤ Q → zc ≤ Real.log smallModulus →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 → Real.log modulus7 ≤ US → 2 * Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) → radius3 ≤ Real.log Q →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
        Uniform2 (fun o => (B' o, Z o)) →
          pairing2 ((threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o)))
                   (partitionValue w.A.toEquivariantModel B') ≤
            C * PrimePowerApproximation.lowDigitSum sc 7 * (Fintype.card (GridParameters Φ β r) : ℝ)

theorem averagedGramBound_holds : averagedGramBound := by
  classical
  obtain ⟨c₁, hK1⟩ := averagedWeightProfile.exists_layer_lift_bound
  obtain ⟨c₂, hK2⟩ := averagedWeightProfile.exists_lift_stack_approx
  obtain ⟨c₃, C₃, hSpec⟩ := averagedWeightProfile.matrixBlock_gram_le
  refine ⟨max c₁ (max c₂ c₃), max C₃ 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q smallModulus _ _ _ R₀ hN hR hQLeAux hCBound hAuxCond hY hUSCond hScaleCond hQCond hLogQLower
    hR₁ hR₂ J B' Z hu
  have hR1 := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hRMonoMid := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have hRMonoRight := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hS : averagedWeightProfile.ModulusBounds2 β r sc radius3 US modulus7 Q := ⟨hQLeAux, hUSCond, hScaleCond, hQCond, hY⟩
  have hTPowQ : sc.T ^ C₃ * smallModulus ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOneLeT (le_max_left _ _))
      (Nat.cast_nonneg _)) hCBound
  obtain ⟨weights, hWeights⟩ := hK1 hN hR1 hUSCond hScaleCond J
  have hB := hK2 hN hRMonoMid hS hR₁ hR₂ J weights hWeights
  set sQ := averagedWeightProfile.splitByRowEquiv β r Φ Q with hsAux4
  set sq := averagedWeightProfile.splitByRowEquiv β r Φ smallModulus with hsq
  have hpi : Uniform2 (fun o (α : Φ × Fin (r + 1)) => (sQ (B' o) α, sq (Z o) α)) :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv ((sQ.prodCongr sq).trans
      (Equiv.arrowProdEquivProdArrow (Φ × Fin (r + 1)) (fun _ => WeightedStepFiberCompatibility.Box fun _ : Unit × Fin (segmentDegree β r + 1) => Q)
        (fun _ => WeightedStepFiberCompatibility.Box fun _ : Unit × Fin (segmentDegree β r + 1) => smallModulus)).symm)) _ hu
  obtain ⟨hPairNondeg, hind⟩ := (nondegenerate_family_iff (E := fun α o => (sQ (B' o) α, sq (Z o) α))).1 hpi
  obtain ⟨hB', -, -⟩ := nondegenerate_pair_iff.1 hu
  have hsB : Uniform2 fun o => sQ (B' o) := TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv sQ) _ hB'
  obtain ⟨hBNondeg, hBIndep⟩ := (nondegenerate_family_iff (E := fun α o => sQ (B' o) α)).1 hsB
  have hX : Uniform2 fun o => liftAdd (B' o) (Z o) := TransferCertificate.nondegenerate_comp_balanced IsAdmissibleZeta.shiftAdd_isBalanced _ hu
  set F := partitionValue w.A.toEquivariantModel B' with hF
  have hPartEqF : partitionValue w.A.toEquivariantModel (fun o => sQ (B' o)) = F := by
    have hk : Setoid.ker (fun o => sQ (B' o)) = Setoid.ker B' :=
      Setoid.ext fun a b => by
        show sQ (B' a) = sQ (B' b) ↔ B' a = B' b
        exact sQ.injective.eq_iff
    rw [hF]
    unfold partitionValue
    rw [hk]
  have hFf : coneSum Finset.univ (fun α => partitionValue w.A.toEquivariantModel (fun o => sQ (B' o) α)) = F := by
    rw [ZeroEstimates.finset_box_sum_partition_eq_joint w.A hBIndep fun α => (hBNondeg α).1]
    exact hPartEqF
  set x : Φ × Fin (r + 1) → w.A.M.F := fun α =>
    (averagedWeightProfile.matrixBlock h η β r k₀ Q weights α).Y fun o => liftAdd (sQ (B' o) α) (sq (Z o) α) with hx
  set f : Φ × Fin (r + 1) → w.A.M.F := fun α => partitionValue w.A.toEquivariantModel (fun o => sQ (B' o) α) with hf
  have hxc : ∀ α, x α ∈ stabilizerSlice w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α => by
    have hCombNondeg : Uniform2 fun o => liftAdd (sQ (B' o) α) (sq (Z o) α) :=
      TransferCertificate.nondegenerate_comp_balanced IsAdmissibleZeta.shiftAdd_isBalanced _ (hPairNondeg α)
    exact ⟨((averagedWeightProfile.matrixBlock h η β r k₀ Q weights α).fix _ hCombNondeg).mono
        (Locality.determined_comp (fun o => (sQ (B' o) α, sq (Z o) α)) fun p => liftAdd p.1 p.2),
      (averagedWeightProfile.matrixBlock h η β r k₀ Q weights α).mean _ hCombNondeg⟩
  have hfc : ∀ α, f α ∈ stabilizerSlice w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α =>
    ⟨(partitionElement_fixedByStabilizer (hBNondeg α).1).mono (Locality.determined_comp (fun o => (sQ (B' o) α, sq (Z o) α)) Prod.fst),
      TransferCertificate.partitionElement_firstMoment_zero _ (hBNondeg α).1⟩
  have hsplit : pairing2 (coneSum Finset.univ x) F = ∑ α, pairing2 (x α) (f α) := by
    rw [← hFf]
    exact PrimePowerApproximation.IndependentSums.gram_boxSum_of_indep hind hxc hfc
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  set M : ℕ := Fintype.card (GridParameters Φ β r) with hM
  have hRpowSevenNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 := Real.rpow_nonneg (by linarith) _
  have hRpowSixNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg (by linarith) _
  have hBoxSumLe : pairing2 (coneSum Finset.univ x) F ≤ N * PrimePowerApproximation.lowDigitSum sc 7 := by
    rw [hsplit]
    calc ∑ α, pairing2 (x α) (f α) ≤ ∑ _α : Φ × Fin (r + 1), PrimePowerApproximation.lowDigitSum sc 7 :=
          Finset.sum_le_sum fun α _ => hSpec hN hRMonoRight hS hLogQLower hTPowQ hAuxCond weights α (fun o => sQ (B' o) α)
            (fun o => sq (Z o) α) (hPairNondeg α)
      _ = N * PrimePowerApproximation.lowDigitSum sc 7 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (TransferCertificate.comap2 (averagedWeightProfile.splitByRowEquiv β r Φ Q) (TransferCertificate.uniform_fibers_equiv (averagedWeightProfile.splitByRowEquiv β r Φ Q))
      (StructuralData.stack fun α => averagedWeightProfile.matrixBlock h η β r k₀ Q weights α)).Y (fun o => liftAdd (B' o) (Z o)) = coneSum Finset.univ x := rfl
  have hd := hB _ hX
  rw [hG] at hd
  have habs := abs_le.1 (MetricCone.abs_inner_sub_le_norm_mul_dist F
    ((threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o)))
    (coneSum Finset.univ x))
  rw [inner_comm F, inner_comm F] at habs
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hNormFSqEq : norm2 F ^ 2 = (M : ℝ) * Real.log Q := by
    rw [hF, normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hB'.1, Uniform2.H hB', Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [Nat.cast_pow, Real.log_pow]
  have hQLeBound : (Q : ℝ) ≤ modulus7 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := segmentDegree β r)
    have b : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ _)]
    have c := one_le_pow₀ hOneLeT (n := 10)
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c)) hQLeAux
  have hLNonneg5 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hL : 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by linarith [Real.log_le_log hQPos hQLeBound]) hQCond
  have hnum := rpow_tower_sq_mul_le hOneLeT hLNonneg5 hL
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      nlinarith
  have hScaledNormFLe : PrimePowerApproximation.lowDigitSum sc 6 * norm2 F ≤ PrimePowerApproximation.lowDigitSum sc 7 * M := by
    have ha : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 * norm2 F := mul_nonneg hRpowSixNonneg (normOf_nonneg _)
    have hb : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 * M := mul_nonneg hRpowSevenNonneg (Nat.cast_nonneg _)
    refine (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 ?_
    rw [mul_pow, hNormFSqEq, mul_pow]
    have h7 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 ^ 2 := sq_nonneg _
    calc PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * ((M : ℝ) * Real.log Q) = (M : ℝ) * (PrimePowerApproximation.lowDigitSum sc 6 ^ 2 * Real.log Q) := by ring
      _ ≤ (M : ℝ) * PrimePowerApproximation.lowDigitSum sc 7 ^ 2 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
      _ ≤ PrimePowerApproximation.lowDigitSum sc 7 ^ 2 * (M : ℝ) ^ 2 := by nlinarith
  have hNM : (N : ℝ) ≤ M := by
    have : N ≤ M := by
      simp only [hN', hM, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact_mod_cast this
  have hdn : norm2 F * dist ((threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o)))
      (coneSum Finset.univ x) ≤ PrimePowerApproximation.lowDigitSum sc 6 * norm2 F := by
    rw [mul_comm (PrimePowerApproximation.lowDigitSum sc 6)]
    exact mul_le_mul_of_nonneg_left hd (normOf_nonneg _)
  have hC : 2 * (PrimePowerApproximation.lowDigitSum sc 7 * M) ≤ max C₃ 2 * PrimePowerApproximation.lowDigitSum sc 7 * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hRpowSevenNonneg (Nat.cast_nonneg _))
  have hNe : (N : ℝ) * PrimePowerApproximation.lowDigitSum sc 7 ≤ PrimePowerApproximation.lowDigitSum sc 7 * M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNM hRpowSevenNonneg
  linarith [habs.2]

end ZetaTheory.SieveParams.AveragedGram
