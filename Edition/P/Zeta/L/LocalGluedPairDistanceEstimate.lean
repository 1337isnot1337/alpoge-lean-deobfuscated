/- Reading edition
Combines coordinate independence, a merged lower coordinate comparison, and a squared cone
distance inequality to bound the local glued pair error.
-/

module

public import P.Zeta.A.ActionReweightingAndCarryDefinitions
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.Zeta.B.BasicNormBounds
public import P.Zeta.R.RandomUpperShiftsAndGramLowerBound
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.LocalGluedComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests


namespace ConeDistanceEstimates

theorem box_dist_sq_le_of_gram_le {w : ZeroEstimates.Setup2} (u v b F : w.A.M.F) {ε : ℝ} (hd : dist (v ⊞₂ F) b ≤ ε)
    (hip : pairing2 b u ≤ pairing2 F u) :
    dist ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u) ^ 2 ≤ 2 * norm2 u * ε + ε ^ 2 - 2 * pairing2 u v := by
  have h1 : dist ((u ⊞₂ v) ⊞₂ F) (v ⊞₂ F) ≤ norm2 u := by
    have h := MetricCone.dist_box_eq_of_compatible (u ⊞₂ v) F v F
    have h' := MetricCone.dist_box_eq_of_compatible u v 0 v
    rw [MetricCone.zero_box, dist_self, add_zero] at h'
    rw [dist_self, add_zero] at h
    exact h.trans h'
  have hA : 0 ≤ dist ((u ⊞₂ v) ⊞₂ F) b := dist_nonneg
  have h2 : dist ((u ⊞₂ v) ⊞₂ F) b ≤ norm2 u + ε :=
    (dist_triangle _ (v ⊞₂ F) _).trans (add_le_add h1 hd)
  have h3 : dist ((u ⊞₂ v) ⊞₂ F) b ^ 2 ≤ (norm2 u + ε) ^ 2 := pow_le_pow_left₀ hA h2 2
  have e1 := MetricCone.dist_sq_eq_norm_sq_sub_inner ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u)
  have e2 := MetricCone.dist_sq_eq_norm_sq_sub_inner ((u ⊞₂ v) ⊞₂ F) b
  have hInnerAux := MetricCone.normOf_box_sq b u
  have hInnerLeft := MetricCone.inner_box_left_of_compatible ((u ⊞₂ v) ⊞₂ F) b u
  have hInnerU := MetricCone.inner_box_left_of_compatible u (u ⊞₂ v) F
  have hCompat := AuxiliaryTheory.MetricCone.MetricCone2.gram_box_self_right u v
  have c1 := MetricCone.inner_comm ((u ⊞₂ v) ⊞₂ F) u
  have c2 := MetricCone.inner_comm F u
  linarith

theorem low_indep_up {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {X : SampleDomain → Box Q} (hX : Uniform2 X) (π : Pl) :
    Indep (fun o => X o (e.lo π)) (fun o => X o (e.up π)) := by
  classical
  have hsplit : Uniform2 (pair2 (fun o (i : {α // α = e.lo π}) => X o i)
      (fun o (i : {α // ¬ α = e.lo π}) => X o i)) :=
    Locality.nondegenerate_comp_equiv hX (Equiv.piEquivPiSubtypeProd (fun α => α = e.lo π) fun α => ZMod (Q α))
  have hUpNeLo : e.up π ≠ e.lo π := fun h => by
    have h' := e.injective h
    simp at h'
  refine (nondegenerate_pair_iff.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · exact congrFun h ⟨e.lo π, rfl⟩
  · exact congrFun h ⟨e.up π, hUpNeLo⟩

theorem merged_low_partition_dist_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : PairDecomposition Pl Rest σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a Q α)] (hCompatible5 : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2) (hT : PrimePowerApproximation.isAdmissible2 sc) (hlo : 3 ≤ sc.lo)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α)) (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π)))
    (X : SampleDomain → Box (e.scaledModuli a Q)) (hX : Uniform2 X) (π : Pl) :
    dist ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o)) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => X o (e.up π)))
      ((J' (e.lo π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.lo π)) ⊞₂
        partitionValue w.A.toEquivariantModel (fun o => X o (e.up π))) ≤ 50 * sc.e := by
  classical
  have hCoordNondeg : ∀ α, Uniform2 fun o => X o α := (nondegenerate_family_iff.1 hX).1
  have hI := low_indep_up (e := e) hX π
  have affine_height_le_projection_add_const : Uniform2 fun o => lowerResidueProj e a π (X o) :=
    nondegenerate_comp_balanced (lower_residue_proj_balanced e hCompatible5 π) X hX
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hqa : e.scaledModuli a Q (e.up π) = a * Q (e.up π) := by simp [PairDecomposition.scaledModuli, PairDecomposition.up]
  have hScaleLo : e.scaledModuli a Q (e.lo π) = Q (e.lo π) / a := by simp [PairDecomposition.scaledModuli, PairDecomposition.lo]
  have hcop : ∀ P ∈ sc.ω.S, Nat.Coprime a P := fun P hP => by
    have h3 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := hlo.trans (sc.bounded2 P hP).1
    rcases (show a = 1 ∨ a = 2 by have := hCompatible5.1; omega) with h | h
    · rw [h]; exact Nat.coprime_one_left _
    · rw [h]
      refine (Nat.coprime_primes Nat.prime_two P.2).2 fun h2 => ?_
      have : ((P : ℕ) : ℝ) = 2 := by exact_mod_cast h2.symm
      linarith
  have hcard : (Fintype.card (ZMod (e.scaledModuli a Q (e.up π))) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card, hqa]
    have hUpperQPos : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQe : (Q (e.up π) : ℝ) ≤ Real.exp (sc.T ^ (1 / 1000 : ℝ)) := by
      rw [← Real.exp_log hUpperQPos]; exact Real.exp_le_exp.2 (hLogQBound4 _)
    have ha : (a : ℝ) ≤ Real.exp 1 := by
      have : (a : ℝ) ≤ 2 := by exact_mod_cast hALeTwo2
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    have hHundredLeT : (100 : ℝ) ≤ sc.T :=
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ sc.T := hT.1
    have hSmallPowLeHalf := PrimePowerApproximation.IndependentSums.rpow_one_div_thousand_le_half hHundredLeT
    push_cast
    calc (a : ℝ) * Q (e.up π) ≤ Real.exp 1 * Real.exp (sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul ha hQe hUpperQPos.le (Real.exp_pos _).le
      _ = Real.exp (1 + sc.T ^ (1 / 1000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hpr : prob (fun o => lift2 (fun o => lowerResidueProj e a π (X o)) o ≠
      (((X o (e.up π)).val % a : ℕ) : ℤ) + a * lift2 (fun o => X o (e.lo π)) o) ≤ sc.τ / 4 := by
    have heq : ∀ o, lift2 (fun o => lowerResidueProj e a π (X o)) o =
        (((X o (e.up π)).val % a : ℕ) : ℤ) + a * lift2 (fun o => X o (e.lo π)) o := by
      intro o
      have hValLt : (X o (e.lo π)).val < Q (e.lo π) / a := by
        exact (ZMod.val_lt (X o (e.lo π))).trans_eq hScaleLo
      have hr : (X o (e.up π)).val % a < a := Nat.mod_lt _ hCompatible5.1
      have hdvd : a * (Q (e.lo π) / a) = Q (e.lo π) := Nat.mul_div_cancel' (hCompatible5.2 π)
      have hlt : a * (X o (e.lo π)).val + (X o (e.up π)).val % a < Q (e.lo π) := by
        have : a * (X o (e.lo π)).val + a ≤ a * (Q (e.lo π) / a) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hValLt
        omega
      simp only [lift2, lowerResidueProj, PairDecomposition.recoveredLowerValue, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast; ring
    rw [FiniteProbability.prob_eq_zero_of_impossible (fun o ho => ho (heq o))]
    linarith [sc.tauPos]
  exact SelectedCoordinatePairs.dist_partition_sums_of_affine_relation w (hVanishing π) (J' (e.lo π)) hCompatible5.1 hcop (hCoordNondeg _).1 hcard (hCoordNondeg _) hI
    (fun L : ZMod (e.scaledModuli a Q (e.up π)) => ((L.val % a : ℕ) : ℤ)) affine_height_le_projection_add_const hpr

end ConeDistanceEstimates

namespace LowerCoordinateComparison

theorem dist_le_inv_cuberoot_of_sq_bound {T e d nu mu5 rho6 : ℝ} (hT2700 : (2700 : ℝ) ≤ T) (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ))
    (hNuNonneg8 : 0 ≤ nu) (hNuSqLe3 : nu ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hEncodeNonneg : 0 ≤ mu5)
    (hMuSqLe : mu5 ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hip : -(50 * e * mu5) ≤ rho6) (hPowDvdPow : 0 ≤ d)
    (hsq : d ^ 2 ≤ 2 * nu * (50 * e) + (50 * e) ^ 2 - 2 * rho6) :
    d ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hSmallPowLeHalf : T ^ (1 / 1000 : ℝ) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hTwoTLe : 2 * T ≤ T ^ 2 := by nlinarith
  have hNuLeT : nu ≤ T := by
    rw [← Real.sqrt_sq hNuNonneg8, ← Real.sqrt_sq hTPos4.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hEncodeLeT : mu5 ≤ T := by
    rw [← Real.sqrt_sq hEncodeNonneg, ← Real.sqrt_sq hTPos4.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hEPowLe : e * T ^ 20 ≤ 1 := by
    have h1 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg hTPos4.le]; norm_cast
    have h2 := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ T ^ 20)
    rwa [h1, inv_mul_cancel₀ (by positivity)] at h2
  have he1 : e ≤ 1 := by
    have : (1 : ℝ) ≤ T ^ 20 := one_le_pow₀ hOneLeT5
    nlinarith
  have hTPowBound : (2700 : ℝ) ≤ T ^ 17 := hT2700.trans (le_self_pow₀ hOneLeT5 (by norm_num))
  have hEBound : 2700 * e * T ^ 3 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hTPowBound (by positivity : (0 : ℝ) ≤ e * T ^ 3)
    have e1 : e * T ^ 3 * T ^ 17 = e * T ^ 20 := by ring
    linarith
  have hDSqLe : d ^ 2 ≤ 2700 * e * T := by
    have h1 := mul_le_mul_of_nonneg_left hNuLeT (by positivity : (0 : ℝ) ≤ e)
    have h2 := mul_le_mul_of_nonneg_left hEncodeLeT (by positivity : (0 : ℝ) ≤ e)
    have h3 : e * e ≤ e * T := mul_le_mul_of_nonneg_left (by linarith) he0
    nlinarith
  have hs : 2700 * e * T ≤ (T⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have : 2700 * e * T * T ^ 2 = 2700 * e * T ^ 3 := by ring
    linarith
  have hTi : T⁻¹ ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hDLeInv : d ≤ T⁻¹ := by
    rw [← Real.sqrt_sq hPowDvdPow, ← Real.sqrt_sq (inv_pos.2 hTPos4).le]; exact Real.sqrt_le_sqrt (by linarith)
  exact hDLeInv.trans hTi

end LowerCoordinateComparison

theorem glued_pair_dist_le_scale_one {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype Rest] {e : PairDecomposition Pl Rest σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a q) (hCompatible5 : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn3 : 1 ≤ Hn) (hGapBound4 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hIndexJ : 4 ≤ J)
    (hQGrowth : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α)) (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π)))
    (X : SampleDomain → Box (e.scaledModuli a Q)) (hX : Uniform2 X) (π : Pl) :
    dist (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π)) ⊞₂
          (hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o))) ⊞₂
          partitionValue w.A.toEquivariantModel (fun o => X o (e.up π)))
      (((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π)) ⊞₂
          (J' (e.lo π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.lo π))) ⊞₂
          partitionValue w.A.toEquivariantModel (fun o => X o (e.up π))) ≤ PrimePowerApproximation.lowDigitSum sc 1 := by

  classical
  have hCoordNondeg : ∀ α, Uniform2 fun o => X o α := (nondegenerate_family_iff.1 hX).1
  have hI := ConeDistanceEstimates.low_indep_up (e := e) hX π
  have hLocUp : Loc (fun o => X o (e.up π)) := (hCoordNondeg _).1
  have affine_height_le_projection_add_const : Uniform2 fun o => lowerResidueProj e a π (X o) := nondegenerate_comp_balanced (lower_residue_proj_balanced e hCompatible5 π) X hX
  have hFixedUp : Invariant2 (fun o => X o (e.up π)) ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π))) :=
    (J' (e.up π)).toRationalApproximantFamily.toStructuralData.fix _ (hCoordNondeg _)
  have hFixedLo : Invariant2 (fun o => X o (e.lo π)) ((J' (e.lo π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.lo π))) :=
    (J' (e.lo π)).toRationalApproximantFamily.toStructuralData.fix _ (hCoordNondeg _)
  have hPolarLo : InFixedPolar ((J' (e.lo π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.lo π))) :=
    polar_of_mean_zero_of_dimensionProduct w.A.prod ((J' (e.lo π)).toRationalApproximantFamily.toStructuralData.mean _ (hCoordNondeg _))
  have hFixedPart : Invariant2 (fun o => X o (e.up π)) (partitionValue w.A.toEquivariantModel (fun o => X o (e.up π))) := partitionElement_fixedByStabilizer hLocUp
  have hb := DigitPartitionGeometry.gram_box_of_indep hI hPolarLo hFixedLo hFixedPart hFixedUp
  have hDistA := (dist_box_and_assoc_of_indep hI hPolarLo hFixedLo hFixedPart hFixedUp).2
  have hDistB := (dist_box_and_assoc_of_indep hI hPolarLo hFixedLo hFixedUp hFixedPart).2
  have hQGrowth2 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π) := fun π =>
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hOneLeHn3) (Nat.cast_nonneg _))
      (hQGrowth π)
  have hKey := ConeDistanceEstimates.merged_low_partition_dist_le hCompatible5 hALeTwo2 hT hlo hLogQBound4 J' hVanishing X hX π
  have hip := UpperMergedLowGram.upper_merged_low_gram_lower_bound hCompatible5 hALeTwo2 hT hlo hQGrowth2 hLogQBound4 J' hVanishing X hX π
  have hsq := ConeDistanceEstimates.box_dist_sq_le_of_gram_le ((J' (e.up π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.up π)))
    ((hVanishing π).toRationalApproximantFamily.toStructuralData.Y (fun o => lowerResidueProj e a π (X o)))
    ((J' (e.lo π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.lo π)) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => X o (e.up π)))
    (partitionValue w.A.toEquivariantModel (fun o => X o (e.up π))) hKey hb.le
  rw [← hDistA, MetricCone.box_comm (partitionValue w.A.toEquivariantModel (fun o => X o (e.up π))), hDistB, MetricCone.box_comm
    ((J' (e.lo π)).toRationalApproximantFamily.toStructuralData.Y (fun o => X o (e.lo π)))] at hsq
  have hNuSqLe3 := PrimePowerApproximation.DigitLift.norm_sq_lift_le hT (J' (e.up π)) (hCoordNondeg (e.up π))
  have hMuSqLe := PrimePowerApproximation.DigitLift.norm_sq_lift_le hT (hVanishing π) affine_height_le_projection_add_const
  have hTLarge5 : (2700 : ℝ) ≤ sc.T :=
    calc (2700 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  exact LowerCoordinateComparison.dist_le_inv_cuberoot_of_sq_bound hTLarge5 sc.tPowInvPos.le hT.2.2 (normOf_nonneg _) hNuSqLe3 (normOf_nonneg _) hMuSqLe hip dist_nonneg hsq

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.LocalGluedComparison
