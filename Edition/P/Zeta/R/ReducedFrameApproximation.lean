/- Reading edition
Shows shifted coordinates stay nondegenerate and that, for most good primes, reductions of
the pushed family and its frame components are within T^(−1/2) or 3/T of their targets.
-/

module

public import P.Zeta.N.NodeRowTransform
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.R.RationalApproximantToleranceEnlargement
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.P.PartitionPathApproximationBounds
public import P.ZeroEstimates.C.ConeShiftInvarianceAndReductionError
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.Zeta.P.PolynomialLogErrorBudget
public import P.Zeta.W.WeightedPrefixPartitionSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Pair

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem nondegenerate_shifted_coord (v : IntegralProjectivePoint) (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α))
    (hNondegPair10 : Uniform2 (pair2 X A)) (α : Φ × Fin (r + 1)) :
    Uniform2 (fun o => addLift (A o) (transformRows v (lift (X o))) α) := by
  obtain ⟨-, hA, hIndepA2⟩ := nondegenerate_pair_iff.1 hNondegPair10
  have hNondeg27 : Uniform2 fun o => A o α := ((nondegenerate_family_iff (E := fun α o => A o α)).1 hA).1 α
  have hi : Indep (fun o => A o α) X :=
    FiniteProbability.indep_of_determined_left (Y := fun o => A o α) hIndepA2.symm (fun ω ω' h => congrFun h α)
  exact (Indep.shearMatrix hNondeg27 hi fun x => Equiv.addRight (((transformRows v (lift x) α : ℤ)) : ZMod (Q α))).1

private theorem approximationError_small_le {T : ℝ} (hT : 100 ≤ T) : hKBound6 (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have hTPos4 : 0 < T := by linarith
  unfold hKBound6
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hTPos4.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hInvFourthMulTEq : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have hHalfInvSqEq : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [hInvFourthMulTEq, hHalfInvSqEq]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

private theorem mul_e_le_rpow_neg_half {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {N : ℝ} (hN : N ≤ sc.T ^ (1 / 1000 : ℝ)) :
    N * sc.e ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have he := hScaled8.2.2
  have he0 := sc.tPowInvPos
  rcases le_or_gt N 0 with hNSign | hNSign
  · have : N * sc.e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hNSign he0.le
    exact this.trans (Real.rpow_nonneg hTPos4.le _)
  calc N * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) := mul_le_mul hN he he0.le (by positivity)
    _ = sc.T ^ ((1 / 1000 : ℝ) + (-20)) := (Real.rpow_add hTPos4 _ _).symm
    _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem reduced_pushed_dist_le_mostly {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (g α)) (hLogBound28 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α)) (hNondegPair10 : Uniform2 (pair2 X A)) :
    sc.ω.ForMostGoodPrimes (sc.T ^ (-(1 / 2 : ℝ))) fun P =>
      dist (w.A.restrictValue P (pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A)))
        (coneSum Finset.univ (fun α => wt ρ₀ α •
            w.A.restrictValue P ((J α).Y fun o => addLift (A o) (transformRows v (lift (X o))) α)) ⊞₂
          mixRows (w.A.res P) (fun α o => A o α) (wt ρ₀)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hT := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have he0 := sc.tPowInvPos
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨-, hA, -⟩ := nondegenerate_pair_iff.1 hNondegPair10
  obtain ⟨hNondeg27, hAI⟩ := (nondegenerate_family_iff (E := fun α o => A o α)).1 hA
  have hB := nondegenerate_shifted_coord v X A hNondegPair10
  have hwt : ∀ α : Φ × Fin (r + 1), (wt ρ₀ α : ℝ) ≤ sc.T := by
    intro α
    have h1 : ((r - (α.2 : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r _
    simp only [wt, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hTenPowTenLeT : (10 : ℝ) ^ 10 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hScaled8.1
  have hEMulTPowLeOne : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hScaled8.2.2
    have hTRpowTwentyEq : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 20
    rw [Real.rpow_neg hTPos4.le, hTRpowTwentyEq] at h
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hTMulELeOne : sc.T * sc.e ≤ 1 := by
    have h := e_le_inv_T hOneLeT he0 hEMulTPowLeOne
    calc sc.T * sc.e ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_left h hTPos4.le
      _ = 1 := mul_inv_cancel₀ hTPos4.ne'
  obtain ⟨hTLe, hGEstimate, hExpAux, hTPowAux, he1⟩ := scale_bounds_of_small_e hOneLeT hTLeG he0 hEMulTPowLeOne
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT.trans hTLeG
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.lambdaLe
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) + 1 with hNEq3
  have hN1 : (1 : ℝ) ≤ N := by simp [hNEq3]; positivity
  have hN2 : (N : ℝ) ≤ 2 * sc.T := by
    have : (N : ℝ) = Fintype.card (Φ × Fin (r + 1)) + 1 := by simp [hNEq3]
    linarith
  set B := fun α : Φ × Fin (r + 1) => fun o => addLift (A o) (transformRows v (lift (X o))) α with hSumEq17
  have hentry : pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A) =
      (coneSum Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂ mixRows w.A.toEquivariantModel (fun α o => A o α) (wt ρ₀) := by
    rw [← prefix_partition_sum_eq_mixRows w.A.toEquivariantModel ⟨2, by norm_num, by norm_num⟩ ρ₀ A hA]
    rfl
  have hUnivSpec2 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.PathApproximation (wt ρ₀ α • (J α).Y (B α)) (sc.T * sc.G) (sc.T * sc.G) (sc.T * sc.e) := by
    intro α _
    refine Setup2.PathApproximation.mono (w := w) (Setup2.PathApproximation.smul w ((J α).approx _ (hB α)) (wt ρ₀ α)) ?_ ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) he0.le
  have hEachMoment : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), (wt ρ₀ α • (J α).Y (B α)).mean2 = 0 := by
    intro α _
    rw [Filtration2.degree_smul, (J α).mean _ (hB α), mul_zero]
  obtain ⟨hUnivFirst, hUnivSecond⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (by simp [hNEq3]) (by simp [hNEq3])
    (fun α => wt ρ₀ α • (J α).Y (B α)) (fun _ => 1) sc.ω (e₁ := sc.e) hEachMoment hUnivSpec2 (fun _ _ => le_rfl)
    (by nlinarith) (mul_nonneg hTPos4.le (by linarith)) (mul_pos hTPos4 he0) hTMulELeOne he0 rfl
    (combined_error_le_Lambda hOneLeT hTMulELeOne hTLe hGEstimate hExpAux he0 (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) (hTenPowTenLeT.trans hTLe)) hN1
      (by linarith) hOneLeG hΛ)
  have hUnivSpec : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.PathApproximation (wt ρ₀ α • partitionValue w.A.toEquivariantModel (fun o => A o α)) (10 * sc.T ^ 6) (4000 * sc.T ^ 2)
        (sc.T * (sc.T ^ 3)⁻¹) := by
    intro α _
    have hH : H (fun o => A o α) ≤ sc.T ^ 2 := by
      refine (ZeroEstimates.entropy_le_log_card (hNondeg27 α).1).trans ?_
      rw [ZMod.card]
      nlinarith [hLogBound28 α]
    have hInvTCubeLeOne : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
    refine Setup2.PathApproximation.mono (w := w) (Setup2.PathApproximation.smul w (pathApprox_partitionElement w (hNondeg27 α).1 hOneLeT (by positivity) hInvTCubeLeOne hH)
      (wt ρ₀ α)) ?_ ?_ ?_
    · rw [div_inv_eq_mul]
      calc (wt ρ₀ α : ℝ) * (10 * sc.T ^ 2 * sc.T ^ 3) ≤ sc.T * (10 * sc.T ^ 2 * sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ = 10 * sc.T ^ 6 := by ring
    · calc (wt ρ₀ α : ℝ) * (2000 * (sc.T + 1)) ≤ sc.T * (2000 * (sc.T + 1)) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ ≤ 4000 * sc.T ^ 2 := by nlinarith
    · exact mul_le_mul_of_nonneg_right (hwt α) (by positivity)
  have hUnivSpec3 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      (wt ρ₀ α • partitionValue w.A.toEquivariantModel (fun o => A o α)).mean2 = 0 := by
    intro α _
    have h0 : (partitionValue w.A.toEquivariantModel fun o => A o α).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hNondeg27 α).1)).1
    rw [Filtration2.degree_smul, h0, mul_zero]
  obtain ⟨hPa, -⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (by simp [hNEq3]) (by simp [hNEq3])
    (fun α => wt ρ₀ α • partitionValue w.A.toEquivariantModel (fun o => A o α)) (fun _ => 1) sc.ω (e₁ := 1) hUnivSpec3 hUnivSpec
    (fun _ _ => le_rfl) (by nlinarith [pow_le_pow_left₀ (by norm_num) hOneLeT 6]) (by positivity) (by positivity)
    (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ hOneLeT (n := 2)]) one_pos rfl
    (specialized_error_le_Lambda hTenPowTenLeT hN1 hN2 hTPowAux hΛ)
  simp only [one_smul] at hUnivFirst hUnivSecond hPa
  have hWeightedSpec : w.PathApproximation (mixRows w.A.toEquivariantModel (fun α o => A o α) (wt ρ₀)) _ _ _ := hPa
  set S₁ : ℝ := N * (sc.T * sc.G + 2) with hS₁
  set S₂ : ℝ := N * (10 * sc.T ^ 6 + 2) with hS₂
  set combinedBound : ℝ := 2 * S₁ + 2 * S₂ + 2 with hSLeB
  set L : ℝ := sc.G / sc.e with hL
  have hSOneNonneg : 0 ≤ S₁ := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have hSTwoNonneg : 0 ≤ S₂ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK : 0 < (L ^ 10)⁻¹ := inv_pos.2 (pow_pos (div_pos (by linarith) he0) 10)
  have h3 := w.forMost_reduce_boxAdd_error_le hUnivFirst hWeightedSpec he0 (S := combinedBound) (by linarith) (by linarith) hK sc.ω
  have imported_bound_spec := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hUnivSecond h3
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω imported_bound_spec ?_ ?_
  · exact lower_tail_factor_le_two_div_pow hTenPowTenLeT hTMulELeOne hEMulTPowLeOne hTLe hTPowAux hGEstimate hExpAux he0 hN1 hN2 hOneLeG hΛ
  · intro P _ ⟨hPJ, hPSecond⟩
    have hReducedSumEq : (coneSum Finset.univ fun α => w.A.restrictValue P (wt ρ₀ α • (J α).Y (B α))) =
        coneSum Finset.univ fun α => wt ρ₀ α • w.A.restrictValue P ((J α).Y (B α)) := by
      congr 1
      funext α
      exact ArithmeticModel.reduce_smul P _ _
    rw [hReducedSumEq] at hPJ
    have hReduceWeightedEq : w.A.restrictValue P (mixRows w.A.toEquivariantModel (fun α o => A o α) (wt ρ₀)) =
        mixRows (w.A.res P) (fun α o => A o α) (wt ρ₀) := reduceFiltration_mixRows_prime w P hAI (fun α => (hNondeg27 α).1) (wt ρ₀)
    rw [hReduceWeightedEq] at hPSecond
    rw [hentry]
    refine (dist_triangle _ (w.A.restrictValue P (coneSum Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂
      mixRows (w.A.res P) (fun α o => A o α) (wt ρ₀)) _).trans ?_
    refine (add_le_add hPSecond ((dist_box_eq_of_compatible _ _ _ _).trans (add_le_add hPJ (le_of_eq (dist_self _))))).trans ?_
    exact graded_piece_map_le hTenPowTenLeT hTMulELeOne hEMulTPowLeOne he0 hTLe hTPowAux hGEstimate hExpAux hN1 hN2 hOneLeG

theorem frame_component_dist_le_mostly {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (g α)) (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α)) (hNondegPair10 : Uniform2 (pair2 X A)) :
    sc.ω.ForMostGoodPrimes (sc.T ^ (-(1 / 2 : ℝ))) fun P => ∀ α, ∀ E' : SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 E' →
      prob (fun o => E' o ≠ project2 _ (lift2 fun o' => addLift (A o') (transformRows v (lift (X o'))) α) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
      dist (w.A.restrictValue P ((J α).Y fun o => addLift (A o) (transformRows v (lift (X o))) α)) (w.cone2 P sc.n (g α) E') ≤
        3 / sc.T := by
  classical
  have hT := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hInvTPos : 0 < sc.T⁻¹ := by positivity
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.tPowInvPos.le hTPos4.le
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ hTPos4]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ hTPos4.ne'
      have := sc.power_bound
      rw [one_div] at this
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.tauBound2]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one hInvTPos.le (by rw [inv_le_one₀ hTPos4]; linarith) (by norm_num)
    have : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have hPrimePowLeYPow : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.bounded2 P hP).2 _
  have hq : ∀ (q : ℕ) [NeZero q], 10 * sc.Y ^ sc.n ≤ sc.τ * q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ sc.τ := by
    intro q _ hq P hP
    have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hQPos]
    have := hPrimePowLeYPow P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.bounded2 P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.depthBound2
  have hN : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.ω.ForMostGoodPrimes sc.e fun P =>
      ∀ E' : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        IsApproximateReduction (3 * (sc.T ^ 4)⁻¹) E' (lift2 fun o => addLift (A o) (transformRows v (lift (X o))) α) →
        dist (w.A.restrictValue P ((J α).Y fun o => addLift (A o) (transformRows v (lift (X o))) α)) (w.cone2 P sc.n (g α) E') ≤
          sc.e + 4 * hKBound6 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T := by
    intro α _
    obtain ⟨J', hJ'⟩ := Setup2.RationalApproximantFamily.of_radius_le w (J α).toRationalApproximantFamily (J α).toBoundedStep (J α).le_one hτ' hτ2
      (hq (Q α) (J α).hat) hh
    have h := J'.names _ (nondegenerate_shifted_coord v X A hNondegPair10 α)
    rw [hJ'] at h
    exact h
  have imported_bound_spec := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e) _ hN
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω imported_bound_spec ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_e_le_rpow_neg_half hScaled8 hnm
  · intro P _ hP α E' hESpec hpr
    have h := hP α (Finset.mem_univ _) E' ⟨hESpec, hpr⟩
    have hk := approximationError_small_le hT
    have he1 : sc.e ≤ sc.T⁻¹ := by have := sc.power_bound; rwa [one_div] at this
    rw [div_eq_mul_inv]
    linarith


end ZetaTheory.Pair
