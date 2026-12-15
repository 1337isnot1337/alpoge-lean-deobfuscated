/- Reading edition
Combines elementary power estimates for large T to show that reducing the pushed
evaluation at a good prime lands within the third error level of the core shift of the
framed node and prefix sums.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions
public import P.Zeta.N.NodeShearErrorTransfer
public import P.Zeta.W.WeightedPrefixPartitionSums
public import P.Zeta.S.ShearNondegeneracyAndBudget
public import P.Zeta.R.ReducedFrameApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.PrimeReductionComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions ZetaTheory.Pair

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem two_inv_sqrt_le_level_five_div_eight {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 8 := by
  have hNegThirdPowEq : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [hNegThirdPowEq]
  have b1 := mul_rpow_le_rpow_of_exponent_gap (c := 16) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

private theorem three_error_terms_le_level_three {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 3)) := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hExpEq6 : -((1 / 3 : ℝ) ^ 3) = -(1 / 27) := by norm_num
  rw [hExpEq6]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add hTPos4, Real.rpow_sub hTPos4, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le, mul_assoc, ← Real.rpow_add hTPos4]
    norm_num
  have b1 := mul_rpow_le_rpow_of_exponent_gap (c := 3) hT (u := -(1 / 2)) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have hNinePowEstimate := mul_rpow_le_rpow_of_exponent_gap (c := 9) hT (u := 2 / 1000 - 1) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have hFortyEightPowEstimate := mul_rpow_le_rpow_of_exponent_gap (c := 48) hT (u := 3 / 1000 - 21) (v := -(1 / 27)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

theorem reduce_pushed_eval_close_to_core {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (g α))
    (hst : ∀ α, IsDecreasingProfile sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hLogBound28 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α)) (hNondegPair10 : Uniform2 (pair2 X A)) :
    sc.ω.ForMostGoodPrimes (PrimePowerApproximation.lowDigitSum sc 5 / 8) fun P =>
      ∀ E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
        (∀ α, prob (fun o => E o α ≠ project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (w.A.restrictValue P (pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A)))
          ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A)) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  classical
  obtain ⟨hTFifth, hScaleAux, hScaleBound⟩ := hScaled8
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity) hTFifth
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hNEq3
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with hTwo4
  have hOneLeA : 1 ≤ a := Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) hTFifth) (by norm_num)
  have hNLeA : (N : ℝ) ≤ a := hnm
  have hwt : ∀ α : Φ × Fin (r + 1), (ZetaTheory.Pair.wt ρ₀ α : ℝ) ≤ a := fun α => by
    refine le_trans ?_ hρ
    simp only [ZetaTheory.Pair.wt, NNReal.coe_add, NNReal.coe_natCast]
    gcongr
    exact_mod_cast Nat.sub_le r α.2
  have hr1 : (r : ℝ) + 1 ≤ 2 * a := by
    have : (r : ℝ) ≤ a := le_trans (by simp) hρ
    linarith
  have hScaleSpec := sc.tauPos
  have hNMulLogPLeA : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ a := fun P hP => by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 (sc.bounded2 P hP).2
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ a := hScaleAux
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω
    (reduced_pushed_dist_le_mostly ⟨hTFifth, hScaleAux, hScaleBound⟩ v ρ₀ hρ J hLogBound28 hnm X A hNondegPair10)
    (frame_component_dist_le_mostly ⟨hTFifth, hScaleAux, hScaleBound⟩ v J hnm X A hNondegPair10)) (by simpa [PrimePowerApproximation.lowDigitSum] using two_inv_sqrt_le_level_five_div_eight hTFifth) ?_
  rintro P hPIn ⟨hOneLe, hCTwoLe⟩ E hE hDetermined
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPIn
  obtain ⟨E₁, hFirstExtension, hShearWithin, hShearApprox⟩ := exists_nondegenerate_pair_approximation X A hNondegPair10 E hE hDetermined
  obtain ⟨hENondeg, hA, -⟩ := nondegenerate_pair_iff.1 hFirstExtension
  have hTransformedPair := nondegenerate_pair_transform_left v hFirstExtension
  obtain ⟨hI, hU⟩ := mutuallyIndep_of_nondegenerate_pair hTransformedPair
  let κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ sc.n) := fun α z => (((z.val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  let E' : Φ × Fin (r + 1) → SampleDomain → ZMod ((P : ℕ) ^ sc.n) := fun α o => nodeTransform v (E₁ o) α + κ α (A o α)
  have hEachEPrimeNondeg : ∀ α, Uniform2 (E' α) := fun α => by
    obtain ⟨hF, -, hi⟩ := nondegenerate_pair_iff.1 (hU α)
    exact (Indep.shearMatrix hF hi fun c => Equiv.addRight (κ α c)).1
  have hMismatchBound : ∀ α, prob (fun o => E' α o ≠ project2 _ (lift2 fun o' => addLift (A o') (transformRows v (lift (X o'))) α) o) ≤
      3 * (sc.T ^ 4)⁻¹ := fun α => by
    have h := prob_shifted_mismatch_le v hWitness X A hNondegPair10 E₁ (q₀ := ∑ β, (Q' β : ℝ))
      (fun β => Finset.single_le_sum (fun β _ => Nat.cast_nonneg (Q' β)) (Finset.mem_univ β)) hShearApprox α
    refine le_trans h (error_sum_le_three_inv_pow_four hTFifth hTwo4 hScaleBound sc.tPowInvPos sc.tauBound2 ?_ ?_)
    · have hRatioNonneg15 : 0 ≤ sc.τ / sc.T := by positivity
      exact mul_le_mul hr1 (mul_le_mul_of_nonneg_right hNLeA hRatioNonneg15) (by positivity) (by positivity)
    · have hQAlphaPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hsum : ((r : ℝ) + 1) * 3 ^     r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by
        rw [Finset.mul_sum]
        calc ∑ β, ((r : ℝ) + 1) * 3 ^ r * (Q' β : ℝ) ≤ ∑ _β : Φ × Fin (r + 1), Q α * (sc.T ^ (10 : ℕ))⁻¹ := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [le_mul_inv_iff₀ (by positivity)]
              nlinarith [hQ α β]
          _ = N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by simp [hNEq3]
      have hInvTPowEqNegPow : (sc.T ^ (10 : ℕ))⁻¹ = sc.T ^ (-(10 : ℝ)) := by
        rw [Real.rpow_neg hTPos4.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ hQAlphaPos]
      calc ((r : ℝ) + 1) * 3 ^ r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := hsum
        _ ≤ a * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by gcongr
        _ = a * sc.T ^ (-(10 : ℝ)) * Q α := by rw [hInvTPowEqNegPow]; ring
  have hEachDistBound : ∀ α, dist (w.A.restrictValue P ((J α).Y fun o => addLift (A o) (transformRows v (lift (X o))) α))
      (w.cone2 P sc.n (g α) (E' α)) ≤ 3 / sc.T := fun α => hCTwoLe α (E' α) (hEachEPrimeNondeg α) (hMismatchBound α)
  have hAFamilySpec := (nondegenerate_family_iff (E := fun α o => A o α)).1 hA
  have hA' : ∀ α, Loc fun o => A o α := fun α => (hAFamilySpec.1 α).1
  have hWeightedSumRelation : coneSum Finset.univ (fun α => ZetaTheory.Pair.wt ρ₀ α • w.cone2 P sc.n (g α) (E' α)) ⊞₂
        mixRows (w.A.res P) (fun α o => A o α) (ZetaTheory.Pair.wt ρ₀) =
      (w.core P).shiftIncrement (coneSum Finset.univ (fun α => layeredDigitSum (w.sys P h7) sc.n (ZetaTheory.Pair.wt ρ₀ α • g α) (E' α)) ⊞₂
        mixRows (w.core P).W' (fun α o => A o α) (ZetaTheory.Pair.wt ρ₀)) := by
    rw [Core.pushforward_add, ZeroEstimates.shift_finsetBoxSum (w.core P), ZeroEstimates.shift_increment_mix_rows _ (w.core P) hA']
    congr 1
    congr 1
    funext α
    simp only [Setup2.cone2, h7, ↓reduceDIte]
    rw [Cone.layeredDigitSum_smul (w.sys P h7) (hst α) _ (hEachEPrimeNondeg α), Core.pushforward_smul]
  have hPairEstimate := levelSum_shift_invariant (w := w) P h7 sc.n ρ₀ hst hg (fun o => nodeTransform v (E₁ o)) A hI hU κ
  have hShearEstimate := node_frame_sum_eq_weighted (w := w) P h7 sc.n v ρ₀ hst E₁ hENondeg A hA
  have ht' : ((r : ℝ) + 1) * (2 * N * (sc.τ / sc.T)) ≤ sc.T ^ (-(84 : ℝ)) := by
    have hRatioNonneg15 : 0 ≤ sc.τ / sc.T := by positivity
    refine le_trans ?_ (prefactor_le_rpow_neg84 hTFifth hTwo4 hScaleBound sc.tPowInvPos sc.tauBound2 hScaleSpec)
    have : 2 * (N : ℝ) * (sc.τ / sc.T) ≤ 2 * a * (sc.τ / sc.T) := by gcongr
    exact mul_le_mul hr1 this (by positivity) (by positivity)
  have hTNegPowLeOne : sc.T ^ (-(84 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_trans (one_le_pow₀ (by norm_num)) hTFifth) (by norm_num)
  have hD := dist_node_frames_le (w := w) P sc.n v (scaledTable ρ₀ g) (fun φ i => isDecreasingProfile_smul3 (hst (φ, i)) _)
    (ϱ := a) (fun φ i m μ => by
      simp only [scaledTable, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      have h1 : ((g (φ, i) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hg (φ, i) m μ
      have h2 := hwt (φ, i)
      simp only [ZetaTheory.Pair.wt] at h2
      have h3 : (0 : ℝ) ≤ ((g (φ, i) m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith [NNReal.coe_nonneg ((((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀))])
    E₁ E hENondeg hE (t := 2 * N * (sc.τ / sc.T)) (by positivity) (le_trans ht' hTNegPowLeOne) hShearWithin
  have h12 : dist (coneSum Finset.univ (fun α => ZetaTheory.Pair.wt ρ₀ α •
        w.A.restrictValue P ((J α).Y fun o => addLift (A o) (transformRows v (lift (X o))) α)) ⊞₂
          mixRows (w.A.res P) (fun α o => A o α) (ZetaTheory.Pair.wt ρ₀))
      (coneSum Finset.univ (fun α => ZetaTheory.Pair.wt ρ₀ α • w.cone2 P sc.n (g α) (E' α)) ⊞₂
        mixRows (w.A.res P) (fun α o => A o α) (ZetaTheory.Pair.wt ρ₀)) ≤ a * a * 3 / sc.T := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    calc ∑ α ∈ Finset.univ, dist (ZetaTheory.Pair.wt ρ₀ α •
            w.A.restrictValue P ((J α).Y fun o => addLift (A o) (transformRows v (lift (X o))) α))
            (ZetaTheory.Pair.wt ρ₀ α • w.cone2 P sc.n (g α) (E' α))
        ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), a * (3 / sc.T) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [MetricCone.dist_smul_smul]
          exact mul_le_mul (hwt α) (hEachDistBound α) dist_nonneg (by linarith)
      _ = N * (a * (3 / sc.T)) := by simp [hNEq3]
      _ ≤ a * (a * (3 / sc.T)) := by gcongr
      _ = a * a * 3 / sc.T := by ring
  have hCoreDistBound : dist ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E₁ v ⊞₂ prefixLiftSum P ρ₀ A))
      ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A)) ≤
      dist ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E₁ v))
        ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v)) := by
    rw [Core.pushforward_add, Core.pushforward_add]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have hWeightedSumRelation2 : coneSum Finset.univ (fun α => ZetaTheory.Pair.wt ρ₀ α • w.cone2 P sc.n (g α) (E' α)) ⊞₂
        mixRows (w.A.res P) (fun α o => A o α) (ZetaTheory.Pair.wt ρ₀) =
      (w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E₁ v ⊞₂ prefixLiftSum P ρ₀ A) :=
    hWeightedSumRelation.trans ((congrArg (w.core P).shiftIncrement hPairEstimate).trans (congrArg (w.core P).shiftIncrement hShearEstimate.symm))
  have hNMulLogPNonneg : 0 ≤ (sc.n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have hk := approximationError_le_of_small hTFifth hTwo4 (by positivity) ht' hNMulLogPNonneg (hNMulLogPLeA P hPIn)
  have hCardPhiLeA : (Fintype.card Φ : ℝ) ≤ a := by
    refine le_trans ?_ hNLeA
    rw [hNEq3, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [show (0 : ℝ) ≤ Fintype.card Φ from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]
  have hz : (Fintype.card Φ : ℝ) * (4 * a * (r + 1) *
      hKBound6 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P)) ≤ 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by
    have hSqrtTermNonneg : 0 ≤ hKBound6 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P) := Real.sqrt_nonneg _
    calc (Fintype.card Φ : ℝ) * (4 * a * (r + 1) * hKBound6 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P))
        ≤ a * (4 * a * (2 * a) * (2 * sc.T ^ (-(21 : ℝ)))) := by gcongr
      _ = 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by ring
  rw [hWeightedSumRelation2] at h12
  have hfin := three_error_terms_le_level_three hTFifth hTwo4 hOneLe h12 (le_trans (le_trans hCoreDistBound hD) hz)
  have hDistTriangle := dist_triangle4 (w.A.restrictValue P (pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A)))
    (coneSum Finset.univ (fun α => ZetaTheory.Pair.wt ρ₀ α •
        w.A.restrictValue P ((J α).Y fun o => addLift (A o) (transformRows v (lift (X o))) α)) ⊞₂
          mixRows (w.A.res P) (fun α o => A o α) (ZetaTheory.Pair.wt ρ₀))
    (coneSum Finset.univ (fun α => ZetaTheory.Pair.wt ρ₀ α • w.cone2 P sc.n (g α) (E' α)) ⊞₂
        mixRows (w.A.res P) (fun α o => A o α) (ZetaTheory.Pair.wt ρ₀))
    ((w.core P).shiftIncrement (framedNodeSum P sc.n (scaledTable ρ₀ g) E v ⊞₂ prefixLiftSum P ρ₀ A))
  rw [hWeightedSumRelation2] at hDistTriangle
  have hExpEq6 : PrimePowerApproximation.lowDigitSum sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [hExpEq6]
  exact hDistTriangle.trans hfin


end ZetaTheory.GradedFlag.PrimeReductionComparison
