/- Reading edition
Proves cross energy scales quadratically, the fifth error scale is below one, and the
square root of weighted summed energies minus that scale bounds a flag cell norm from
below.
-/

module
public import P.Zeta.S.SignedTableFlagConeFacts
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLower

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem crossEnergy_smul_smul2 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    crossEnergy n (c • a) (c • a) = (c : ℝ) ^ 2 * crossEnergy n a a := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem scale_five_lt_one (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) : PrimePowerApproximation.lowDigitSum sc 5 < 1 := by
  unfold PrimePowerApproximation.lowDigitSum
  have hOneLtTenPowFiveThousand : (1 : ℝ) < 10 ^ 5000 := one_lt_pow₀ (by norm_num) (by norm_num)
  have hT : 1 < sc.T := lt_of_lt_of_le hOneLtTenPowFiveThousand hScaled8.1
  exact Real.rpow_lt_one_of_one_lt_of_neg hT (by norm_num)

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {Q Q' : ℕ} [NeZero Q] [NeZero Q']

theorem sqrt_weighted_energy_sub_le_flag_norm (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (m : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc Q (g α)) (hQ : 3 ^ m * (m + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q') (hLogBound28 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ _ : Φ × Fin (m + 1), ZMod Q') (hX : Uniform2 X) :
    Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * crossEnergy sc.n (g α) (g α)) -
        PrimePowerApproximation.lowDigitSum sc 5 ≤
      norm2 ((GradedFlag.pushNodeFamily (fun _ => Q') v ρ₀ (GradedFlag.weightedStackFamily (Q := fun _ => Q) ρ₀ J)).Y X) := by
  have hGradedFlagSpec := GradedFlag.pushed_family_full_valuation (Q := fun _ => Q) (Q' := fun _ => Q') hScaled8 v hWitness ρ₀ hρ J
    (fun α => (J α).toBoundedStep) (fun α => (J α).le_one) (fun _ _ => hQ) (fun _ => hQ') (fun _ => hLogBound28) hnm
  obtain ⟨P, hPMem, hP⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω (hGradedFlagSpec X hX) (scale_five_lt_one hScaled8)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPMem
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hPMem).1
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hPMem).2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.tauBound2
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [sc.power_bound, (div_le_one (by linarith : (0 : ℝ) < sc.T)).2 (by linarith : (1 : ℝ) ≤ sc.T)]
    have he0 : 0 ≤ sc.e / sc.T := div_nonneg sc.tPowInvPos.le (by linarith)
    exact h1.trans (pow_le_one₀ he0 he)
  have hPPowNLeYPowN : ((P : ℕ) ^ sc.n : ℝ) ≤ sc.Y ^ sc.n :=
    pow_le_pow_left₀ (by positivity) hPLeY _
  have hQPrimePos : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have hPPowTLeTauQ : ((P : ℕ) ^ sc.n : ℝ) * sc.T ≤ sc.τ * Q' := by
    have : 0 ≤ sc.Y ^ sc.n * sc.T := by
      have : 0 ≤ sc.Y := le_trans (by positivity) hPLeY
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hPPowNLeYPowN (by linarith : (0 : ℝ) ≤ sc.T)]
  have hPPowNLeQPrime : (P : ℕ) ^ sc.n ≤ Q' := by
    have h : ((P : ℕ) ^ sc.n : ℝ) ≤ Q' := by
      have hTauQPrimeLeQPrime : sc.τ * Q' ≤ Q' := by nlinarith
      have hP0 : (0 : ℝ) ≤ (P : ℕ) ^ sc.n := by positivity
      nlinarith
    exact_mod_cast h
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hENondeg, hEEstimate⟩ := exists_reduction_close (q := fun _ : Φ × Fin (m + 1) => Q') (X := fun α o => X o α)
    hX (m := (P : ℕ) ^ sc.n) (fun _ => hPPowNLeQPrime)
  have hErrorLeTauDivT : ∀ α, prob (fun o => E α o ≠ project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T := by
    intro α
    refine (hEEstimate α).trans ?_
    rw [div_le_div_iff₀ hQPrimePos (by linarith)]
    exact_mod_cast hPPowTLeTauQ
  have hd := hP (fun o α => E α o) hENondeg hErrorLeTauDivT
  have hnt := graded_flag_cone_bound (w := w) P h7 sc.n (GradedFlag.weightedRowProfile ρ₀ g) (fun φ i => ?_) (fun o α => E α o) hENondeg v
  rotate_left
  · exact ZeroEstimates.NumberFieldResults.isDecreasingProfile_smul5 (J (φ, i)).toBoundedStep _
  rw [← AuxiliaryTheory.ArithmeticModel.norm_reduce P]
  have hDiagonalSumEq : ∑ φ, tableGram (P : ℕ) sc.n (GradedFlag.weightedRowProfile ρ₀ g φ) (GradedFlag.weightedRowProfile ρ₀ g φ) =
      ∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * crossEnergy sc.n (g α) (g α) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold tableGram GradedFlag.weightedRowProfile
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j μ, ((((m - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)) j μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
      intro j μ h
      refine (J (φ, i)).supp j μ ?_
      intro h0
      apply h
      simp [h0]
    rw [block_min_gram_eq_of_window_support w.uniform_zilber_pink_of_reduction hlo hs hs, crossEnergy_smul_smul2]
  rw [hDiagonalSumEq] at hnt
  have hsq : Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * crossEnergy sc.n (g α) (g α)) =
      norm2 ((w.core P).shiftIncrement (GradedFlag.nodeFrameSum (w := w) P sc.n (GradedFlag.weightedRowProfile ρ₀ g) (fun o α => E α o) v)) := by
    rw [← hnt, Real.sqrt_sq (normOf_nonneg _)]
  rw [hsq]
  have hDistTriangle := dist_triangle ((w.core P).shiftIncrement (GradedFlag.nodeFrameSum (w := w) P sc.n (GradedFlag.weightedRowProfile ρ₀ g) (fun o α => E α o) v))
    (w.A.restrictValue P ((GradedFlag.pushNodeFamily (fun _ => Q') v ρ₀ (GradedFlag.weightedStackFamily (Q := fun _ => Q) ρ₀ J)).Y X)) 0
  rw [dist_comm] at hd
  unfold norm2
  linarith

end ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLower
