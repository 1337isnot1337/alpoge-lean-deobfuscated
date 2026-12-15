/- Reading edition
Bounds the distance between the cell approximant evaluated at a negated nondegenerate
variable and at the original variable by 100 times the error parameter.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.P.PartitionPathApproximationBounds
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem dist_neg_le (hT : PrimePowerApproximation.isAdmissible2 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : w.VanishingWeights sc Q a) {B : SampleDomain → ZMod Q} (hB : Uniform2 B) :
    dist (J.Y fun o => -B o) (J.Y B) ≤ 100 * sc.e := by
  have hτ : 0 < sc.τ := sc.tauPos
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hNegBNondeg : Uniform2 fun o => -B o := Uniform2.comp hB (PrimeCoordinates.uniform_fibers_equiv (Equiv.neg (ZMod Q)))
  have hB0 : prob (fun o => B o = 0) = 1 / Q := by
    have h := hB.2 0
    rw [ZMod.card] at h
    exact h
  have hNegBDistBound : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y fun o => -B o)) (w.A.restrictValue P (J.Y B)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names (fun o => -B o) hNegBNondeg
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names B hB
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    set m : ℕ := (P : ℕ) ^ sc.n with hm
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      exact_mod_cast this
    have hmDivQLe : (m : ℝ) / Q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQPos, hm]
      push_cast
      have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      linarith only [hPowLeYPow, J.hat]
    have hOneDivQLe : (1 : ℝ) / Q ≤ sc.τ / 10 := le_trans (div_le_div_of_nonneg_right hm1 hQPos.le) hmDivQLe
    obtain ⟨E, hENondeg, hEApprox⟩ := exists_nondegenerate_mod_approx2 (m := m) hB
    set c : ZMod m := ((Q : ℤ) : ZMod m) with hc
    have hSubENondeg : Uniform2 fun o => c - E o := Uniform2.comp hENondeg (PrimeCoordinates.uniform_fibers_equiv (Equiv.subLeft c))
    have hModApproxE : IsApproximateReduction sc.τ E (lift2 B) := ⟨hENondeg, by linarith⟩
    have hModApproxSubE : IsApproximateReduction sc.τ (fun o => c - E o) (lift2 fun o => -B o) := by
      refine ⟨hSubENondeg, ?_⟩
      have hsum := FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => E o ≠ project2 m (lift2 B) o) (C := fun o => B o = 0)
        (A := fun o => c - E o ≠ project2 m (lift2 fun o => -B o) o) ?_
      · rw [hB0] at hsum
        linarith
      · intro o hB' hC hA
        apply hA
        push_neg at hB' hC
        simp only [project2, lift2] at hB' ⊢
        rw [ZMod.neg_val, if_neg hC, hB', hc]
        have hle : (B o).val ≤ Q := (ZMod.val_lt (B o)).le
        push_cast [hle]
        ring
    have d₁ := h₁ _ hModApproxSubE
    have d₂ := h₂ E hModApproxE
    have hcone : w.cone2 P sc.n a (fun o => c - E o) = w.cone2 P sc.n a E := by
      simp only [Setup2.cone2, dif_pos h7]
      congr 1
      have hneg := ZeroEstimates.Cone.layered_digit_sum_neg (w.sys P h7) J.toBoundedStep hSubENondeg
      have hNegSubENondeg : Uniform2 fun o => -(c - E o) := Uniform2.comp hSubENondeg (PrimeCoordinates.uniform_fibers_equiv (Equiv.neg (ZMod m)))
      have hConeE := ZeroEstimates.Cone.dist_layeredDigitSum_le_entropy (w.sys P h7) J.toBoundedStep (ϱ := 1) (fun μ _ => J.le_one 0 μ) hNegSubENondeg hENondeg
      have hdiff : (fun o => -(c - E o) - E o) = fun _ => -c := funext fun o => by ring
      have hHDiffZero : H (fun o => -(c - E o) - E o) = 0 := by
        rw [hdiff]
        refine le_antisymm ?_ (entropy_nonneg _)
        have h1 := entropy_le_of_measurable (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.loc_const ()) (Z' := fun _ : SampleDomain => -c) (fun _ _ _ => rfl)
        have h2 := entropy_le_log_card (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.loc_const ())
        simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h2
        linarith
      rw [hHDiffZero, Real.sqrt_zero, mul_zero] at hConeE
      rw [← hneg]
      exact dist_le_zero.mp hConeE
    calc dist (w.A.restrictValue P (J.Y fun o => -B o)) (w.A.restrictValue P (J.Y B))
        ≤ dist (w.A.restrictValue P (J.Y fun o => -B o)) (w.cone2 P sc.n a fun o => c - E o) +
          dist (w.cone2 P sc.n a fun o => c - E o) (w.A.restrictValue P (J.Y B)) := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := by
          refine add_le_add d₁ ?_
          rw [hcone, dist_comm]; exact d₂
      _ = 2 * sc.e := by ring
  have hc : Loc fun _ : SampleDomain => () := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.loc_const ()
  have hH : H (fun _ : SampleDomain => ()) ≤ sc.G := by
    have h1 := entropy_le_log_card hc
    simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h1
    linarith [sc.hundred_le_T, sc.threshold_le_half]
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hF0 : (partitionValue w.A.toEquivariantModel fun _ : SampleDomain => ()).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hc hsq he he1 (by rw [hSqrtSq]; exact hH)
  rw [hSqrtSq] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have hMostPrimes : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y fun o => -B o) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel fun _ : SampleDomain => ()))
        (w.A.restrictValue P (J.Y B) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel fun _ : SampleDomain => ())) ≤ 2 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hNegBDistBound le_rfl ?_
    intro P _ hd
    refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
    rw [dist_self, add_zero]
    exact hd
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx _ hNegBNondeg) (J.approx B hB) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hMostPrimes
  rw [partitionElement_const, box_zero, box_zero] at key
  linarith

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
