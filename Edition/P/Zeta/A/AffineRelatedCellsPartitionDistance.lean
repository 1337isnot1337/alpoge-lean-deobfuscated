/- Reading edition
Bounds by 50e the distance between two cell sums with a partition element when the integer
lifts agree up to an affine relation outside a small-probability event.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : ZeroEstimates.Setup2)

theorem dist_partition_sums_of_affine_relation {sc : InfiniteDepthScaling} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc q' a) {degreeVec : ℕ} (hSizeCeilingEq : 1 ≤ degreeVec)
    (hcop : ∀ P ∈ sc.ω.S, Nat.Coprime degreeVec P) {Δ : Type} [Fintype Δ] {c : SampleDomain → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : SampleDomain → ZMod q'} (hX' : Uniform2 X')
    (hIndep50 : Indep X' c) (κ : Δ → ℤ) {X : SampleDomain → ZMod q} (hX : Uniform2 X)
    (hpr : prob (fun o => lift2 X o ≠ κ (c o) + degreeVec * lift2 X' o) ≤ sc.τ / 4) :
    dist (J.Y X ⊞₂ partitionValue w.A.toEquivariantModel c) (J'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel c) ≤ 50 * sc.e := by
  have hτ : 0 < sc.τ := sc.tauPos
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hDistEventually : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel c))
        (w.A.restrictValue P (J'.Y X') ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel c)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J'.names X' hX'
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    obtain ⟨E', hShiftNondeg, hIndep, hEPos, -⟩ := exists_indep_approximate_shift_reduction hX' hIndep50 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have hRatioLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hqPrimePos]
      push_cast
      have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      linarith only [hPowLeYPow, J'.hat]
    have hCoprime4 : Nat.Coprime degreeVec ((P : ℕ) ^ sc.n) := Nat.Coprime.pow_right _ (hcop P hP)
    obtain ⟨β, hBetaEq⟩ : ∃ β : (ZMod ((P : ℕ) ^ sc.n))ˣ, (β : ZMod ((P : ℕ) ^ sc.n)) = (degreeVec : ZMod _) :=
      ⟨ZMod.unitOfCoprime degreeVec hCoprime4, ZMod.coe_unitOfCoprime degreeVec hCoprime4⟩
    have hb := Indep.shearMatrix hShiftNondeg hIndep (fun _ => Units.mulLeft β)
    have hBetaENondeg : Uniform2 (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) := hb.1
    have hIndepBetaEC : Indep (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) c := hb.2
    obtain ⟨E, hESpec⟩ : ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) :=
      ⟨_, rfl⟩
    have hShear := Indep.shearMatrix hShiftNondeg hIndep
      (fun d => (Units.mulLeft β).trans (Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
    have hENondeg : Uniform2 E := by rw [hESpec]; exact hShear.1
    have hEApprox : IsApproximateReduction sc.τ E (lift2 X) := by
      refine ⟨hENondeg, ?_⟩
      have hsum := FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => E' ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 X') ω)
        (C := fun ω => lift2 X ω ≠ κ (c ω) + degreeVec * lift2 X' ω)
        (A := fun ω => E ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [project2] at hB ⊢
        rw [hESpec]
        beta_reduce
        rw [hC, hB, hBetaEq]
        push_cast
        ring
    have hApproxPrime : IsApproximateReduction sc.τ E' (lift2 X') := ⟨hShiftNondeg, by linarith⟩
    have d₁ := h₁ E hEApprox
    have d₂ := h₂ E' hApproxPrime
    have hcone : w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c = w.cone2 P sc.n a E' ⊞₂ partitionValue (w.A.res P) c := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).pushforward_partitionElement hc, ← (w.core P).pushforward_add, ← (w.core P).pushforward_add]
      congr 1
      have hs := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.toBoundedStep
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hBetaENondeg hIndepBetaEC
      have hu := ZeroEstimates.Cone.layered_digit_sum_mul_unit (w.sys P h7) J.toBoundedStep β hShiftNondeg
      simp only [one_smul] at hs
      rw [hu] at hs
      rw [hESpec]
      exact hs
    rw [reduce_partitionElement P hc]
    calc dist (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) c) (w.A.restrictValue P (J'.Y X') ⊞₂ partitionValue (w.A.res P) c)
        ≤ dist (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) c) (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) +
          dist (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) (w.A.restrictValue P (J'.Y X') ⊞₂ partitionValue (w.A.res P) c) :=
          dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
  have hH : H c ≤ sc.G := by
    have h1 := entropy_le_log_card hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.hundred_le_T]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.threshold_le_half]
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hF0 : (partitionValue w.A.toEquivariantModel c).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hc hsq he he1 (by rw [hSqrtSq]; exact hH)
  rw [hSqrtSq] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDistEventually
  linarith

end ZetaTheory.SelectedCoordinatePairs
