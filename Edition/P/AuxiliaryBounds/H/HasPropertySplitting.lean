/- Reading edition
Splits each profile at a cap θ into a truncated part and a remainder, proving the property
persists with moduli summed, bound increased by S³⁰ and error by 1/S.
-/

module
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.N.NeZeroForSumElim
public import P.AuxiliaryBounds.D.DigitSplittingIndependentLift
public import P.AuxiliaryBounds.R.RationalPointApproximationQuality
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.L.LiftPropertyStability
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.T.TruncationSplitParameterBounds
public import P.AuxiliaryBounds.R.ResidueSplittingOfSummedVariables
public import P.AuxiliaryBounds.T.ThresholdSplitDistanceBound
public import P.AuxiliaryBounds.F.FourTermRationalApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_add_four_le {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := dist_box_eq_of_compatible (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := dist_box_eq_of_compatible ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := dist_box_eq_of_compatible (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := dist_box_eq_of_compatible u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem Setup2.Has2.split {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : SizeParams ω S n q) (hq' : SizeParams ω S n q')
    (hScaledLe14 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    (h : w.Has2 ω S n a q B e) :
    w.Has2 ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
  have hTauLeTenth : tau2 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold tau2
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, hIndep, hZCode, hXPrimeCode, hXI, hIX⟩ := Split2.exists_injective_variable_code q q'
  have hZNondeg : Uniform2 Z := (nondegenerate_pair_iff.1 hIndep).1
  have hXPrimeNondeg : Uniform2 X' := (nondegenerate_pair_iff.1 hIndep).2.1
  have hst' := Split2.split_min_sub_preserves_bounds ha hσ θ
  have hModuliAux := Split2.sizeParams_sum_elim hq hq'
  refine Setup2.has_of_integer_lift_approx hst' (Split2.nondegenerate_sumPairFamily hIndep) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, hYZeroAux, hFZeroAux⟩ :=
    h (fun α => shift2 (fun o => Z o α) (lift2 fun o => X' o α)) (Split2.nondegenerate_update_unimodular hIndep)
  have hqEstimate := Split2.entropy_card_log_le hZNondeg hS0.le (fun α => (hq α).1) hcard
  have hqPrimeEstimate := Split2.entropy_card_log_le hXPrimeNondeg hS0.le (fun α => (hq' α).1) hcard
  have hEntropyI : H (restrictTo I) ≤ S ^ 2 := (entropy_le_of_measurable hZNondeg.1 hXPrimeCode).trans hqEstimate.1
  have hEntropyIPrime : H (restrictTo I') ≤ S ^ 2 := (entropy_le_of_measurable hXPrimeNondeg.1 hIX).trans hqPrimeEstimate.1
  obtain ⟨y, hy, hYSpec⟩ := w.exists_partition_index_sum_approx hreg hy₀ hB hZNondeg.1 hXPrimeNondeg.1 hqEstimate.1 hqPrimeEstimate.1 hEntropyI hEntropyIPrime hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → SampleDomain → ZMod ((P : ℕ) ^ n),
      Bounds5 (4 * tau2 S) E (fun β => lift2 (Split2.sumPairFamily Z X' β)) ∧
      (dist (w.A.restrictValue P y) ((((w.A.restrictValue P y₀ ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂
          T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.A.restrictValue P y) (w.coneSum2 P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have hSevenLeP : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hScaledPrimePowLeQ : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have hScaledPrimePowLeQPrime : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have hPPowDivqLeTauQuarter : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ tau2 S / 4 := fun α =>
      Split2.div_le_quarter_tau hS0 (Nat.cast_nonneg _) (hScaledPrimePowLeQ α)
    have hPPowDivqPrimeLeTauQuarter : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ tau2 S / 4 := fun α =>
      Split2.div_le_quarter_tau hS0 (Nat.cast_nonneg _) (hScaledPrimePowLeQPrime α)
    have hqPrimeDivqLeTau : ∀ α, (q' α : ℝ) / q α ≤ tau2 S := fun α =>
      Split2.div_le_tau hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (hScaledLe14 α)
    obtain ⟨F, F', Q, Q', hU, hPointAux, hXPoly⟩ := Split2.exists_digit_split hIndep
      (fun α => Split2.le_of_scaled_le hHundredLeS (hScaledPrimePowLeQ α)) (fun α => Split2.le_of_scaled_le hHundredLeS (hScaledPrimePowLeQPrime α))
    have hSplitEstimate := Split2.digit_split_approx hU hPointAux hXPoly (t := 4 * tau2 S) (fun α => (hPPowDivqLeTauQuarter α).trans (by linarith))
      (fun α => (hPPowDivqPrimeLeTauQuarter α).trans (by linarith))
    refine ⟨_, hSplitEstimate, fun hPCondition => ?_⟩
    obtain ⟨-, -, htP⟩ := shift_chain_of_integer_lifts (by linarith) ha hq (Split2.nondegenerate_update_unimodular hIndep)
    obtain ⟨hStepAtP, hBdryTrans, hnLog, E'', hEDoublePrimeAux⟩ := htP P hP
    obtain ⟨hFSumAux, hSplitAux⟩ := Split2.sum_residues_nondegenerate_approx hIndep hU hPointAux hXPoly
    have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have hSqrtTermNonneg : ∀ t h : ℝ, 0 ≤ hKBound6 t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.A.restrictValue P y₀) (w.coneSum2 P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have hESumMismatchLe : ∀ α, prob (fun o => E'' α o ≠ F o α + F' o α) ≤ tau2 S + (tau2 S / 4 + tau2 S / 4 + tau2 S) :=
        fun α => (Split2.mismatch_triangle (E'' α) (project2 _ (lift2 (shift2 (fun o => Z o α) (lift2 fun o => X' o α))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (hEDoublePrimeAux.2 α) ((hSplitAux α).trans (by linarith [hPPowDivqLeTauQuarter α, hPPowDivqPrimeLeTauQuarter α, hqPrimeDivqLeTau α])))
      have hStepComparison := w.dist_conePoint_le_of_prob_ne P hStepAtP hBdryTrans hEDoublePrimeAux.1 hFSumAux (by positivity)
        (by linarith) hESumMismatchLe
      have hDistESumLe : dist (w.coneSum2 P n (a P) E'') (w.coneSum2 P n (a P) (fun α o => F o α + F' o α)) ≤ S⁻¹ ^ 4 := by
        refine hStepComparison.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (hSqrtTermNonneg _ _)).trans ?_)
        exact scaled_entropy_error_le_inv_pow hHundredLeS (by positivity) (by linarith) hNLogPNonneg hnLog
      calc dist (w.A.restrictValue P y₀) (w.coneSum2 P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.A.restrictValue P y₀) (w.coneSum2 P n (a P) E'') +
              dist (w.coneSum2 P n (a P) E'') (w.coneSum2 P n (a P) (fun α o => F o α + F' o α)) := dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (hFZeroAux P hP E'' hEDoublePrimeAux) hDistESumLe
    have hFQNondeg : Uniform2 (pair2 F Q) := (nondegenerate_pair_iff.1 hU).1
    have hFPrimeQPrimeNondeg : Uniform2 (pair2 F' Q') := (nondegenerate_pair_iff.1 hU).2.1
    have hSumPPowDivqLe : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => hPPowDivqLeTauQuarter α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact Split2.mul_quarter_tau_le hHundredLeS (Nat.cast_nonneg _) hcard)
    have hSumPPowDivqPrimeLe : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => hPPowDivqPrimeLeTauQuarter α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact Split2.mul_quarter_tau_le hHundredLeS (Nat.cast_nonneg _) hcard)
    have hInvSPowLeOne : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have hLogCardqNonneg : 0 ≤ Real.log (Fintype.card ((α : σ) → ZMod (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hLogCardqPrimeNonneg : 0 ≤ Real.log (Fintype.card ((α : σ) → ZMod (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (partitionValue (w.core P).W' Z) (partitionValue (w.core P).W' (pair2 F Q)) ≤ S⁻¹ ^ 6 :=
      (Split2.dist_partition_digit_le _ hZNondeg hFQNondeg hPointAux (hSumPPowDivqLe.trans hInvSPowLeOne)).trans
        (Split2.two_aux_le_inv_pow_six hHundredLeS (Finset.sum_nonneg fun α _ => by positivity) hSumPPowDivqLe hLogCardqNonneg hqEstimate.2)
    have hPartitionDistLe : dist (partitionValue (w.core P).W' X') (partitionValue (w.core P).W' (pair2 F' Q')) ≤ S⁻¹ ^ 6 :=
      (Split2.dist_partition_digit_le _ hXPrimeNondeg hFPrimeQPrimeNondeg hXPoly (hSumPPowDivqPrimeLe.trans hInvSPowLeOne)).trans
        (Split2.two_aux_le_inv_pow_six hHundredLeS (Finset.sum_nonneg fun α _ => by positivity) hSumPPowDivqPrimeLe hLogCardqPrimeNonneg hqPrimeEstimate.2)
    have hALeT : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact hBdryTrans α i μ
    have h3 := w.dist_threshold_split_le P hSevenLeP (θ := θ) hStepAtP (fun α μ => hALeT α 0 μ) hALeT hd hZNondeg.1 hXPrimeNondeg.1 hZCode hXPrimeCode hXI hIX hU hη hPartitionDistLe
      (f := fun β z => (((z β).val : ℕ) : ZMod ((P : ℕ) ^ n)))
      (f' := fun β z => (((z β).val : ℕ) : ZMod ((P : ℕ) ^ n))) (τ' := tau2 S / 4) (by positivity)
      (by linarith)
      (fun α => (Split2.residue_mismatch_le hPointAux α).trans (hPPowDivqLeTauQuarter α))
      (fun α => (Split2.residue_mismatch_le hXPoly α).trans (hPPowDivqPrimeLeTauQuarter α))
    have h4 : 4 * S * Fintype.card σ * hKBound6 (2 * (tau2 S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (hSqrtTermNonneg _ _)).trans ?_
      exact scaled_entropy_error_le_inv_pow hHundredLeS (by positivity) (by linarith) hNLogPNonneg hnLog
    have hsplit : w.coneSum2 P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) =
        w.coneSum2 P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.coneSum2 P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      Setup2.cone_sum_sum_type_split w P hSevenLeP (hst'.1 P hP).1 hSplitEstimate.1
    rw [hsplit]
    have h2 := dist_add_four_le (w.A.restrictValue P y₀) (w.coneSum2 P n (a P) (fun α o => F o α + F' o α))
      (θ • partitionValue (w.A.res P) X') (T • partitionValue (w.A.res P) Z) (T • indexElement (w.A.res P) I) (θ • indexElement (w.A.res P) I')
    have hfin := Split2.graded_piece_map_le (f := f₀ P) hHundredLeS θ.2 hθ
    have hDistTriangle := dist_triangle4 (w.A.restrictValue P y)
      ((((w.A.restrictValue P y₀ ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂ T • indexElement (w.A.res P) I) ⊞₂
        θ • indexElement (w.A.res P) I')
      ((((w.coneSum2 P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂
        T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I')
      (w.coneSum2 P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.coneSum2 P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := hDistTriangle.trans (add_le_add (add_le_add hPCondition h2) h3)
    have hCombinedBound := h5.trans (add_le_add (add_le_add le_rfl h1) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact hCombinedBound.trans hfin
  choose! E hE hClosed4 using key
  refine w.rational_approx_of_local_closeness hreg (shift_chain_of_integer_lifts (by linarith) hst' hModuliAux (Split2.nondegenerate_sumPairFamily hIndep)) hy le_rfl E hE
    hf₀ (by linarith) hYZeroAux ?_
  exact PrimeWeights2.ForMostGoodPrimes.mono ω hYSpec le_rfl fun P hP hg => hClosed4 P hP hg

end ZeroEstimates
