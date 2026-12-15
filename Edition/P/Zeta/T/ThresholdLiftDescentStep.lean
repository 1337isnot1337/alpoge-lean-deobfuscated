/- Reading edition
Combines low digit sum inequalities and a nonzero instance for summed moduli to prove one
descent step, transferring an action bound through the threshold lift with error growing
to the fourth low digit sum.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
import P.Zeta.A.ActionComparisonCalculus
import P.Zeta.R.RegularApproximantExists
import P.Zeta.S.SingleCoordinateWeightSeparation
import P.Zeta.S.StackedWeightSeparationEstimate
import P.Zeta.R.ReweightedTranslationComparison
import P.Zeta.D.DisjointSumStackComparison
import P.Zeta.F.FineModulusActionTransfer
import P.Zeta.I.IntermediateModulusSelection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.DescentStep3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem lowDigitSum_combine_le (hT : isAdmissible2 sc) : 4 * lowDigitSum sc 1 + 2 * lowDigitSum sc 3 ≤ lowDigitSum sc 4 := by
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTPos4
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  set u : ℝ := sc.T ^ (1 / 81 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hTPowEqUPow : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 81) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    ring
  have e1 : lowDigitSum sc 1 = (u ^ 27)⁻¹ := by
    rw [← hTPowEqUPow, ← Real.rpow_neg hTPos.le]
    unfold lowDigitSum
    norm_num
  have hInvCubeEq : lowDigitSum sc 3 = (u ^ 3)⁻¹ := by
    rw [← hTPowEqUPow, ← Real.rpow_neg hTPos.le]
    unfold lowDigitSum
    norm_num
  have hInvOneEq : lowDigitSum sc 4 = (u ^ 1)⁻¹ := by
    rw [← hTPowEqUPow, ← Real.rpow_neg hTPos.le]
    unfold lowDigitSum
    norm_num
  have hTEqUPow : sc.T = u ^ 81 := by
    rw [← hTPowEqUPow]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 81 ≤ 3 ^ 81 := pow_le_pow_left₀ (by linarith) hlt.le 81
    have h3 : (3 : ℝ) ^ 81 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hTLtSelf : sc.T < sc.T :=
      calc sc.T = u ^ 81 := hTEqUPow
        _ ≤ 3 ^ 81 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := hTPos4
    exact lt_irrefl _ hTLtSelf
  rw [e1, hInvCubeEq, hInvOneEq, ← inv_pow, ← inv_pow, ← inv_pow]
  set v : ℝ := u⁻¹ with hWitness
  have hVNonneg : 0 ≤ v := by positivity
  have hVLeThird : v ≤ 1 / 3 := by
    rw [hWitness]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hv1 : v ≤ 1 := by linarith
  have hVPowLeCube : v ^ 27 ≤ v ^ 3 := pow_le_pow_of_le_one hVNonneg hv1 (by norm_num)
  have hVSqLeNinth : v ^ 2 ≤ 1 / 9 := by nlinarith
  have hCubeLeNinth : v ^ 3 ≤ v / 9 := by
    have := mul_le_mul_of_nonneg_right hVSqLeNinth hVNonneg
    rw [pow_succ]
    linarith
  rw [pow_one]
  linarith

theorem scaled_error_le_add_low_digit_sum (hT : isAdmissible2 sc) {δ : ℝ}
    (h0 : 0 ≤ (δ + (lowDigitSum sc 1 + 2 * lowDigitSum sc 3)) / √2 + 2 * lowDigitSum sc 1) :
    (δ + (lowDigitSum sc 1 + 2 * lowDigitSum sc 3)) / √2 + 2 * lowDigitSum sc 1 ≤ δ + lowDigitSum sc 4 := by
  have hk := lowDigitSum_combine_le hT
  have hSqrtTwoSq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 ≤ √2 := by nlinarith
  have hSqrtTwoLe : √2 ≤ 3 / 2 := by nlinarith
  set x : ℝ := δ + (lowDigitSum sc 1 + 2 * lowDigitSum sc 3) with hx
  set z : ℝ := x / √2 with hz
  have hxz : x = z * √2 := by rw [hz]; field_simp
  have hZLower : -(2 * lowDigitSum sc 1) ≤ z := by linarith
  have hm : -(2 * lowDigitSum sc 1) * (√2 - 1) ≤ z * (√2 - 1) := mul_le_mul_of_nonneg_right hZLower (by linarith)
  have he1 : 0 ≤ lowDigitSum sc 1 := by
    unfold lowDigitSum
    exact Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hm' : -(lowDigitSum sc 1) ≤ -(2 * lowDigitSum sc 1) * (√2 - 1) := by nlinarith
  have hδ : δ = z * √2 - (lowDigitSum sc 1 + 2 * lowDigitSum sc 3) := by linarith
  rw [hδ]
  nlinarith

instance instNeZeroSumElim {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem thresholdLift_descent_step {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (hThetaNonneg7 : (sc.T)⁻¹ ≤ θ) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (hLogQUpper4 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : StructuralData w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (h : UniformStackApproximation sc p y lo U δ) :
    UniformStackApproximation sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ)
      (comap2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeCoordinates.uniform_fibers_equiv _)
        (cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y))))) lo
      (U - 10 * Real.log sc.T) (δ + lowDigitSum sc 4) := by
  intro hParamCond _ hScaleCond hLogRange2 J
  classical
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT5
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hPowFourLeTen : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hScaleNonneg : 0 ≤ lowDigitSum sc 3 := Real.rpow_nonneg (le_trans (by positivity) hTPos4) _
  obtain ⟨K, hK0, hKProp, hKBound⟩ := ModulusSelection5.exists_nat_pow_le_and_log_le hT
  obtain ⟨Q₀, Q', hQZeroCond, hQPrimeCond, hM⟩ := ModulusSelection5.exists_intermediate_moduli hT hq hLogQUpper4 hParamCond hScaleCond hLogRange2
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨(hQZeroCond α).ne'⟩
  haveI : ∀ α, NeZero (Q' α) := fun α => ⟨(hQPrimeCond α).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K) := fun α => ⟨(Nat.mul_pos (hQZeroCond α) hK0).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K * K) := fun α => ⟨(Nat.mul_pos (Nat.mul_pos (hQZeroCond α) hK0) hK0).ne'⟩
  have hlm : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by
      push_cast
      exact Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne'
  have hK1 : (1 : ℝ) ≤ K := le_trans hOneLeTPowTen hKProp
  have hLogKNonneg : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hLogQZeroLe : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.1.trans hUT
  have hLogQPrimeLe : ∀ α, Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.2.2.2.1.trans hUT
  have hlc : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K := fun α => hlm _ _ (hQZeroCond α) hK0
  have hLogQZeroKK : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K + Real.log K := fun α => by
    rw [hlm _ _ (Nat.mul_pos (hQZeroCond α) hK0) hK0, hlc]
  have hLogQZeroKLe : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hlc]
    linarith [(hM α).2.2.1]
  have hLogQZeroKSqLe : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hLogQZeroKK]
    linarith [(hM α).2.2.1]
  have hQZeroToQOne : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left hKProp (Nat.cast_nonneg _)
  have hQOneToQTwo : ∀ α, ((Q₀ α * K : ℕ) : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left hKProp (by positivity)
  have hqToQOne : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α =>
    (hM α).1.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) (hQZeroToQOne α))
  have hQMulPowLe : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α =>
    (hqToQOne α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen) (hQOneToQTwo α))
  have hExQZero := hex Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, by linarith [(hM α).2.2.1]⟩)
  have hExQPrime := hex Q' (fun α => (hM α).2.2.2.1) (fun α => ⟨(hM α).2.2.2.2.1, by linarith [(hM α).2.2.2.2.2.1]⟩)
  have hExQOne := hex (fun α => Q₀ α * K) hqToQOne (fun α => ⟨by rw [hlc]; linarith [(hM α).2.1],
    by rw [hlc]; linarith [(hM α).2.2.1]⟩)
  have hExQTwo := hex (fun α => Q₀ α * K * K) hQMulPowLe (fun α => ⟨by rw [hLogQZeroKK]; linarith [(hM α).2.1],
    by rw [hLogQZeroKK]; linarith [(hM α).2.2.1]⟩)
  choose ζ hZeta4 hζ using fun α => exists_regular_of_approximant hT (hLogQZeroLe α) (hExQZero α).1.some
  choose hLower7 aux_eq hLowerApprox2 using fun α => exists_regular_of_approximant hT (hLogQZeroLe α) (hExQZero α).2.1.some
  choose upperFamily hTileEq hRangeAux3 using fun α => exists_regular_of_approximant hT (hLogQPrimeLe α) (hExQPrime α).2.2.1.some
  choose residualFamily _ hResidualFamily using fun α => exists_regular_of_approximant hT (hLogQZeroLe α) (hExQZero α).2.2.1.some
  choose hFamilyLeft _ hFamilyBound4 using fun α => exists_regular_of_approximant hT (hLogQZeroLe α) (hExQZero α).2.2.2.1.some
  choose hFamilyRight _ hFamilyBoundAux using fun α => exists_regular_of_approximant hT (hLogQZeroLe α) (hExQZero α).2.2.2.2.1.some
  choose hFamilyAux3 _ hFamilyProps using fun α => exists_regular_of_approximant hT (hLogQZeroLe α) (hExQZero α).2.2.2.2.2.some
  have h1 := h Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, (hM α).2.2.1⟩) fun α => (hExQZero α).1.some
  have hQPrimeMulPowLe : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α =>
    (hq α).trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeTPowTen).trans (hM α).2.2.2.1)
  have h2 := GradedFamilyTransfer.le_shifted_cut_of_le hT hσ hLogQZeroLe hq hQPrimeMulPowLe θ (fun α => (hExQZero α).1.some) y h1
  have h3 : ControlledApprox (cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd
      (liftModulusFamily θ Q' (StructuralData.stack fun α => (ζ α).toStructuralData)))))
      (StructuralData.box (StructuralData.stack fun α => (hLower7 α).toStructuralData) (StructuralData.stack fun α => (upperFamily α).toStructuralData)) (√(∑ _α : σ, lowDigitSum sc 3 ^ 2)) :=
    GradedFamilyTransfer.controlled_stack_split_of_coord θ (e := fun _ => lowDigitSum sc 3) (fun _ => hScaleNonneg) fun α Z X' hStepHyp =>
      GradedFamilyTransfer.single_coordinate_split_error hThetaNonneg7 hθ hT (hQZeroToQOne α) (hLogQZeroKLe α) (hM α).2.2.2.2.2.2.1 (hExQOne α).1.some
        (hExQOne α).2.1.some (hExQOne α).2.2.1.some (hExQOne α).2.2.2.1.some (hExQOne α).2.2.2.2.1.some
        (hExQOne α).2.2.2.2.2.some (hQOneToQTwo α) (hLogQZeroKSqLe α) (hExQTwo α).2.1.some (hζ α) (hLowerApprox2 α) (hRangeAux3 α) (hResidualFamily α)
        (hFamilyBound4 α) (hFamilyBoundAux α) (hFamilyProps α) hStepHyp
  simp only [hZeta4, aux_eq, hTileEq] at h3
  have h4 := le_of_close_left h2 h3
  let sumFamily : ∀ s : σ ⊕ σ, w.VanishingWeights sc (Sum.elim Q₀ Q' s)
      (Sum.elim (fun α m μ => min (p α m μ) θ) (fun α m μ => p α m μ - θ) s) := fun s =>
    match s with
    | .inl α => (hExQZero α).2.1.some
    | .inr α => (hExQPrime α).2.2.1.some
  have h5 := GradedFamilyTransfer.le_sum_stack_of_box_le (Q := Sum.elim Q₀ Q') (fun s => (sumFamily s).toRationalApproximantFamily.toStructuralData)
    (cutOutInWeight θ (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y)))) h4
  have hsum : √(∑ _α : σ, lowDigitSum sc 3 ^ 2) = lowDigitSum sc 3 * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hScaleNonneg, mul_comm]
  have hcard : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  set digitError : ℝ := (δ + (lowDigitSum sc 1 + 2 * lowDigitSum sc 3)) / √2 with hDigitErrorDef
  have hB : δ * √(Fintype.card σ) + lowDigitSum sc 1 * √(Fintype.card σ) + 2 * √(∑ _α : σ, lowDigitSum sc 3 ^ 2) =
      digitError * √(Fintype.card (σ ⊕ σ)) := by
    rw [hsum, hcard, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hDigitErrorDef]
    have : √2 ≠ 0 := by positivity
    field_simp
    ring
  have hCombinedBound := le_mono_error2 h5 (le_of_eq hB)
  have hσ2 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have hLogSumQLe : ∀ s, Real.log ((Sum.elim Q₀ Q' s : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun s => by
    cases s with
    | inl α => exact hLogQZeroLe α
    | inr α => exact hLogQPrimeLe α
  have hSumqToMid : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 4 ≤ hParamCond s := fun s =>
    (mul_le_mul_of_nonneg_left hPowFourLeTen (Nat.cast_nonneg _)).trans (hScaleCond s)
  have hMidToSumQ : ∀ s, (hParamCond s : ℝ) * sc.T ^ 4 ≤ ((Sum.elim Q₀ Q' s : ℕ) : ℝ) := fun s => by
    cases s with
    | inl α => exact (hM α).2.2.2.2.2.2.2.1
    | inr α => exact (hM α).2.2.2.2.2.2.2.2
  have h7 := FineModulusTransfer.le_of_fine_moduli_family hT hσ2 _ hLogSumQLe sumFamily hCombinedBound hSumqToMid hMidToSumQ J
  refine ⟨h7.1, fun A X hAX => ?_⟩
  have d := h7.2 A X hAX
  have d0 := dist_nonneg.trans d
  rcases (Real.sqrt_nonneg (Fintype.card (σ ⊕ σ) : ℝ)).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero] at d ⊢
    exact d
  · have hnn : 0 ≤ digitError + 2 * lowDigitSum sc 1 := (mul_nonneg_iff_of_pos_right hpos).mp d0
    exact d.trans (mul_le_mul_of_nonneg_right (scaled_error_le_add_low_digit_sum hT hnn) hpos.le)

end ZetaTheory.PrimePowerApproximation.DescentStep3
