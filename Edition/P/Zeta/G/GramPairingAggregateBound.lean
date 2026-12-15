/- Reading edition
Defines a rescaled parameter set with τ divided by T and bounds the Gram pairing of an
aggregated state against a combined model by errors growing like √(|σ| log Q).
-/

module
public import P.Zeta.L.LocalToGlobalGramTransfer
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.C.CombinedApproximantGram
public import P.Zeta.T.ThreeLevelErrorAssembly
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.GramAggregate

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

def divideTauByT (sc : InfiniteDepthScaling) : InfiniteDepthScaling :=
  { sc with
    τ := sc.τ / sc.T
    tauPos := div_pos sc.tauPos (by linarith [sc.hundred_le_T])
    tauBound2 := (div_le_self sc.tauPos.le (by linarith [sc.hundred_le_T])).trans sc.tauBound2 }

theorem gram_bound_combination {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q smallModulus : ℕ} [NeZero Q] [NeZero smallModulus]
    {s : ℕ → ℝ → ℝ≥0} (J : σ → w.VanishingWeights sc Q s) (ζ : CellStableFamily w sc smallModulus s)
    (hQLower15 : (smallModulus : ℝ) * sc.T ^ 10 ≤ Q) (hLogQLe17 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q) {ξ : StructuralData w (∀ _ : σ, ZMod Q)}
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {ε : ℝ}
    (hShiftLift2 : Full2.HasPrimewiseApproximation sc (sc.τ / sc.T) ξ yp ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {A δ : ℝ} (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) {B : SampleDomain → σ → ZMod Q} {Z : SampleDomain → σ → ZMod smallModulus} (hPrimeQ : Uniform2 fun o => (B o, Z o))
    (hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      pairing2 (yp P E) (partitionValue (w.core P).W' B) ≤
        A * pairing2 (Cone.coneSum2 (w.sys P h7) sc.n (fun _ => s) E) (partitionValue (w.core P).W' B) +
          δ * norm2 (partitionValue (w.core P).W' B)) :
    pairing2 (ξ.Y fun o => liftAdd (B o) (Z o)) (partitionValue w.A.toEquivariantModel B) ≤
      (ε + δ + A * Real.sqrt (Fintype.card σ) / sc.T) * Real.sqrt (Fintype.card σ * Real.log Q) +
        1000 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have hLogQNonneg : 0 ≤ Real.log Q := Real.log_nonneg hOneLeQ
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hSqrtTMulSelf : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hTPos.le
  have hTenLeSqrtT : (10 : ℝ) ≤ Real.sqrt sc.T := by
    have h := Real.sqrt_le_sqrt hT
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hSqrtTLeTDivTen : Real.sqrt sc.T ≤ sc.T / 10 := by nlinarith
  have hN : (Fintype.card σ : ℝ) ≤ Real.sqrt sc.T := hσ.trans hrp
  have hL : Real.log Q ≤ Real.sqrt sc.T := hLogQLe17.trans hrp
  have hBNondeg : Uniform2 B := ((nondegenerate_pair_iff (E := B) (E' := Z)).1 hPrimeQ).1
  have hBLoc : Loc B := hBNondeg.1
  have hH : H B = Fintype.card σ * Real.log Q := by
    rw [entropy_eq_log_card_of_uniform hBNondeg, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hHT : H B ≤ sc.T := by
    rw [hH, ← hSqrtTMulSelf]
    exact mul_le_mul hN hL hLogQNonneg (Real.sqrt_nonneg _)
  have hPartitionNormNonneg : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel B) := normOf_nonneg _
  have hPartitionNormEqSqrt : norm2 (partitionValue w.A.toEquivariantModel B) = Real.sqrt (Fintype.card σ * Real.log Q) := by
    have h2 : norm2 (partitionValue w.A.toEquivariantModel B) ^ 2 = H B := normFromZero_partitionElement_sq hBLoc
    rw [← hH, ← h2, Real.sqrt_sq hPartitionNormNonneg]
  have hTenYPowLeTauQ : 10 * (divideTauByT sc).Y ^ (divideTauByT sc).n ≤ (divideTauByT sc).τ * Q := by
    show 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q
    rw [div_mul_eq_mul_div, le_div_iff₀ hTPos]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY hTPos, mul_pos sc.tauPos hQPos]
  have hres : ∀ α, ∃ J' : w.VanishingWeights (divideTauByT sc) Q s, J'.Y = (J α).Y := fun α =>
    Setup2.VanishingWeights.of_le_params w (J α) rfl rfl rfl rfl le_rfl le_rfl le_rfl
      (div_le_self sc.tauPos.le (by linarith)) hTenYPowLeTauQ
  choose J' hJ' using hres
  obtain ⟨X, hX⟩ : ∃ X : σ → SampleDomain → ZMod Q, X = fun α o => liftAdd (B o) (Z o) α := ⟨_, rfl⟩
  have hXNondeg : Uniform2 fun o α => X α o := by
    have h := ShearedNodeEstimates.NestedShiftDistance.nondegenerate_add_comp hPrimeQ (fun z α => ((z α).val : ZMod Q))
    rw [hX]
    exact h
  have hq' : ∀ _α : σ, (Fintype.card σ : ℝ) * (10 * (divideTauByT sc).Y ^ (divideTauByT sc).n / Q) ≤ (divideTauByT sc).τ / 4 := by
    intro _
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q) ≤ sc.τ / sc.T / 4
    have h1 : 10 * sc.Y ^ sc.n / Q ≤ sc.τ / sc.T ^ 2 := by
      rw [div_le_div_iff₀ hQPos (by positivity)]
      linarith
    have h2 : (Fintype.card σ : ℝ) * (sc.τ / sc.T ^ 2) ≤ sc.τ / sc.T / 4 := by
      rw [show sc.τ / sc.T / 4 = (sc.T / 4) * (sc.τ / sc.T ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by have := sc.tauPos; positivity)
    exact (mul_le_mul_of_nonneg_left h1 hCardSigmaNonneg).trans h2
  have hN' : 10 * (Fintype.card σ : ℝ) ≤ (divideTauByT sc).T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have hErrorMulNormNonneg : 0 ≤ (ε + δ) * norm2 (partitionValue w.A.toEquivariantModel B) := by positivity
  have key := ZetaTheory.SelectedCoordinatePairs.gram_le_of_local_cone_bounds w (sc := divideTauByT sc) (q := fun _ => Q) (s := fun _ => s) J' (B := X) hXNondeg hq'
    hN' hBLoc hHT (ξ.Y fun o => liftAdd (B o) (Z o)) hA hErrorMulNormNonneg ?_
  swap
  · refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (hShiftLift2 _ (by rw [hX] at hXNondeg; exact hXNondeg)) hε ?_
    intro P hPIn hPCond E hENondeg hEEstimate
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPIn
    have hd : dist (w.A.restrictValue P (ξ.Y fun o => liftAdd (B o) (Z o))) ((w.core P).shiftIncrement (yp P fun o α => E α o)) ≤ ε :=
      hPCond (fun o α => E α o) hENondeg fun α => by rw [hX] at hEEstimate; exact hEEstimate α
    have hyp := hP P hPIn h7 (fun o α => E α o) hENondeg
    have hrf : w.A.restrictValue P (partitionValue w.A.toEquivariantModel B) = partitionValue (w.A.res P) B := reduce_partitionElement P hBLoc
    have hResPartitionNormEq : norm2 (partitionValue (w.A.res P) B) = norm2 (partitionValue w.A.toEquivariantModel B) := by
      rw [← hrf, ArithmeticModel.norm_reduce]
    have hCorePartitionNormEq : norm2 (partitionValue (w.core P).W' B) = norm2 (partitionValue w.A.toEquivariantModel B) := by
      have h1 : norm2 (partitionValue (w.core P).W' B) ^ 2 = H B := normFromZero_partitionElement_sq hBLoc
      have h2 : norm2 (partitionValue w.A.toEquivariantModel B) ^ 2 = H B := normFromZero_partitionElement_sq hBLoc
      rw [← Real.sqrt_sq (normOf_nonneg (partitionValue (w.core P).W' B)), ← Real.sqrt_sq hPartitionNormNonneg, h1, h2]
    have hConeBoxSumEq : (coneSum Finset.univ fun α => w.cone2 P sc.n s (E α)) =
        (w.core P).shiftIncrement (coneSum2 (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) := by
      simp only [Setup2.cone2, dif_pos h7, coneSum2, ZeroEstimates.shift_finsetBoxSum]
    have hi1 : pairing2 ((w.core P).shiftIncrement (yp P fun o α => E α o)) (partitionValue (w.A.res P) B) =
        pairing2 (yp P fun o α => E α o) (partitionValue (w.core P).W' B) := by
      rw [← (w.core P).pushforward_partitionElement hBLoc, ((w.core P).gram_norm_pushforward _ _).1]
    have hConeBoxSumGramEq : pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n s (E α)) (partitionValue (w.A.res P) B) =
        pairing2 (coneSum2 (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) (partitionValue (w.core P).W' B) := by
      rw [hConeBoxSumEq, ← (w.core P).pushforward_partitionElement hBLoc, ((w.core P).gram_norm_pushforward _ _).1]
    have L := MetricCone.inner_sub_le_norm_mul_dist (partitionValue (w.A.res P) B) (w.A.restrictValue P (ξ.Y fun o => liftAdd (B o) (Z o)))
      ((w.core P).shiftIncrement (yp P fun o α => E α o))
    rw [MetricCone.inner_comm (partitionValue (w.A.res P) B), MetricCone.inner_comm (partitionValue (w.A.res P) B)] at L
    have L' := sub_le_iff_le_add'.mp L
    rw [hResPartitionNormEq] at L'
    have m := mul_le_mul_of_nonneg_left hd hPartitionNormNonneg
    show pairing2 (w.A.restrictValue P (ξ.Y fun o => liftAdd (B o) (Z o))) (partitionValue (w.A.res P) B) ≤
      A * pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n s (E α)) (partitionValue (w.A.res P) B) +
        (ε + δ) * norm2 (partitionValue w.A.toEquivariantModel B)
    rw [hConeBoxSumGramEq]
    rw [hi1] at L'
    rw [hCorePartitionNormEq] at hyp
    nlinarith [L', hyp, m]
  have hJPrimeXEq : w.combinedApproximant J' X = w.combinedApproximant (q := fun _ => Q) (a := fun _ => s) J
      (fun α o => B o α + ((Z o α).val : ZMod Q)) := by
    simp only [Setup2.combinedApproximant, hJ', hX]
    rfl
  have hLogQLeHalfT : Real.log Q ≤ sc.T / 2 := by linarith
  have hpp := ShearedNodeEstimates.gram_combinedApproximant hQLower15 hLogQLeHalfT J ζ hPrimeQ
  rw [hJPrimeXEq] at key
  have hm := mul_le_mul_of_nonneg_left hpp hA
  have he : (divideTauByT sc).e = sc.e := rfl
  have hTransformedTEq : (divideTauByT sc).T = sc.T := rfl
  rw [he, hTransformedTEq] at key
  rw [hPartitionNormEqSqrt] at key hm
  have hSqrtProductEq : A * (Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q)) =
      A * Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q) := by ring
  nlinarith [key, hm, hSqrtProductEq]

end ZetaTheory.SieveParams.GramAggregate
