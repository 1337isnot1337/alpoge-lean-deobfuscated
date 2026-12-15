/- Reading edition
Bounds the self pairing sum of bounded profiles with controlled support by (B·T)², and
under transfer hypotheses also bounds each point norm by its square root plus the error.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.ZeroEstimates.U.UnipotentShearMatrix
import P.AuxiliaryBounds.S.ShearEstimatesWithWindowedGaps
import P.AuxiliaryBounds.L.LogMeasureSupportIdentities
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.SignedDigitPairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

private theorem self_pairing_sum_bound {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {scale12 T supportUpper : ℝ}
    (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (hLogLe36 : 1 < supportUpper → n * Real.log supportUpper ≤ T) (hT : 0 ≤ T) (hScaleNonneg11 : 0 ≤ scale12) :
    0 ≤ selfPairingSum n b ∧ √(selfPairingSum n b) ≤ scale12 * T := by
  classical
  have hIntegralNonneg : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ selfPairingSum n b := by
    unfold selfPairingSum crossEnergy
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => hIntegralNonneg α m
  refine ⟨hnn, ?_⟩
  have hScaleNonneg : 0 ≤ scale12 * T := mul_nonneg hScaleNonneg11 hT
  rw [← Real.sqrt_sq hScaleNonneg]
  apply Real.sqrt_le_sqrt
  rcases le_or_gt supportUpper 1 with hlo | hlo
  · have hz : ∀ α m μ, b α m μ = 0 := by
      intro α m μ
      by_contra h
      have := hsupp α m μ h
      linarith [this.1, this.2]
    have h0 : selfPairingSum n b = 0 := by
      unfold selfPairingSum crossEnergy
      simp [hz]
    rw [h0]
    positivity
  · have hL : 0 ≤ Real.log supportUpper := Real.log_nonneg hlo.le
    have hInvIntegrable : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 1 supportUpper) := by
      have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 supportUpper) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => scale12 ^ 2 * (Set.Ioo 1 supportUpper).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 hInvIntegrable).restrict).const_mul _
    have hIndicatorIntegral : ∫ μ in Set.Ioi (0 : ℝ), scale12 ^ 2 * (Set.Ioo 1 supportUpper).indicator (fun x => x⁻¹) μ =
        scale12 ^ 2 * Real.log supportUpper := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) supportUpper ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ scale12 ^ 2 * Real.log supportUpper := by
      intro α m
      rw [← hIndicatorIntegral]
      refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ =>
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
        by_cases hm : μ ∈ Set.Ioo 1 supportUpper
        · simp only [Set.indicator, hm, ite_true]
          have h0 : (0 : ℝ) ≤ b α m μ := NNReal.coe_nonneg _
          have h1 := hLowerBound17 α m μ
          have hinv : 0 ≤ μ⁻¹ := inv_nonneg.2 (le_of_lt hμ)
          have hsq : (b α m μ : ℝ) * b α m μ ≤ scale12 ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have hbZero : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, hbZero]
    have hNLogNonneg : 0 ≤ (n : ℝ) * Real.log supportUpper := mul_nonneg (Nat.cast_nonneg _) hL
    calc selfPairingSum n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, scale12 ^ 2 * Real.log supportUpper := by
          unfold selfPairingSum crossEnergy
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (scale12 ^ 2 * ((n : ℝ) * Real.log supportUpper)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (scale12 ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (hLogLe36 hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) hNLogNonneg) hT
      _ = (scale12 * T) ^ 2 := by ring

theorem transfer_bounds_of_hyp (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (he₁ : e₁ ≤ scale12)
    (hScaledSqLeR : scale12 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (hc : Function.Injective c) (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.isFiniteBasic (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ selfPairingSum n b ∧ √(selfPairingSum n b) ≤ scale12 * T ∧ (∀ v, norm2 (D.z v) ≤ √(selfPairingSum n b) + e₁) := by
  obtain ⟨P₀, hP0Mem, -⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω
    (PrimeWeights2.forMostGoodPrimes_zero_of_forall ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := self_pairing_sum_bound hLowerBound17 hsupp hcard (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (hPrimeCondition3 P₀ hP0Mem)) (Nat.cast_nonneg n))
    (hn P₀ hP0Mem)) (by linarith only [hT]) (by linarith only [hScaleLarge])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have hTwoEpsLt : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hε]
  obtain ⟨P, hPIn, hPrimeProp, hInjective⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (hCover18 v) hMostPrimes3) hTwoEpsLt
  obtain ⟨E, hE⟩ := hExistsApproximation P hPIn
  have hd := hPrimeProp E hE
  have hr : norm2 (w.A.restrictValue P (D.z v)) = norm2 (D.z v) := ArithmeticModel.norm_reduce P _
  set L := w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) with hL
  have hNormBound : norm2 L ≤ √(selfPairingSum n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · classical
      have hPrimeFact : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((c u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hNEq3
      have hCardN : N.card = k := by
        rw [hNEq3, Finset.card_image_of_injective _ (fun x y h => hInjective (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have hInftyNotMem : OnePoint.infty ∉ N := by
        simp [hNEq3]
      have hSupportRange : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (hPrimeCondition3 P hPIn)⟩
      have hwb := shear_estimate_of_windowed_gap (w.sys P h7) j b N w.uniform_zilber_pink_of_reduction (by linarith only [hT]) (hn P hPIn) hcard hb hLowerBound17 hSupportRange hint hInftyNotMem
        (by rw [hCardN]; exact hk) (by rw [hCardN]; exact hEval13) hlo hlh hhi E hE.1
      have h2 := hwb.2.1 (c v)
      rw [(placeSums_eq_of_support w.uniform_zilber_pink_of_reduction b hb hSupportRange).1] at h2
      have hLEq : L = (w.core P).shiftIncrement (shearedFieldElement (w.sys P h7) n b E none (some (.inr j)) (c v)) := by
        rw [hL, Setup2.conePoint_eq_core_shift w P h7]
        rfl
      rw [hLEq, ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2, ← h2, Real.sqrt_sq (normOf_nonneg _)]
    · have h0 : L = 0 := by
        rw [hL]
        unfold Setup2.coneSum2
        exact finsetBoxSum_zero fun α _ => by simp [Setup2.cone2, h7]
      rw [h0]
      have : norm2 (0 : (w.A.res P).M.F) = 0 := dist_self _
      rw [this]
      exact Real.sqrt_nonneg _
  calc norm2 (D.z v) = norm2 (w.A.restrictValue P (D.z v)) := hr.symm
    _ ≤ dist (w.A.restrictValue P (D.z v)) L + norm2 L := dist_triangle _ _ _
    _ ≤ e₁ + √(selfPairingSum n b) := add_le_add hd hNormBound
    _ = √(selfPairingSum n b) + e₁ := add_comm _ _

end ZeroEstimates.SignedDigitPairing
