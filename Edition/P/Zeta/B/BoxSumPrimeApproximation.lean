/- Reading edition
Combines path approximations for two points with zero first moment and bounds the
discrepancy between prime evaluation and box addition for most good primes.
-/

module
public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.W.WeightedBoxSumsOfApproximants
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.T.TowerPlateauPartitionApproximation
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.BoxSumApproximation2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

theorem approx_box_add_and_prime_dist_le (sc : InfiniteDepthScaling) (hω : w.Support2 sc.ω) (hc : w.supportedSet ≤ sc.T) {x y : w.W.M.F} (hx0 : x.mean2 = 0)
    (hy0 : y.mean2 = 0) (hx : w.PathApproximation x sc.G sc.G (sc.e / sc.T ^ 2)) (hy : w.PathApproximation y sc.G sc.G (sc.e / sc.T ^ 2)) :
    w.PathApproximation (x ⊞₂ y) (5 * sc.G) (100 * sc.G ^ 5 / sc.e) (sc.e / sc.T) ∧
      sc.ω.ForMostGoodPrimes sc.e fun P => dist (w.reduce2 P (x ⊞₂ y)) (w.reduce2 P x ⊞₂ w.reduce2 P y) ≤ 2 * sc.e := by
  have hT := sc.hundred_le_T
  have hScaleProperty := sc.threshold_le_half
  have he := sc.tPowInvPos
  have hTPos : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos]; linarith)
  have hG : 100 ≤ sc.G := hT.trans hScaleProperty
  have hGPos : 0 < sc.G := by linarith
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hConstantLeG : w.supportedSet ≤ sc.G := hc.trans hScaleProperty
  have hc0 : 0 ≤ w.supportedSet := by linarith
  set e₀ := sc.e / sc.T ^ 2 with hEZeroDef
  set S : ℝ := 2 * (sc.G + 2) with hSEq3
  have he₀ : 0 < e₀ := by positivity
  have hTenThousandLeTSq : 10000 ≤ sc.T ^ 2 := by nlinarith
  have hEZeroLeOne : e₀ ≤ 1 := by rw [hEZeroDef, div_le_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [hSEq3]; positivity
  have hTwoSLeFiveG : 2 * S ≤ 5 * sc.G := by rw [hSEq3]; linarith
  have hSLeThreeG : S ≤ 3 * sc.G := by rw [hSEq3]; linarith
  have hOneLeTwoSDivEZero : 1 ≤ 2 * S / e₀ := by rw [le_div_iff₀ he₀]; nlinarith
  have hLogTwoSDivEZeroNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg hOneLeTwoSDivEZero
  have hLogTwoSDivEZeroBound : Real.log (2 * S / e₀) ≤ 5 * sc.G ^ 3 / sc.e := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeTwoSDivEZero)
    have h2 : 2 * S / e₀ = 2 * S * sc.T ^ 2 / sc.e := by rw [hEZeroDef, div_div_eq_mul_div]
    have hTSqLeGSq : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ hTPos.le hScaleProperty 2
    have h3 : 2 * S * sc.T ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc 2 * S * sc.T ^ 2 ≤ (5 * sc.G) * sc.G ^ 2 :=
            mul_le_mul hTwoSLeFiveG hTSqLeGSq (by positivity) (by positivity)
        _ = 5 * sc.G ^ 3 := by ring
    have h4 : 2 * S * sc.T ^ 2 / sc.e ≤ 5 * sc.G ^ 3 / sc.e := div_le_div_of_nonneg_right h3 he.le
    linarith
  set H : ℝ := 2 * sc.G + w.supportedSet * 2 * S * Real.log (2 * S / e₀) with hHEq2
  have hHNonneg : 0 ≤ H := by rw [hHEq2]; positivity
  have hH : H ≤ 27 * sc.G ^ 5 / sc.e := by
    have hGLeGFifthDivE : sc.G ≤ sc.G ^ 5 / sc.e := by
      rw [le_div_iff₀ he]
      have : sc.G ≤ sc.G ^ 5 := by
        calc sc.G = sc.G ^ 1 := (pow_one _).symm
          _ ≤ sc.G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hm : w.supportedSet * 2 * S ≤ sc.G * (5 * sc.G) := by
      calc w.supportedSet * 2 * S = w.supportedSet * (2 * S) := by ring
        _ ≤ sc.G * (5 * sc.G) := mul_le_mul hConstantLeG       hTwoSLeFiveG (by positivity) hGPos.le
    have hb : w.supportedSet * 2 * S * Real.log (2 * S / e₀) ≤ sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) :=
      mul_le_mul hm hLogTwoSDivEZeroBound hLogTwoSDivEZeroNonneg (by positivity)
    have hb' : sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) = 25 * (sc.G ^ 5 / sc.e) := by ring
    have : 27 * sc.G ^ 5 / sc.e = 27 * (sc.G ^ 5 / sc.e) := by ring
    rw [hHEq2]; linarith
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.lambdaLe
    have hy : 100 ≤ sc.G / sc.e := hG.trans (le_div_self hGPos.le he he1)
    have hnum : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) ≤
        sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) := by
      have hScaledSHBound : 8 * S * (2 : ℝ) ^ 3 * H ≤ 8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e) := by
        have : 8 * S * (2 : ℝ) ^ 3 * H = 8 * S * 8 * H := by norm_num
        rw [this]
        have hScaledSLeScaledG : 8 * S * 8 ≤ 8 * (3 * sc.G) * 8 := by linarith
        exact mul_le_mul hScaledSLeScaledG hH hHNonneg (by positivity)
      exact mul_le_mul (hdc.trans hConstantLeG) hScaledSHBound (by positivity) hGPos.le
    have heq : sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 =
        5184 * (sc.G ^ 7 / sc.e ^ 4) := by ring
    have h7 : sc.G ^ 7 / sc.e ^ 4 ≤ (sc.G / sc.e) ^ 7 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one he.le he1 (by norm_num))
    have hRatioPowSevenBound : 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 20 := by
      have hy0 : 0 ≤ sc.G / sc.e := by linarith
      have h13 : (5184 : ℝ) ≤ (sc.G / sc.e) ^ 13 := by
        calc (5184 : ℝ) ≤ 100 ^ 13 := by norm_num
          _ ≤ (sc.G / sc.e) ^ 13 := pow_le_pow_left₀ (by norm_num) hy 13
      calc 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 13 * (sc.G / sc.e) ^ 7 :=
            mul_le_mul_of_nonneg_right h13 (pow_nonneg hy0 7)
        _ = (sc.G / sc.e) ^ 20 := by ring
    calc (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3
        ≤ sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5184 * (sc.G ^ 7 / sc.e ^ 4) := heq
      _ ≤ 5184 * (sc.G / sc.e) ^ 7 := by linarith
      _ ≤ _ := hRatioPowSevenBound
  have hsum := w.weighted_box_sum_path_approx (ι := Fin 2) Finset.univ (N := 2) (by simp) (by norm_num) ![x, y]
    (fun _ => 1) sc.ω hω (R₀ := sc.G) (B₀ := sc.G) (e₀ := e₀) (e₁ := sc.e) (S := S)
    (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
    (fun _ _ => le_rfl) (by linarith) hGPos.le he₀ hEZeroLeOne he (by rw [hSEq3]; push_cast; ring)
    (by push_cast; exact hΛ)
  have hPairSum : (coneSum Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • (![x, y] : Fin 2 → w.W.M.F) i) = x ⊞₂ y := by
    rw [ZeroEstimates.cone_sum_fin_two2]; simp
  have hPairSumEq : ∀ P, (coneSum Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • w.reduce2 P ((![x, y] : Fin 2 → w.W.M.F) i)) =
      w.reduce2 P x ⊞₂ w.reduce2 P y := fun P => by rw [ZeroEstimates.cone_sum_fin_two2]; simp
  obtain ⟨h1, h2⟩ := hsum
  push_cast at h1 h2
  have hFortyDivLeOne : 40 / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith
  have hE : 40 * e₀ ≤ sc.e / sc.T := by
    rw [hEZeroDef, show 40 * (sc.e / sc.T ^ 2) = sc.e / sc.T * (40 / sc.T) by ring]
    exact mul_le_of_le_one_right (by positivity) hFortyDivLeOne
  have hFortyEZeroLeE : 40 * e₀ ≤ sc.e := hE.trans (div_le_self he.le (by linarith))
  have hHExpanded := hH
  rw [hHEq2] at hHExpanded
  have hfin : 27 * sc.G ^ 5 / sc.e ≤ 100 * sc.G ^ 5 / sc.e :=
    div_le_div_of_nonneg_right (by nlinarith [pow_pos hGPos 5]) he.le
  refine ⟨?_, ?_⟩
  · rw [hPairSum] at h1
    exact ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono w h1 (by linarith) (by linarith) (by linarith)
  · refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω h2 le_rfl fun P _ hP => ?_
    rw [hPairSum, hPairSumEq] at hP
    linarith
end ZetaTheory.RealizationSystem.BoxSumApproximation2
