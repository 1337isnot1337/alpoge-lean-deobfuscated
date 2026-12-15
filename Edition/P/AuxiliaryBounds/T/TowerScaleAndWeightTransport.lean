/- Reading edition
Evaluates the cone sum over two indices, transports vanishing weights across equal
profiles, and derives quantitative scale inequalities from harmonic balance and tower
hypotheses.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
import P.AuxiliaryBounds.B.BandConstantProfileIntegrals
import P.AuxiliaryBounds.E.ExponentialGridApproximationData
import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
import P.AuxiliaryBounds.B.BandApproximantExistence
import P.AuxiliaryBounds.P.PrimePowerDigitGramBound
import P.AuxiliaryBounds.C.ConvexCombinationsOfRationalApproximants
import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
import P.AuxiliaryBounds.V.VanishingWeightGramBounds
import P.AuxiliaryBounds.V.VanishingWeightShiftStability
import P.AuxiliaryBounds.C.CompatibleModularDigitApproximations
import P.ZeroEstimates.C.CATZeroBoxDistributivityEstimate
import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
import P.AuxiliaryBounds.T.TowerTruncationProfile
import P.AuxiliaryBounds.Q.QuotientEntropyBound
import P.ZeroEstimates.C.CATZeroConeShiftCompatibilityBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem cone_sum_fin_two2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u : Fin 2 → X) :
    coneSum Finset.univ u = u 0 ⊞₂ u 1 := by
  unfold coneSum
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (show (Finset.univ : Finset (Fin 2)).toList.length = 2 by simp)
  have hnd : (Finset.univ : Finset (Fin 2)).toList.Nodup := Finset.nodup_toList _
  rw [hab] at hnd ⊢
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero]
  have hANeB : a ≠ b := by simpa using hnd
  fin_cases a <;> fin_cases b <;> simp_all [box_comm]

theorem Setup2.VanishingWeights.exists_weights_same_Y_of_profile_eq (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (h : a = a')
    (J : w.VanishingWeights sc q a) : ∃ J' : w.VanishingWeights sc q a', J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem Loc.comp' {Γ Δ : Type} {Z : SampleDomain → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (fun ω => f (Z ω)) := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => by simp only [hI hxy]⟩

theorem tower_scale_bounds_of_harmonic_balance (cH cF m c : ℕ) (hmEq2 : m = 20 * cF + 60)
    (hCDef12 : c = 1000 * (m + 1) * (cH + 1) * (cF + 1)) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (hParams11 : ScalingGridBounds c sc g)
    (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T) (L : ℕ) (hConstants2 : TowerConstants2 g L) (iA tA : ℕ) (hK : g.K ≤ 2 * L)
    (hExpLe20 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)) (hLLeIA : L ≤ iA) (hiALeTA : iA ≤ tA) (htA : tA ≤ g.K)
    (hOneBetween : ∀ i, iA ≤ i → i < tA → hConstants2.hConstants2 i = 1) (hZeroAbove : ∀ i, tA ≤ i → hConstants2.hConstants2 i = 0) (hNLe19 : hConstants2.n ≤ sc.n)
    (n' b k : ℕ) (z : ℝ) (hn' : hConstants2.n ≤ n') (hk : n' + b ≤ k) (hb : sc.T ^ c ≤ (q₀ : ℝ) ^ b)
    (hPowLe36 : sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n') (hLogLe32 : k * Real.log q₀ ≤ z) (hzLeT : z ≤ sc.T)
    (targetModulus commonModulus : ℕ) [NeZero targetModulus] [NeZero commonModulus] (hBasePos3 : targetModulus = (q₀ : ℕ) ^ (n' + b)) (hModulusEq : commonModulus = (q₀ : ℕ) ^ k)
    (hMeasurable2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ commonModulus) :
    ((100 : ℝ) ≤ sc.T) ∧
    ((1 : ℝ) ≤ sc.T) ∧
    ((0 : ℝ) < sc.T) ∧
    (0 < g.β) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c) ∧
    (1 ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c) ∧
    (m ≤ c) ∧
    (m * cH ≤ c) ∧
    ((1 : ℝ) ≤ g.β) ∧
    ((1 : ℝ) ≤ g.β * sc.T) ∧
    (sc.T ≤ g.β * sc.T) ∧
    (g.β ≤ g.β * sc.T) ∧
    (∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b) ∧
    (∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b) ∧
    (∀ {a : ℕ}, a ≤ c → sc.T ^ a ≤ g.β) ∧
    (sc.lo ≤ sc.Y) ∧
    (Real.log sc.Y ≤ sc.T) ∧
    (Real.log g.β ≤ sc.T) ∧
    (0 < sc.e) ∧
    (sc.T ≤ sc.G) ∧
    (1 ≤ m) ∧
    (60 ≤ m) ∧
    (20 * cF + 60 ≤ m) ∧
    (0 < (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ sc.T ^ m) ∧
    (sc.e ≤ (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((1 : ℝ) ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((7 : ℝ) ≤ sc.Y) ∧
    ((1 : ℝ) ≤ sc.Y) ∧
    ((sc.n : ℝ) ≤ sc.T) ∧
    ((commonModulus : ℝ) = (q₀ : ℝ) ^ k) ∧
    ((1 : ℝ) ≤ (q₀ : ℝ)) ∧
    (Real.log commonModulus ≤ sc.T) ∧
    ((0 : ℝ) < commonModulus) ∧
    ((commonModulus : ℝ) ≤ Real.exp sc.T) ∧
    (sc.Y ≤ sc.Y ^ sc.n) ∧
    (∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * sc.T) ^ a ≤ commonModulus) ∧
    ((10 : ℝ) ^ 6 ≤ sc.T ^ 3) ∧
    (∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * sc.T ^ j ≤ sc.T ^ p) ∧
    (∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (sc.T ^ p)⁻¹ → C * x * sc.T ^ j ≤ 1) ∧
    (sc.T ≤ sc.Y) ∧
    ((g.K : ℝ) * g.η ≤ Real.log sc.T) ∧
    ((sc.n : ℝ) * (g.K * g.η) ≤ sc.T) ∧
    ((g.K : ℝ) * g.η ≤ sc.T) ∧
    (g.β * sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    (sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    ((g.β * sc.T ^ m) ^ cH ≤ (g.β * sc.T) ^ (m * cH)) ∧
    (sc.e * sc.T ^ m ≤ 1) ∧
    (m + 22 ≤ c) ∧
    ((1 : ℝ) ≤ sc.T ^ 22) ∧
    ((sc.T ^ 22 * ((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m)) ^ 20 ≤ sc.ω.Λ) ∧
    (((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m) ^ 20 ≤ sc.ω.Λ) ∧
    (g.β⁻¹ ≤ ((sc.T ^ m)⁻¹ / sc.T) ^ 4) ∧
    ((sc.T ^ m) ^ cH ≤ g.β) ∧
    ((g.β * sc.T) ^ (m * cH) ≤ (g.β * sc.T) ^ c) ∧
    (∀ {ζ : ℝ}, (sc.T ^ c)⁻¹ ≤ ζ → sc.ω.InDyadicRange ⌊sc.lo⌋₊ ζ) ∧
    (IsDecreasingProfile 1 (g.bandIndicatorProfile iA tA)) ∧
    (g.IsBandConstant (g.bandIndicatorProfile iA tA)) ∧
    (∀ m μ, g.bandIndicatorProfile iA tA m μ ≤ 1) ∧
    (10 * g.β ≤ (g.β * sc.T) ^ c) ∧
    ((10 : ℝ) ≤ sc.T ^ c) ∧
    (10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n') ∧
    ((targetModulus : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b) ∧
    (10 * g.β * sc.Y ≤ targetModulus) ∧
    (sc.T ≤ sc.T ^ 20) ∧
    (sc.T ^ 20 ≤ (10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    (120 * sc.T ^ 20 ≤ sc.T ^ m) ∧
    ((120 * (sc.T ^ m)⁻¹) ≤ 1 / sc.T ^ 20) ∧
    (g.β⁻¹ ≤ ((120 * (sc.T ^ m)⁻¹) / sc.T ^ 20) ^ 4) ∧
    (((10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH)) / (120 * (sc.T ^ m)⁻¹)) ^ 20 ≤ sc.ω.Λ) := by
  set T := sc.T with hTDef
  set eScale : ℝ := (T ^ m)⁻¹ with hEpsDef5
  set gScale : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with hGPrime2
  have hBalance := hParams11
  obtain ⟨⟨he, hTauBeta⟩, hKT, hKEta, hTPowLeBeta, hScaleLe, hXLambda, hBalanceAux, hThin, hYAux⟩ := hBalance
  have hHundredLeT : (100 : ℝ) ≤ T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hBetaPos : 0 < g.β := g.beta_pos
  have hce : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c := by
    intro a ha
    rw [hCDef12]
    exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := hce (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hMulExponentBound : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c := fun ha => hce (Nat.mul_le_mul_right _ ha)
  have hExponentBound : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c :=
    fun ha => (Nat.le_mul_of_pos_right _ (Nat.succ_pos cH)).trans (hMulExponentBound ha)
  have hMLeC : m ≤ c := hExponentBound (by omega)
  have hmMulCHLeC : m * cH ≤ c := (Nat.mul_le_mul_left m (Nat.le_succ cH)).trans (hMulExponentBound (by omega))
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hX1 : (1 : ℝ) ≤ g.β * T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hTLeBetaT : T ≤ g.β * T := le_mul_of_one_le_left hTPos.le hOneLeBeta
  have hBetaLeBetaT : g.β ≤ g.β * T := le_mul_of_one_le_right hBetaPos.le hOneLeT
  have hTPowMono : ∀ {a b : ℕ}, a ≤ b → T ^ a ≤ T ^ b := fun h => pow_le_pow_right₀ hOneLeT h
  have hBetaTPowMono2 : ∀ {a b : ℕ}, a ≤ b → (g.β * T) ^ a ≤ (g.β * T) ^ b := fun h => pow_le_pow_right₀ hX1 h
  have hTPowLeBeta2 : ∀ {a : ℕ}, a ≤ c → T ^ a ≤ g.β := fun h => (hTPowMono h).trans hTPowLeBeta
  have hLoLeY : sc.lo ≤ sc.Y := sc.lo_le_Y
  have hLogYLeT : Real.log sc.Y ≤ T := sc.log_Y_le_T
  have hLogBetaLeT : Real.log g.β ≤ T := log_beta_le_T hc1 hParams11
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hTLeG : T ≤ sc.G := sc.threshold_le_half
  have hm1 : 1 ≤ m := by omega
  have hSixtyLeM : 60 ≤ m := by omega
  have hMBound : 20 * cF + 60 ≤ m := by omega
  have hEPos : 0 < eScale := by simp only [hEpsDef5]; positivity
  have hTm : T ≤ T ^ m := by simpa using hTPowMono hm1
  have hee : sc.e ≤ eScale := he.trans (by simp only [hEpsDef5]; exact inv_anti₀ (by positivity) (hTPowMono hMLeC))
  have hTLeGScale : T ≤ gScale := le_max_of_le_left hTLeG
  have hOneLeGScale : (1 : ℝ) ≤ gScale := le_trans hOneLeT hTLeGScale
  have hSevenLeY : (7 : ℝ) ≤ sc.Y := sc.seven_le_Y
  have hOneLeY : (1 : ℝ) ≤ sc.Y := by linarith
  have hNLeT : (sc.n : ℝ) ≤ T := sc.n_le_T2
  have hQCastPow : (commonModulus : ℝ) = (q₀ : ℝ) ^ k := by rw [hModulusEq]; push_cast; ring
  have hOneLeQZero : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hLogQLeT : Real.log commonModulus ≤ T := by
    rw [hQCastPow, Real.log_pow]
    exact hLogLe32.trans hzLeT
  have hQPos : (0 : ℝ) < commonModulus := by rw [hQCastPow]; positivity
  have hQLeExpT : (commonModulus : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log hQPos]; exact Real.exp_le_exp.mpr hLogQLeT
  have hYLeYPowN : sc.Y ≤ sc.Y ^ sc.n := by
    simpa using pow_le_pow_right₀ hOneLeY sc.one_le_n
  have hQLowerBound : ∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * T) ^ a ≤ commonModulus := by
    intro a ha
    refine le_trans ?_ hMeasurable2
    have h1 : (g.β * T) ^ a ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
      hBetaTPowMono2 (ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    exact mul_le_mul hYLeYPowN h1 (by positivity) (by positivity)
  have hMillionLeTCube : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hHundredLeT 3
  have hConstMulLe : ∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * T ^ j ≤ T ^ p := by
    intro j p C hPNonneg hC
    calc C * T ^ j ≤ T ^ 3 * T ^ j := mul_le_mul_of_nonneg_right (hC.trans hMillionLeTCube) (by positivity)
      _ = T ^ (j + 3) := by ring
      _ ≤ T ^ p := hTPowMono hPNonneg
  have hConstMulInvLe : ∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (T ^ p)⁻¹ →
      C * x * T ^ j ≤ 1 := by
    intro j p C x hPNonneg hC hCNonneg hx0 hx
    have h1 := hConstMulLe hPNonneg hC
    have hTPowPos : 0 < T ^ p := by positivity
    calc C * x * T ^ j = x * (C * T ^ j) := by ring
      _ ≤ (T ^ p)⁻¹ * T ^ p := mul_le_mul hx h1 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ hTPowPos.ne'
  have hTY : T ≤ sc.Y := hTLeBetaT.trans ((by simpa using hBetaTPowMono2 hc1 : g.β * T ≤ (g.β * T) ^ c).trans (hScaleLe.trans hLoLeY))
  have hKEtaLeLogT : (g.K : ℝ) * g.η ≤ Real.log T := (Real.le_log_iff_exp_le hTPos).mpr hKEta
  have hNKEtaLeT : (sc.n : ℝ) * (g.K * g.η) ≤ T := by
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (hKEtaLeLogT.trans (Real.log_le_log hTPos hTY)) (by positivity)
      _ ≤ T := sc.depthBound2
  have hKEtaLeT : (g.K : ℝ) * g.η ≤ T := hKEtaLeLogT.trans ((Real.log_le_sub_one_of_pos hTPos).trans (by linarith only [hTPos]))
  have hBetaTPowLe : g.β * T ^ m ≤ (g.β * T) ^ m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by omega)) (by positivity)
  have hTPowLeBetaTPow : T ^ m ≤ (g.β * T) ^ m := pow_le_pow_left₀ hTPos.le hTLeBetaT m
  have hGPowLe : (g.β * T ^ m) ^ cH ≤ (g.β * T) ^ (m * cH) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hBetaTPowLe cH
  have hETPowLe : sc.e * T ^ m ≤ 1 := by
    have h := hee
    rw [hEpsDef5, le_inv_comm₀ he0 (by positivity)] at h
    calc sc.e * T ^ m ≤ sc.e * sc.e⁻¹ := mul_le_mul_of_nonneg_left h he0.le
      _ = 1 := mul_inv_cancel₀ he0.ne'
  have hM22LeC : m + 22 ≤ c := hExponentBound (by omega)
  have hOneLeT22 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ hOneLeT
  have hScaledPowLeLambda : (T ^ 22 * (gScale * T ^ m)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * T ^ m) ^ cH) with h | h
    · rw [hGPrime2, max_eq_right h]
      have hT22LeBetaT22 : T ^ 22 ≤ (g.β * T) ^ 22 := pow_le_pow_left₀ hTPos.le hTLeBetaT 22
      have hExpSumLeC : 20 * (22 + m * cH + m) ≤ c := by
        have h1 : 22 + m * cH + m ≤ (m + 22) * (cH + 1) := by
          rw [show (m + 22) * (cH + 1) = m * cH + m + 22 * cH + 22 by ring]
          generalize m * cH = x
          omega
        calc 20 * (22 + m * cH + m) ≤ 20 * ((m + 22) * (cH + 1)) := Nat.mul_le_mul_left 20 h1
          _ = (20 * (m + 22)) * (cH + 1) := by ring
          _ ≤ c := hMulExponentBound (by omega)
      calc (T ^ 22 * ((g.β * T ^ m) ^ cH * T ^ m)) ^ 20
          ≤ ((g.β * T) ^ 22 * ((g.β * T) ^ (m * cH) * (g.β * T) ^ m)) ^ 20 := by gcongr
        _ = (g.β * T) ^ (20 * (22 + m * cH + m)) := by ring
        _ ≤ (g.β * T) ^ c := hBetaTPowMono2 hExpSumLeC
        _ ≤ sc.ω.Λ := hXLambda
    · rw [hGPrime2, max_eq_left h]
      have hGNonneg : 0 ≤ sc.G := by linarith only [hTLeG, hOneLeT]
      have hEScaleLe : sc.e * (T ^ 22 * T ^ m) ≤ 1 := by
        have h1 : T ^ 22 * T ^ m = T ^ (m + 22) := by ring
        rw [h1]
        have h2 : sc.e ≤ (T ^ (m + 22))⁻¹ := he.trans (inv_anti₀ (by positivity) (hTPowMono hM22LeC))
        calc sc.e * T ^ (m + 22) ≤ (T ^ (m + 22))⁻¹ * T ^ (m + 22) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      calc (T ^ 22 * (sc.G * T ^ m)) ^ 20 ≤ (sc.G / sc.e) ^ 20 := by
            gcongr
            rw [le_div_iff₀ he0]
            calc T ^ 22 * (sc.G * T ^ m) * sc.e = sc.G * (sc.e * (T ^ 22 * T ^ m)) := by ring
              _ ≤ sc.G * 1 := mul_le_mul_of_nonneg_left hEScaleLe hGNonneg
              _ = sc.G := mul_one _
        _ ≤ sc.ω.Λ := sc.card_le2
  have hGScaleLeLambda : (gScale * T ^ m) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ hScaledPowLeLambda
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hOneLeT22) 20
  have hBetaInvLe : g.β⁻¹ ≤ (eScale / T) ^ 4 := by
    have h : T ^ (4 * (m + 1)) ≤ g.β := hTPowLeBeta2 (hExponentBound (by omega))
    have hEScaleDivPow : (eScale / T) ^ 4 = (T ^ (4 * (m + 1)))⁻¹ := by
      rw [hEpsDef5]; field_simp; ring
    rw [hEScaleDivPow]; exact inv_anti₀ (by positivity) h
  have hTPowCHLeBeta : (T ^ m) ^ cH ≤ g.β := by
    rw [← pow_mul]; exact hTPowLeBeta2 hmMulCHLeC
  have hBetaTPowLeC : (g.β * T) ^ (m * cH) ≤ (g.β * T) ^ c := hBetaTPowMono2 hmMulCHLeC
  have hNondegAtScale : ∀ {ζ : ℝ}, (T ^ c)⁻¹ ≤ ζ → sc.ω.InDyadicRange ⌊sc.lo⌋₊ ζ := by
    intro ζ hζ P hP
    refine ⟨(hThin P hP).1, (hThin P hP).2.trans ?_⟩
    gcongr
  have hRectValid : IsDecreasingProfile 1 (g.bandIndicatorProfile iA tA) := by
    rw [← g.intervalRect_toBoundedStep htA]
    refine RectangleRepresentation.toBoundedStep_isBounded (n := 1) _ fun i => ?_
    show (if iA ≤ i ∧ i < tA then 1 else 0) ≤ 1
    split_ifs <;> simp
  have hRectProp : g.IsBandConstant (g.bandIndicatorProfile iA tA) := by rw [← g.intervalRect_toBoundedStep htA]; exact RectangleRepresentation.toBoundedStep_adapted _
  have hRectLeOne : ∀ m μ, g.bandIndicatorProfile iA tA m μ ≤ 1 := by rw [← g.intervalRect_toBoundedStep htA]; exact RectangleRepresentation.toBoundedStep_le_one _
  have hTenBetaLe : 10 * g.β ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ≤ (g.β * T) ^ c := by simpa using hBetaTPowMono2 hc1
    calc 10 * g.β = g.β * 10 := by ring
      _ ≤ g.β * T := mul_le_mul_of_nonneg_left (by linarith only [hHundredLeT]) hBetaPos.le
      _ ≤ (g.β * T) ^ c := h1
  have hTenLeTPow : (10 : ℝ) ≤ T ^ c := by
    have h1 : T ≤ T ^ c := by simpa using hTPowMono hc1
    linarith only [h1, hHundredLeT]
  have hTenBetaYLe : 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := by
    calc 10 * g.β * sc.Y = sc.Y * (10 * g.β) := by ring
      _ ≤ sc.Y * (g.β * T) ^ c := mul_le_mul_of_nonneg_left hTenBetaLe (by positivity)
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' := hPowLe36
  have hQCastSplit : (targetModulus : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := by rw [hBasePos3]; push_cast; ring
  have hTenBetaYLeQ : 10 * g.β * sc.Y ≤ targetModulus := by
    rw [hQCastSplit]
    have hb1 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ b := one_le_pow₀ hOneLeQZero
    calc 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := hTenBetaYLe
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := le_mul_of_one_le_right (by positivity) hb1
  set e' : ℝ := 120 * eScale with hOneLeE4
  set G' : ℝ := 10 ^ 6 * T ^ 20 * gScale with hG'
  have hTLeT20 : T ≤ T ^ 20 := by simpa using hTPowMono (show 1 ≤ 20 by norm_num)
  have hT20LeG : T ^ 20 ≤ G' := by
    have h1 : (1 : ℝ) ≤ 10 ^ 6 * gScale := by
      calc (1 : ℝ) ≤ gScale := hOneLeGScale
        _ ≤ 10 ^ 6 * gScale := le_mul_of_one_le_left (by linarith only [hOneLeGScale]) (by norm_num)
    calc T ^ 20 = T ^ 20 * 1 := (mul_one _).symm
      _ ≤ T ^ 20 * (10 ^ 6 * gScale) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G' := by rw [hG']; ring
  have hT20LeTm : 120 * T ^ 20 ≤ T ^ m := by
    have h1 : T ^ 22 ≤ T ^ m := hTPowMono (by omega)
    have h2 : (120 : ℝ) ≤ T ^ 2 := by nlinarith only [hHundredLeT]
    calc 120 * T ^ 20 ≤ T ^ 2 * T ^ 20 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = T ^ 22 := by ring
      _ ≤ T ^ m := h1
  have hELeInvT20 : e' ≤ 1 / T ^ 20 := by
    rw [hOneLeE4, hEpsDef5, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hT20LeTm]
  have hτ' : g.β⁻¹ ≤ (e' / T ^ 20) ^ 4 := by
    have h : T ^ (4 * (m + 20)) ≤ g.β := hTPowLeBeta2 (hExponentBound (by omega))
    have h4 : (eScale / T ^ 20) ^ 4 = (T ^ (4 * (m + 20)))⁻¹ := by rw [hEpsDef5]; field_simp; ring
    calc g.β⁻¹ ≤ (T ^ (4 * (m + 20)))⁻¹ := inv_anti₀ (by positivity) h
      _ = (eScale / T ^ 20) ^ 4 := h4.symm
      _ ≤ (e' / T ^ 20) ^ 4 := by
          gcongr
          rw [hOneLeE4]; linarith only [hEPos]
  have hRatioPowLeLambda : (G' / e') ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ hScaledPowLeLambda
    apply pow_le_pow_left₀ (by positivity)
    rw [hG', hOneLeE4, hEpsDef5, div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 6 ≤ 120 * T ^ 2 := by nlinarith only [hHundredLeT]
    calc 10 ^ 6 * T ^ 20 * gScale ≤ 120 * T ^ 2 * T ^ 20 * gScale := by gcongr
      _ = T ^ 22 * (gScale * T ^ m) * (120 * (T ^ m)⁻¹) := by
          field_simp
  exact ⟨hHundredLeT, hOneLeT, hTPos, hBetaPos, hce, hc1, hMulExponentBound, hExponentBound, hMLeC, hmMulCHLeC, hOneLeBeta, hX1, hTLeBetaT, hBetaLeBetaT, hTPowMono, hBetaTPowMono2, hTPowLeBeta2, hLoLeY,
    hLogYLeT, hLogBetaLeT, he0, hTLeG, hm1, hSixtyLeM, hMBound, hEPos, hTm, hee, hTLeGScale, hOneLeGScale, hSevenLeY, hOneLeY, hNLeT, hQCastPow, hOneLeQZero, hLogQLeT, hQPos,
    hQLeExpT, hYLeYPowN, hQLowerBound, hMillionLeTCube, hConstMulLe, hConstMulInvLe, hTY, hKEtaLeLogT, hNKEtaLeT, hKEtaLeT, hBetaTPowLe, hTPowLeBetaTPow, hGPowLe, hETPowLe, hM22LeC, hOneLeT22, hScaledPowLeLambda,
    hGScaleLeLambda, hBetaInvLe, hTPowCHLeBeta, hBetaTPowLeC, hNondegAtScale, hRectValid, hRectProp, hRectLeOne, hTenBetaLe, hTenLeTPow, hTenBetaYLe, hQCastSplit, hTenBetaYLeQ, hTLeT20, hT20LeG,
    hT20LeTm, hELeInvT20, hτ', hRatioPowLeLambda⟩

end ZeroEstimates
