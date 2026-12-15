/- Reading edition
Derives basic bounds on scale data and explicit polynomial and entropy error inequalities
in parameters T, R0 and β used when assembling rational approximant families over bands.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
public import P.AuxiliaryBounds.C.ConvexCombinationsOfRationalApproximants
public import P.AuxiliaryBounds.C.ConeStabilityUnderRareDisagreement
public import P.AuxiliaryBounds.R.RationalApproximantToleranceRelaxation
public import P.AuxiliaryBounds.G.GridAdaptedGlueDecomposition
public import P.AuxiliaryBounds.B.BandApproximantVanishingWeights

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem InfiniteDepthScaling.scale_basic_bounds (sc : InfiniteDepthScaling) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hNonzero
    have h1 := sc.ω.weightSum3
    rw [Finset.not_nonempty_iff_eq_empty.1 hNonzero, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.primeGe P hP) (sc.bounded2 P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.depthBound2
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem exists_power_for_grid_cell_glue {C : ℕ} (hC : ∀ (w : Setup2) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ)
    (ω : PrimeWeights2) (q : ℕ) [NeZero q], (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi →
    hi < 1.09 * lam → ω.SupportedIn (lam ^ C) Y → ω.InDyadicRange Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ →
    Y ^ n * lam ^ C ≤ q → (q : ℝ) ≤ Real.exp T →
    Nonempty (w.RationalApproximantFamily ω q n (glue2 j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (hW : GridSizeBounds c sc g sc.T)
    (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) (hqLeExp2 : (q : ℝ) ≤ Real.exp sc.T)
    (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.RationalApproximantFamily sc.ω q sc.n (glue2 (j + 1) (g.windowBand i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨hK, hKEta, hβ, hlo, hΛ, -, hWAux, -⟩ := hW
  obtain ⟨h7, hYBound, hnScale⟩ := sc.scale_basic_bounds
  have hT := sc.hundred_le_T
  have hTOne2 : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaPos5 := g.beta_pos
  have hη := g.eta_pos
  have hCLe : C ≤ c := by nlinarith
  have hKCLe : k * C ≤ c := by omega
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hTOne2) hβ
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with hLamLowerBound
  have hBetaLeLam : g.β ≤ lam := le_mul_of_one_le_right hBetaPos5.le (Real.one_le_exp (by positivity))
  have hLamLe : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) hKEta) hBetaPos5.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have hTwoLeTk : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ hTOne2 (by omega))
  have hTkPowLeLam : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hTOne2 hKCLe) (le_trans hβ hBetaLeLam)
  have hLamPowLe : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) hLamLe C) (pow_le_pow_right₀ hOneLeBetaT hCLe)
  have hExpEtaLt : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.etaLe2])
    have h2 := g.etaLe2
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [hLamLowerBound, mul_assoc, ← Real.exp_add]; ring_nf
  have hLamPos : 0 < lam := by positivity
  have hLogYLeT : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
    nlinarith [sc.depthBound2]
  have J := hC w (sc.T ^ k) hTwoLeTk sc.n (j + 1) lam lam (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans hnScale (le_self_pow₀ hTOne2 (by omega))) j.2 hTkPowLeLam (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right hLamPos (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans hLamPowLe hlo) (sc.bounded2 P hP).1, (sc.bounded2 P hP).2⟩)
    (fun P hP => ⟨(hWAux P hP).1, le_trans (hWAux P hP).2 (by
      have hFloorNonneg : (0 : ℝ) ≤ ⌊sc.lo⌋₊ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ hFloorNonneg
      have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
        rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hTOne2 hKCLe)
      linarith)⟩)
    (le_trans hLogYLeT (le_self_pow₀ hTOne2 (by omega)))
    (le_trans hLamPowLe hΛ)
    (le_trans (mul_le_mul_of_nonneg_left hLamPowLe (by positivity)) hq)
    (le_trans hqLeExp2 (Real.exp_le_exp.2 (le_self_pow₀ hTOne2 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := Setup2.RationalApproximantFamily.mono w J le_rfl (mul_le_mul_of_nonneg_right hLamLe (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩


theorem parameter_inequalities {T X R₀ β scale13 K n : ℝ} (hT : 100 ≤ T) (hX : scale13 * T ^ 3 = X) (hGOne4 : 1 ≤ scale13) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + 2000 * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + scale13⁻¹ / 10 ≤ 7 / 10 * scale13⁻¹ ∧
    (K * n + 1) * X⁻¹ + scale13⁻¹ / 10 ≤ scale13⁻¹ := by
  have hTOne2 : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have hXSign : 0 < X := by rw [← hX]; positivity
  have hXInv : X⁻¹ = scale13⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * scale13⁻¹ := by
    rw [hXInv]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (scale13⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * scale13⁻¹ := by ring
      _ ≤ 1 / 50 * scale13⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have hLogLe : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ β) (by linarith : (0:ℝ) ≤ T)) (by linarith : (0:ℝ) ≤ R₀)]
    have h2 : 2000 * N * S * Real.log (2 * S / X⁻¹) ≤ 2000 * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left hLogLe (by positivity)
    have h3 : 2000 * N * S * (2 * S * X) ≤ 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have h4 : 2 * β * T ^ 3 * R₀ + 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤
        β * T ^ 10 * R₀ ^ 2 * X := by
      have hT4Large : (288000 : ℝ) + 2 ≤ T ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
        norm_num at this ⊢; linarith
      have hX1 : 1 ≤ X := by nlinarith
      have hR0LeSq : R₀ ≤ R₀ ^ 2 := by nlinarith
      have e1 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have a1 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ hTOne2 (by norm_num)
        have a2 : T ^ 3 * R₀ ≤ T ^ 6 * R₀ ^ 2 := mul_le_mul a1 hR0LeSq (by positivity) (by positivity)
        have a3 : T ^ 6 * R₀ ^ 2 ≤ T ^ 6 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
        have hBetaMono : β * (T ^ 3 * R₀) ≤ β * (T ^ 6 * R₀ ^ 2 * X) :=
          mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
        nlinarith
      have e2 : 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤ 288000 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have : T ^ 6 * R₀ ^ 2 * X ≤ β * T ^ 6 * R₀ ^ 2 * X := by
          have : 0 ≤ T ^ 6 * R₀ ^ 2 * X := by positivity
          nlinarith
        nlinarith
      have hConstAbsorb : (288000 + 2) * (β * T ^ 6 * R₀ ^ 2 * X) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
        have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 4 * (β * T ^ 6 * R₀ ^ 2 * X) := by ring
        rw [this]; gcongr
      linarith
    linarith
  · have hk := hNX
    have hy : 0 < scale13⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < scale13⁻¹ := by positivity
    nlinarith

theorem four_entropy_error_le {T scale13 : ℝ} (hT : 100 ≤ T) (hGOne4 : 1 ≤ scale13) :
    4 * hKBound6 (2 * (scale13 ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * scale13⁻¹ := by
  have hy0 : 0 < scale13⁻¹ := by positivity
  have hy1 : scale13⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hGOne4
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have hInvMulT : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := scale13⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (scale13 ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have hY4LeY2 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have hU4LeU2 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with htDef2
  have htPos : 0 < t := by positivity
  have htLeOne : t ≤ 1 := by
    have hProd4Le2 : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul hY4LeY2 hU4LeU2 (by positivity) (by positivity)
    have hProdSqLe : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [htDef2]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge htPos htLeOne (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [htDef2]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [htDef2]; ring, hInvMulT, mul_one]
  have hTSumBound : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul hY4LeY2 hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold hKBound6
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt hTSumBound
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem cubic_error_le {T X R₀ β scale13 N S B : ℝ} (hT : 100 ≤ T) (hX : scale13 * T ^ 3 = X) (hGOne4 : 1 ≤ scale13) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (scale13⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have hTOne2 : (1 : ℝ) ≤ T := by linarith
  have hBaseLeX : scale13 ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hTOne2)
  have hCubeInvEq : 8 * S * N ^ 3 * B / (scale13⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * scale13 ^ 3) := by
    have : scale13 ≠ 0 := by positivity
    field_simp; ring
  rw [hCubeInvEq]
  have h1 : 8 * S * N ^ 3 * B * (1000 * scale13 ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have hXSign : 0 ≤ X := by rw [← hX]; positivity
    have hR0Nonneg : 0 ≤ R₀ := by linarith
    have hBetaPos5 : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have hXSign : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

end ZeroEstimates
