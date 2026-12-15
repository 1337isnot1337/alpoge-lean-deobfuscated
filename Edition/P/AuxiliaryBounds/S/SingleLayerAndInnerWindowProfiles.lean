/- Reading edition
Proves single-layer profiles are decreasing and uniformly bounded, clipped inner windows
are measurable and at most one, bounds the log cut index and window integral, and
assembles reversed window bounds.
-/

module
public import P.AuxiliaryBounds.R.RegimeParameterConsequencesPart2
public import P.AuxiliaryBounds.I.InnerOuterLogWindows
public import P.AuxiliaryBounds.S.SingleLayerWindowApproximation
public import P.AuxiliaryBounds.C.CappedTowerProfileEnergyBound
public import P.AuxiliaryBounds.C.ColumnSliceProductBoundOverIntegers
public import P.AuxiliaryBounds.L.LiftPropertyStability
public import P.AuxiliaryBounds.W.WeightedHypothesisTransport
public import P.AuxiliaryBounds.S.SingleLayerTentRescaling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace ParameterBounds4
open ZeroEstimates.RectangleRepresentation

section ParamFacts
variable {w : Setup2} {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem singleLayerProfile_decreasing {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    (hGammaLeOne : ∀ μ, γ μ ≤ 1) : IsDecreasingProfile n (singleLayerProfile γ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => ?_⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold singleLayerProfile
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold singleLayerProfile
    split_ifs
    · exact hGammaLeOne μ
    · exact zero_le_one
  · simp [singleLayerProfile]
  · unfold singleLayerProfile
    split_ifs with h0
    · omega
    · rfl

theorem uniformProfileBounds_singleLayer {ω : PrimeWeights2} {S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {f : ι → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i μ, f i μ ≤ 1) (hS : 1 ≤ S)
    (hc : (Fintype.card ι : ℝ) ≤ S) (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasUniformProfileBounds ω S n (fun (_ : Nat.Primes) i => singleLayerProfile (f i)) := by
  refine ⟨fun P _ => ⟨fun i => singleLayerProfile_decreasing hn (hf i) (hf1 i), fun i d μ => ?_⟩, hc, hP⟩
  have : singleLayerProfile (f i) d μ ≤ 1 := by
    unfold singleLayerProfile
    split_ifs
    · exact hf1 i μ
    · exact zero_le_one
  exact le_trans (by exact_mod_cast this) hS

theorem measurable_clip_innerWindow (g : ExtendedGridPoint) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν => (clippedAffineRamp A α (innerWindow g L m ℓ wd ν)).toNNReal := by
  have hc : Continuous (clippedAffineRamp A α) := by
    unfold clippedAffineRamp
    fun_prop
  exact (hc.measurable.comp (measurable_innerWindow g L m ℓ wd)).real_toNNReal

theorem clip_toNNReal_le_one (A α : ℕ) (x : ℝ) : (clippedAffineRamp A α x).toNNReal ≤ 1 := by
  have : clippedAffineRamp A α x ≤ 1 := min_le_left _ _
  exact Real.toNNReal_le_one.mpr this

theorem singleLayerProfile_le_one {γ : ℝ → ℝ≥0} (hGammaLeOne : ∀ μ, γ μ ≤ 1) (d : ℕ) (μ : ℝ) :
    (singleLayerProfile γ d μ : ℝ) ≤ 1 := by
  have : singleLayerProfile γ d μ ≤ 1 := by
    unfold singleLayerProfile
    split_ifs
    · exact hGammaLeOne μ
    · exact zero_le_one
  exact_mod_cast this

theorem logCutIndex_bounds {g : ExtendedGridPoint} {L m : ℕ} {wd : ℝ} (hOneLeMSq : 2 ≤ (m : ℝ)) (hj : 0 < g.scaledLevel2 L)
    (hWidthLe3 : g.scaledLevel2 L ≤ (m : ℝ) * wd) :
    0 ≤ logCutIndex g L m ((m : ℝ) * wd) ∧
    g.scaledLevel2 L / 2 * Real.exp (((logCutIndex g L m ((m : ℝ) * wd) : ℝ) + windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) := by
  have hm : 1 ≤ (m : ℝ) := by linarith
  have hInvMPowPos : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have hInvMPowLeHalf : ((m : ℝ) ^ 40)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) (hOneLeMSq.trans (le_self_pow₀ hm (by norm_num)))
  have hj2 : 0 < g.scaledLevel2 L / 2 := by positivity
  have hx1 : 1 ≤ (m : ℝ) * wd / (g.scaledLevel2 L / 2) := by
    rw [le_div_iff₀ hj2]
    linarith
  have hLogRatioNonneg : 0 ≤ Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) := Real.log_nonneg hx1
  have hIndexEqFloor : logCutIndex g L m ((m : ℝ) * wd) =
      ⌊Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := rfl
  refine ⟨?_, ?_⟩
  · rw [hIndexEqFloor]
    exact Int.floor_nonneg.mpr (div_nonneg hLogRatioNonneg hInvMPowPos.le)
  · have hfl : ((logCutIndex g L m ((m : ℝ) * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
        Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) := by
      rw [hIndexEqFloor]
      have := Int.floor_le (Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
      rwa [le_div_iff₀ hInvMPowPos] at this
    have hCountMulInvPowLeOne : (windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
      unfold windowRadius
      have hc := Nat.ceil_lt_add_one (show 0 ≤ (1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ by positivity)
      have h2 : ((⌈(1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹⌉₊ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          ((1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ + 1) * ((m : ℝ) ^ 40)⁻¹ :=
        mul_le_mul_of_nonneg_right hc.le hInvMPowPos.le
      rw [add_mul, div_mul_cancel₀ _ hInvMPowPos.ne'] at h2
      linarith
    have hsum : (((logCutIndex g L m ((m : ℝ) * wd) : ℤ) : ℝ) + windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
        ((m : ℝ) ^ 40)⁻¹ ≤ Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) + 1 := by
      rw [add_mul]
      linarith
    have hM : 0 ≤ (m : ℝ) * wd := by linarith
    calc g.scaledLevel2 L / 2 * Real.exp ((((logCutIndex g L m ((m : ℝ) * wd) : ℤ) : ℝ) +
          windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.scaledLevel2 L / 2 * Real.exp (Real.log ((m : ℝ) * wd / (g.scaledLevel2 L / 2)) + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) * wd * Real.exp 1 := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
          field_simp
      _ ≤ 3 * ((m : ℝ) * wd) := by
          have := Real.exp_one_lt_d9
          nlinarith

theorem integral_innerWindow_le {g : ExtendedGridPoint} {L m h : ℕ} {ℓ wd : ℝ} {iA tA : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (hVarPos : 0 < wd) (hj : 0 < g.scaledLevel2 L) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA) :
    ∫ μ, innerWindow g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  have hle : ∀ μ, innerWindow g L m ℓ wd μ ≤ (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ := by
    intro μ
    by_cases h1 : μ ≤ g.scaledLevel2 L / 3
    · rw [hE.2.2.2.2 μ h1]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    by_cases h2 : 2 * ((m : ℝ) * wd) < μ
    · rw [innerWindow_eq_zero_of_large hm hℓ hVarPos h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    have hThirdLtMu : g.scaledLevel2 L / 3 < μ := lt_of_not_ge h1
    have h2' : μ ≤ 2 * ((m : ℝ) * wd) := le_of_not_gt h2
    rw [Set.indicator_of_mem (show μ ∈ Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd)) from ⟨by linarith, h2'⟩)]
    exact (innerWindow_mem_unit hm hℓ μ).2
  have hint : Integrable ((Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  calc ∫ μ, innerWindow g L m ℓ wd μ ≤ ∫ μ, (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (innerWindow_mem_unit hm hℓ μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 * ((m : ℝ) * wd) := by
        rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]

theorem has_innerWindow_clip_profiles (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (hTenLeKappa : 10 ≤ κ₃) (hKappaLe9 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, RegimeParams κ₃ ω g L m h k Y ℓ S G wd → IsAdmissibleModulus κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.scaledLevel2 L / 2 * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.Has2 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun μ =>
          (clippedAffineRamp (2 ^ h) α (logWindowWeight ((fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.scaledLevel2 L / 2) j₁ j₂ μ)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, logWindowWeight ((fun x => (iteratedShave (200 * ℓ) (tentBumpNN (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.scaledLevel2 L / 2) j₁ j₂ μ) +
          g.scaledLevel2 L / 2 * Real.exp (((j₂ : ℝ) + windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => singleLayerProfile fun ν =>
              (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - ((indexEquiv2 x).1 : ℕ)) (innerWindow g L m ℓ wd ν)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hreg := hParams9.growth_scale
  have hSizeAux := hParams9.hKappaBound10
  have hMillionLeM : (10 : ℝ) ^ 6 ≤ m := hParams9.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hMillionLeM
  have hTwoLeMReal : (2 : ℝ) ≤ m := le_trans (by norm_num) hMillionLeM
  have hOneLeMSq : 2 ≤ m := by exact_mod_cast hTwoLeMReal
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hOneLeEll : (1 : ℝ) ≤ ℓ := by linarith [hParams9.hBaseBound9]
  have hOneLeScaledEll : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hScaledEllLeM : 200 * ℓ ≤ m := le_trans (le_self_pow₀ hOneLeScaledEll (by omega)) hParams9.hEllSqBound
  have hMPowLeS : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hParams9.hMPowLe3
  have hSTenthLeWd : S ^ 10 ≤ wd := pow_ten_le_width hParams9
  have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) hSTenthLeWd
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hParams9.hCastBound3
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hTwoPowSqLe : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have hFourMPowLeS : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have hCardFinLeS : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have hCardProdLeS : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have hLogBound : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := hParams9.hLogPrimeLe2 P hP
    have hLogNonneg : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have hEllLeM3 : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans hEllLeM3) hLogNonneg (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hMPowLeS
  have hj : 0 < g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2
    exact mul_pos g.beta_pos (Real.exp_pos _)
  have hWidthLe3 : g.scaledLevel2 L ≤ (m : ℝ) * wd := by
    calc g.scaledLevel2 L ≤ g.scaledLevel2 L * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := hParams9.hLowerLe
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left hWdPos.le hm1
  obtain ⟨hj₂, hJBound⟩ := logCutIndex_bounds hTwoLeMReal hj hWidthLe3
  have hMWdLeSq : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have hTripleLe := hJBound.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (logCutIndex g L m ((m : ℝ) * wd)) (hParams9.mono hTenLeKappa hKappaLe9)
    (admissibleModulus_mono hParams9 hKappaLe9 (admissibleModulus_one_of_double hParams9 hq)) le_rfl hj₂ hTripleLe
  have hint := integral_innerWindow_le hOneLeMSq hOneLeEll hWdPos hj hE
  have hIntegralNonneg : 0 ≤ ∫ μ, innerWindow g L m ℓ wd μ :=
    integral_nonneg fun μ => (innerWindow_mem_unit hOneLeMSq hOneLeEll μ).1
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have hPowKappaMono : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ hOneLeScaledEll hKappaLe9
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ hOneLeScaledEll (by omega)
  have hMWdNonneg : 0 ≤ (m : ℝ) * wd := by positivity
  have hScaledExpNonneg : 0 ≤ g.scaledLevel2 L / 2 * Real.exp (((logCutIndex g L m ((m : ℝ) * wd) : ℝ) +
      windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have hLogIntegralSumBound : Real.log q * (∫ μ, innerWindow g L m ℓ wd μ) +
      g.scaledLevel2 L / 2 * Real.exp (((logCutIndex g L m ((m : ℝ) * wd) : ℝ) +
        windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, innerWindow g L m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint hIntegralNonneg (by positivity)
    have h2 := mul_le_mul hJBound hPowKappaMono (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have hScaledBound := mul_le_mul_of_nonneg_left hLogIntegralSumBound (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have hMPowLeWd : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) hMPowLeS)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) hSTenthLeWd)
  have hOneLeWd : 1 ≤ wd := le_trans (one_le_pow₀ hm1) hMPowLeWd
  have hScaledEllPowLeM : (200 * ℓ) ^ κ ≤ m := hParams9.hEllSqBound
  have hGBound : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := hMPowLeWd.trans (le_self_pow₀ hOneLeWd (by norm_num))
    have hPowNonneg : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul hTwoPowSqLe (mul_le_mul_of_nonneg_left hScaledEllPowLeM (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := hParams9.hPowFourLe
  have hInnerLeG : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) hGBound
  have hmeas : ∀ α : ℕ, Measurable fun ν => (clippedAffineRamp (2 ^ h) α (innerWindow g L m ℓ wd ν)).toNNReal :=
    fun α => measurable_clip_innerWindow g L m (2 ^ h) α ℓ wd
  have hEachNNRealLeOne : ∀ (α : ℕ) μ, (clippedAffineRamp (2 ^ h) α (innerWindow g L m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => clip_toNNReal_le_one _ _ _
  have H2 : w.Has2 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) α (innerWindow g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    Setup2.Has2.mono' H1 hScaledBound le_rfl
  have hBoundedOne : HasUniformProfileBounds ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) α (innerWindow g L m ℓ wd ν)).toNNReal) :=
    uniformProfileBounds_singleLayer le_rfl (fun α => hmeas α) (fun α => hEachNNRealLeOne α) hS1 hCardFinLeS (hLogBound 1 (by omega))
  have hHasTwoM : w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) α (innerWindow g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => Setup2.HasWeightedApprox.raise_order_of_vanishing (by omega) hBoundedOne (H2 X hX)
  have hBoundedTwoM : HasUniformProfileBounds ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) α (innerWindow g L m ℓ wd ν)).toNNReal) :=
    uniformProfileBounds_singleLayer (by omega) (fun α => hmeas α) (fun α => hEachNNRealLeOne α) hS1 hCardFinLeS (hLogBound (2 * m) le_rfl)
  have hHasTwoM2 : w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine HypothesisTransport.has_of_equiv Fin.revPerm (fun _ => rfl) hBoundedTwoM (fun P _ α => ?_) hHasTwoM
    have hα := α.isLt
    have hRevPerm : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [hRevPerm]
  have hRegularityEstimate := Setup2.Has2.abelianProd (w := w) hreg (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (innerWindow g L m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hInnerLeG)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact hGBound)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => singleLayerProfile_decreasing (by omega) (hmeas _) (hEachNNRealLeOne _))
    (fun _ P α d μ => singleLayerProfile_le_one (hEachNNRealLeOne _) d μ)
    (size_params_and_prime_power_bound hParams9 hq (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => hHasTwoM2)
  have hBoundedPair : HasUniformProfileBounds ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (innerWindow g L m ℓ wd ν)).toNNReal) :=
    uniformProfileBounds_singleLayer (by omega) (fun y => hmeas _) (fun y => hEachNNRealLeOne _) hS1 hCardProdLeS (hLogBound (2 * m) le_rfl)
  have hSymm := HypothesisTransport.has_of_equiv indexEquiv2.symm (q := fun _ => q) (fun _ => rfl) hBoundedPair
    (a' := fun (_ : Nat.Primes) (x : σ) => singleLayerProfile fun ν =>
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - ((indexEquiv2 x).1 : ℕ)) (innerWindow g L m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) hRegularityEstimate
  refine Setup2.Has2.mono' hSymm (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end ParamFacts

end ParameterBounds4
end ZeroEstimates
