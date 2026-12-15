/- Reading edition
P.M39226 · Which part of the integration range contributes to the support envelope?

For real m, v, u the density `normSqIntegrand m v u` (source line 12) is
max(1 − 2u − 4v/(mu), 0)²/u. The envelope E(v, μ) = `supportEnvelope m v μ` (14) is its integral
over 0 < u < μ/2, taken in [0, ∞].

Order.
· For m > 0, E is nonincreasing in v (22–35), because the density is.
· E is nondecreasing in μ (37–39), because only the range of integration grows.

Support. Let m > 0, v > 0 and μ > 0, and put a = 4v/m and b = min(μ, 1)/2. The density is 0 as soon
as 1 − 2u − 4v/(mu) ≤ 0 (16–20). For u > 0 this holds if u ≤ a, where the last term is already at
least 1, and if u ≥ 1/2. So only a < u < b can contribute.
· If 8v ≥ m min(μ, 1), then b ≤ a and E(v, μ) = 0 (41–67).
· In general E(v, μ) ≤ log(m min(μ, 1)/(8v)), where a negative logarithm is replaced by 0 (69–138).
  Between a and b the positive part is at most 1, so the density is at most 1/u (83–115). The
  integral of 1/u from a to b is log(b/a) (116–138).

For m = 8, μ = 1 and v = 1/16 the range is 1/32 < u < 1/2 and the bound is log 16. P.M14348 measures
how long E stays above a given level as v grows, and P.M22506 turns the logarithmic bound into
exponential decay of that length.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open MeasureTheory Set
open scoped ENNReal

def normSqIntegrand (m v u : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 / u)

def supportEnvelope (m v μ : ℝ) : ℝ≥0∞ := ∫⁻ u in Ioo 0 (μ / 2), normSqIntegrand m v u

theorem normSqIntegrand_eq_zero_of_nonpos {m v u : ℝ} (h : 1 - 2 * u - 4 * v / (m * u) ≤ 0) :
    normSqIntegrand m v u = 0 := by
  unfold normSqIntegrand
  rw [max_eq_right h]
  simp

theorem supportEnvelope_antitone_v {m v v' : ℝ} (hm : 0 < m) (hWitness : v ≤ v') (μ : ℝ) :
    supportEnvelope m v' μ ≤ supportEnvelope m v μ := by
  unfold supportEnvelope
  refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
  unfold normSqIntegrand
  apply ENNReal.ofReal_le_ofReal
  have hu0 : 0 < u := hu.1
  have h1 : 4 * v / (m * u) ≤ 4 * v' / (m * u) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hm hu0).le
  have h2 : max (1 - 2 * u - 4 * v' / (m * u)) 0 ≤ max (1 - 2 * u - 4 * v / (m * u)) 0 :=
    max_le_max (by linarith) le_rfl
  have h3 : (max (1 - 2 * u - 4 * v' / (m * u)) 0) ^ 2 ≤ (max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ 0) h2 2
  exact div_le_div_of_nonneg_right h3 hu0.le

theorem supportEnvelope_mono_mu (m v : ℝ) {μ μ' : ℝ} (hμ : μ ≤ μ') : supportEnvelope m v μ ≤ supportEnvelope m v μ' := by
  unfold supportEnvelope
  exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))

theorem supportEnvelope_zero_of_cutoff_le {m v μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hWitness : m * min μ 1 ≤ 8 * v) :
    supportEnvelope m v μ = 0 := by
  unfold supportEnvelope
  have hMinMuOnePos : 0 < min μ 1 := lt_min hμ one_pos
  have hNz2 : 0 < v := by
    have : 0 < m * min μ 1 := mul_pos hm hMinMuOnePos
    linarith
  have h0 : ∀ u ∈ Ioo (0 : ℝ) (μ / 2), normSqIntegrand m v u = 0 := by
    intro u hu
    have hu0 : 0 < u := hu.1
    apply normSqIntegrand_eq_zero_of_nonpos
    by_cases hu2 : 1 / 2 ≤ u
    · have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
      linarith
    · push_neg at hu2
      have hULtHalfMinMu : u < min μ 1 / 2 := by
        rw [lt_div_iff₀ two_pos]
        exact lt_min (by linarith [hu.2]) (by linarith)
      have hmul : m * u < m * (min μ 1 / 2) := mul_lt_mul_of_pos_left hULtHalfMinMu hm
      have hMulHalfAssoc : m * (min μ 1 / 2) = m * min μ 1 / 2 := by ring
      have hle : m * u ≤ 4 * v := by linarith
      have : 1 ≤ 4 * v / (m * u) := (one_le_div (mul_pos hm hu0)).mpr hle
      linarith
  have h1 : ∫⁻ u in Ioo 0 (μ / 2), normSqIntegrand m v u ≤ ∫⁻ _u in Ioo 0 (μ / 2), (0 : ℝ≥0∞) :=
    setLIntegral_mono' measurableSet_Ioo fun u hu => (h0 u hu).le
  rw [lintegral_zero] at h1
  exact le_antisymm h1 (zero_le)

theorem supportEnvelope_le_log {m v μ : ℝ} (hm : 0 < m) (hWitness : 0 < v) (hμ : 0 < μ) :
    supportEnvelope m v μ ≤ ENNReal.ofReal (Real.log (m * min μ 1 / (8 * v))) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hNz2 : v ≠ 0 := hWitness.ne'
  set a := 4 * v / m with hAEq6
  set b := min μ 1 / 2 with hBEq4
  have ha : 0 < a := div_pos (by linarith) hm
  have hb : 0 < b := div_pos (lt_min hμ one_pos) two_pos
  rcases le_or_gt b a with hba | hab
  · have hle : m * min μ 1 ≤ 8 * v := by
      rw [hBEq4, hAEq6, div_le_div_iff₀ two_pos hm] at hba
      linarith
    rw [supportEnvelope_zero_of_cutoff_le hm hμ hle]
    exact zero_le
  · have hBoundByIndicator : ∀ u ∈ Ioo (0 : ℝ) (μ / 2),
        normSqIntegrand m v u ≤ (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u := by
      intro u hu
      have hu0 : 0 < u := hu.1
      by_cases hmem : u ∈ Ioo a b
      · rw [Set.indicator_apply, if_pos hmem]
        unfold normSqIntegrand
        apply ENNReal.ofReal_le_ofReal
        have hB : 0 ≤ max (1 - 2 * u - 4 * v / (m * u)) 0 := le_max_right _ _
        have hB1 : max (1 - 2 * u - 4 * v / (m * u)) 0 ≤ 1 := by
          apply max_le _ zero_le_one
          have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
          linarith
        have hsq : (max (1 - 2 * u - 4 * v / (m * u)) 0) ^ 2 ≤ 1 := by nlinarith
        exact div_le_div_of_nonneg_right hsq hu0.le
      · rw [Set.indicator_apply, if_neg hmem]
        apply le_of_eq
        apply normSqIntegrand_eq_zero_of_nonpos
        simp only [mem_Ioo, not_and_or, not_lt] at hmem
        rcases hmem with h | h
        · have hle : m * u ≤ 4 * v := by
            rw [hAEq6, le_div_iff₀ hm] at h
            linarith
          have : 1 ≤ 4 * v / (m * u) := (one_le_div (mul_pos hm hu0)).mpr hle
          linarith
        · have hu2 : 1 / 2 ≤ u := by
            rcases le_total μ 1 with h1 | h1
            · rw [hBEq4, min_eq_left h1] at h
              linarith [hu.2]
            · rw [hBEq4, min_eq_right h1] at h
              linarith
          have : 0 ≤ 4 * v / (m * u) := div_nonneg (by linarith) (mul_pos hm hu0).le
          linarith
    have hint : IntegrableOn (fun u : ℝ => 1 / u) (Ioo a b) := by
      have hc : ContinuousOn (fun u : ℝ => 1 / u) (Icc a b) :=
        continuousOn_const.div continuousOn_id fun x hx => (ha.trans_le hx.1).ne'
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc supportEnvelope m v μ
        ≤ ∫⁻ u in Ioo 0 (μ / 2), (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u :=
          setLIntegral_mono' measurableSet_Ioo hBoundByIndicator
      _ ≤ ∫⁻ u, (Ioo a b).indicator (fun u => ENNReal.ofReal (1 / u)) u :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ u in Ioo a b, ENNReal.ofReal (1 / u) := lintegral_indicator measurableSet_Ioo _
      _ = ENNReal.ofReal (∫ u in Ioo a b, 1 / u) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact hint
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            exact (one_div_pos.mpr (ha.trans hu.1)).le
      _ = ENNReal.ofReal (Real.log (b / a)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
            integral_one_div_of_pos ha hb]
      _ = ENNReal.ofReal (Real.log (m * min μ 1 / (8 * v))) := by
          congr 2
          rw [hAEq6, hBEq4]
          field_simp
          ring

end ZeroEstimates.RectangleRepresentation
