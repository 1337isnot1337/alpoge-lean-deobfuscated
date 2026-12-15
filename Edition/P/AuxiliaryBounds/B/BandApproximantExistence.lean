/- Reading edition
Derives band approximant existence from an auxiliary constant hypothesis, then shows
uniform constants yield normalization data for decreasing, band-constant, unit-bounded
profiles under explicit parameter conditions.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
public import P.AuxiliaryBounds.C.ConvexCombinationsOfRationalApproximants
public import P.AuxiliaryBounds.C.ConeStabilityUnderRareDisagreement
public import P.AuxiliaryBounds.R.RationalApproximantToleranceRelaxation
public import P.AuxiliaryBounds.G.GridAdaptedGlueDecomposition
public import P.AuxiliaryBounds.B.BandApproximantVanishingWeights
public import P.AuxiliaryBounds.S.ScaleParameterInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

private theorem bounded_step_glue {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : IsDecreasingProfile n (glue2 j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold glue2; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold glue2; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold glue2
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold glue2; funext μ; simp [show ¬ m < j by omega]

theorem main_of_constant_bound (h : IntervalApproximantExists) : BandApproximantExists := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w sc g hW a q _ ha hg hgBound hq hqSpec
  have hExpLe : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, hScSecond, hnScale⟩ := sc.scale_basic_bounds
  have J : ∀ p : Fin g.K × Fin sc.n, w.RationalApproximantFamily sc.ω q sc.n (glue2 (p.2 + 1) (g.windowBand p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (exists_power_for_grid_cell_glue hC (c₁ + 3) _ (by omega) hExpLe w sc g hW q hq hqSpec p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with hXDef12
  set R₀ := X ^ C with hRZeroEq
  set tPow := sc.T ^ c₁ with hPowerDef
  have hX : tPow * sc.T ^ 3 = X := by rw [hPowerDef, hXDef12, pow_add]
  have hOneLeTPow : 1 ≤ tPow := one_le_pow₀ hOneLeT
  have hX1 : 1 ≤ X := one_le_pow₀ hOneLeT
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨hK, -, hβ, -, hΛ, -, -, -⟩ := hW
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, hThreeIterates, hFrame⟩ := parameter_inequalities hT hX hOneLeTPow hR hOneLeBeta hK0 hK hNNonneg hnScale
  have hTPowExpand : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [hRZeroEq, hXDef12, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have hPowMono : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hOneLeBeta) _
  have hBetaTPowLe : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by omega)) (by positivity)
  have hBetaTPowRefl : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have hKnPlusOneCast : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 hNNonneg)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have hProdLeSixTSqR : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have hXSign : 0 < X := by positivity
  have hLogRatioNonneg : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have hBound : 8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + 2000 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (tPow⁻¹ / 10) ^ 3 ≤ sc.ω.Λ := by
    rw [hKnPlusOneCast]
    refine le_trans (cubic_error_le hT hX hOneLeTPow hR hOneLeBeta hN1 hN2 (by positivity) hProdLeSixTSqR ?_ s2) ?_
    · have : (0 : ℝ) ≤ g.β * sc.T * R₀ := by positivity
      positivity
    · refine le_trans ?_ (le_trans hBetaTPowLe (le_trans hBetaTPowRefl hΛ))
      rw [hTPowExpand]
      have a1 : sc.T ^ 21 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT (by norm_num)
      have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
      have : sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
        calc sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
          _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
      calc g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4 = g.β * (sc.T ^ 21 * R₀ ^ 3 * X ^ 4) := by ring
        _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := Setup2.exists_weighted_sum2 w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => glue2 ((p.2 : ℕ) + 1) (g.windowBand p.1)) cf J (inv_pos.2 hXSign).le
    (fun p _ => bounded_step_glue p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (hgBound _ _)) hR
    (by positivity) (inv_pos.2 hXSign) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl hBound
  have hSumFn : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * glue2 ((p.2 : ℕ) + 1) (g.windowBand p.1) m μ) = a := by
    funext m μ
    rw [hg.eq_sum_glue_of_grid_adapted ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := hSumFn ▸ J₁
  have hXPowFourLe : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ hPowMono
    rw [hTPowExpand]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have hInvTPowEq : (sc.T ^ (4 * c₁ + 4))⁻¹ = (tPow ^ 4 * sc.T ^ 4)⁻¹ := by rw [hPowerDef, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have hQPos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.bounded2 P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul hPPowLeYPow hXPowFourLe (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have hSevenLeP : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.bounded2 P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl hNNonneg) sc.depthBound2
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [hXDef12, ← pow_mul]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ hOneLeT (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨hMain, -⟩ := Setup2.RationalApproximantFamily.of_radius_le w J₂ ha hgBound hτ1 hτ2 hq' hh
  have hk := four_entropy_error_le hT hOneLeTPow
  rw [← hInvTPowEq] at hk
  rw [hKnPlusOneCast] at hMain
  refine Exists.elim (Setup2.RationalApproximantFamily.mono w hMain (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun wit _ => ⟨wit⟩
  · refine le_trans s1 ?_
    rw [hTPowExpand]
    have hTPos4 : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg hTPos4 _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [hTPowExpand]
    have hTPos4 : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.beta_pos.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have hRSqNonneg : 0 ≤ R₀ ^ 2 := by positivity
    have hXSign : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg hTPos4 _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 hRSqNonneg hA) h3 hXSign hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem exists_vanishing_weights_wide (h : BandApproximantExists) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → GridSizeBounds c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.VanishingWeights sc q a) :=
  exists_exponent_vanishing_weights2 h

end ZeroEstimates
