/- Reading edition
Bounds integrals of products of band-constant profiles by a logarithmic indicator.
Profiles bounded by one with pointwise gap δ give an energy inequality, and squared
distance between transfer family outputs is at most the energy difference plus an
explicit error term.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.FamilySumApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem abs_integrand_le_indicator_inv {g : ExtendedGridPoint} {a b : ℕ → ℝ → ℝ≥0} (ht : g.IsBandConstant a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hSecondProfileLeOne : ∀ m μ, b m μ ≤ 1) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    |(a m μ : ℝ) * b m μ / μ| ≤
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ := by
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hI]
    have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
    have hBNonneg : (0 : ℝ) ≤ b m μ := (b m μ).2
    have hALeOne : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    have hb1 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hSecondProfileLeOne m μ
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    have : (a m μ : ℝ) * b m μ ≤ 1 := by nlinarith
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    nlinarith
  · rw [Set.indicator_of_notMem hI, g.eq_zero_off_window ht m hI]
    simp

private theorem integral_indicator_inv_eq (g : ExtendedGridPoint) :
    IntegrableOn ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ =
        g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.betaPos
  have hBetaLeB : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.etaPos; positivity))
  have hon : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
    have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
      continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨(hon.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  calc ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ : ℝ => μ⁻¹) μ
      = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le hBetaLeB, integral_inv_of_pos hβ (lt_of_lt_of_le hβ hBetaLeB)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]

private theorem integrableOn_prod_div {g : ExtendedGridPoint} {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (ht : g.IsBandConstant a) (h1 : ∀ m μ, a m μ ≤ 1) (hSecondProfileLeOne : ∀ m μ, b m μ ≤ 1)
    (m : ℕ) : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hmeas : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ := by
    have := ha m
    have := hb m
    fun_prop
  refine Integrable.mono' (integral_indicator_inv_eq g).1 hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  rw [Real.norm_eq_abs]
  exact abs_integrand_le_indicator_inv ht h1 hSecondProfileLeOne m hμ

private theorem integral_sq_diff_le {g : ExtendedGridPoint} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.IsBandConstant a) (ht' : g.IsBandConstant a') (h1 : ∀ m μ, a m μ ≤ 1)
    (hSecondProfileLeOne : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) (m : ℕ) :
    (∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
        2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ ≤ g.K * g.η * δ ^ 2 := by
  set u := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹ with hu
  have hSelfProductA := integrableOn_prod_div ha ha ht h1 h1 m
  have hSelfProductAPrime := integrableOn_prod_div ha' ha' ht' hSecondProfileLeOne hSecondProfileLeOne m
  have hMixedProduct := integrableOn_prod_div ha ha' ht h1 hSecondProfileLeOne m
  obtain ⟨hIndicatorIntegrable, hIndicatorIntegralEq⟩ := integral_indicator_inv_eq g
  have hIntegrableSum : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ) (Set.Ioi 0) :=
    hSelfProductA.add hSelfProductAPrime
  rw [← integral_add hSelfProductA hSelfProductAPrime, ← integral_const_mul, ← integral_sub hIntegrableSum (hMixedProduct.const_mul 2)]
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ),
      (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) ≤ δ ^ 2 * u μ := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have heq : (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) =
        ((a m μ : ℝ) - a' m μ) ^ 2 / μ := by
      field_simp
      ring
    rw [heq]
    by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [hu, Set.indicator_of_mem hI, ← div_eq_mul_inv]
      have hd := hδ m μ
      have hsq : ((a m μ : ℝ) - a' m μ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      exact div_le_div_of_nonneg_right hsq hμ0.le
    · rw [hu, Set.indicator_of_notMem hI, g.eq_zero_off_window ht m hI,
        g.eq_zero_off_window ht' m hI]
      simp
  calc ∫ μ in Set.Ioi (0 : ℝ),
        ((a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * u μ :=
        setIntegral_mono_on (hIntegrableSum.sub (hMixedProduct.const_mul 2)) (hIndicatorIntegrable.const_mul _) measurableSet_Ioi hbound
    _ = g.K * g.η * δ ^ 2 := by
        rw [integral_const_mul, hIndicatorIntegralEq]
        ring

theorem energy_sq_diff_le {g : ExtendedGridPoint} {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.IsBandConstant a) (ht' : g.IsBandConstant a') (h1 : ∀ m μ, a m μ ≤ 1)
    (hSecondProfileLeOne : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    crossEnergy n a a + crossEnergy n a' a' - 2 * crossEnergy n a a' ≤ n * g.K * g.η * δ ^ 2 := by
  unfold crossEnergy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc ∑ m ∈ Finset.range n, ((∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) +
          (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
          2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ)
      ≤ ∑ _m ∈ Finset.range n, (g.K * g.η * δ ^ 2 : ℝ) :=
        Finset.sum_le_sum fun m _ => integral_sq_diff_le ha ha' ht ht' h1 hSecondProfileLeOne hδ m
    _ = n * g.K * g.η * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem dist_sq_le_energy_diff (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    (J' : w.VanishingWeights sc q a') {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    dist (J.Y X) (J'.Y X) ^ 2 ≤
      crossEnergy sc.n a a + crossEnergy sc.n a' a' - 2 * crossEnergy sc.n a a' + 400 * sc.e * sc.T := by
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner]
  have h1 := abs_le.1 (J.normSq_sub_crossEnergy_le w hX)
  have h2 := abs_le.1 (J'.normSq_sub_crossEnergy_le w hX)
  have h3 := abs_le.1 (J.abs_inner_sub_le_norm_mul_dist w J' hX)
  have he := sc.tPowInvPos
  have hT := sc.hundred_le_T
  nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end ZetaTheory.FamilySumApprox

end
