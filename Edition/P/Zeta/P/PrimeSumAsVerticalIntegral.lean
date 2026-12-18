/- Reading edition
Shows the prime power weighted correlation series sums to a vertical integral. The
correlation transform is evaluated at 2 − (1 / 2 + δ) + it. The pole term and the
logarithmic derivatives from a decomposition are evaluated at 2 + it. The hypotheses are
a share system, a positive length, and a bounded variation supported test function.
-/

module

public import P.Zeta.C.CorrelationFourierInversion
public import P.Zeta.V.VerticalTestTransformIntegrability

@[expose] public section

namespace ZetaTheory.ExplicitFormula

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem hasSum_eq_vertical_integral (D : LogDerivDecomposition sh) (hShareSystem : ZeroEstimates.isShareSystem sh) {T δ : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        frobeniusPowerTerm sh σ (1 / 2 + δ) pj * (shiftedCorrelation T F σ (pj.2 * Real.log pj.1) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, ∑ σ : G, twistedCorrelationTransform T F σ (2 - (1 / 2 + δ) + t * I) *
        (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
          ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) := by
  set c : ℝ := 2 - (1 / 2 + δ) with hc
  have hz : ∀ t : ℝ, (2 : ℂ) - (1 / 2 + δ) + t * I = (c : ℂ) + t * I := fun t => by
    rw [hc]; push_cast; ring
  simp_rw [hz]
  have hFactorProduct : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), frobeniusPowerTerm sh σ (1 / 2 + δ) pj *
      cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) =
        frobeniusPowerTerm sh σ (2 + t * I) pj := by
    intro σ pj t
    unfold frobeniusPowerTerm
    split_ifs with hp
    · have hp0 : (pj.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
      rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      rw [hc]
      push_cast
      ring
    · simp
  have hVerticalIntegrable : ∀ σ, Integrable (fun t : ℝ => twistedCorrelationTransform T F σ (c + t * I)) := fun σ =>
    ZetaTheory.VerticalTestTransform.integrable_test_transform_vertical hT hF σ c
  have hnorm : ∀ (σ : G) (pj : ℕ × ℕ) (t : ℝ), ‖frobeniusPowerTerm sh σ (2 + t * I) pj‖ =
      ‖frobeniusPowerTerm sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := by
    intro σ pj t
    have hNegMulRealPart : ∀ s y : ℝ, (-(((c : ℂ) + s * I) * (y : ℂ))).re = -(c * y) := fun s y => by
      simp [Complex.mul_re]
    rw [← hFactorProduct σ pj t, ← hFactorProduct σ pj 0, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hNegMulRealPart,
      hNegMulRealPart]
  obtain ⟨w, hWeightEq⟩ : ∃ w : G → ℕ × ℕ → ℝ,
      w = fun σ pj => ‖frobeniusPowerTerm sh σ (2 + ((0 : ℝ) : ℂ) * I) pj‖ := ⟨_, rfl⟩
  have hw : ∀ σ, Summable (w σ) := fun σ => by
    rw [hWeightEq]
    exact summable_norm_iff.2 (D.seriesHasSum σ _ (by norm_num)).summable
  have hAEStronglyMeasurable : ∀ (σ : G) (pj : ℕ × ℕ),
      AEStronglyMeasurable (fun t : ℝ => frobeniusPowerTerm sh σ (2 + t * I) pj) volume := by
    intro σ pj
    have e : (fun t : ℝ => frobeniusPowerTerm sh σ (2 + t * I) pj) = fun t : ℝ =>
        frobeniusPowerTerm sh σ (1 / 2 + δ) pj *
          cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ))) :=
      funext fun t => (hFactorProduct σ pj t).symm
    rw [e]
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hTermIntegrable : ∀ (σ : G) (pj : ℕ × ℕ), Integrable (fun t : ℝ =>
      twistedCorrelationTransform T F σ (c + t * I) * frobeniusPowerTerm sh σ (2 + t * I) pj) := by
    intro σ pj
    refine ((hVerticalIntegrable σ).norm.mul_const (w σ pj)).mono'
      ((hVerticalIntegrable σ).aestronglyMeasurable.mul (hAEStronglyMeasurable σ pj)) (Filter.Eventually.of_forall fun t => ?_)
    exact le_of_eq (by rw [norm_mul, hnorm, hWeightEq])
  obtain ⟨summand, hFn⟩ : ∃ summand : ℕ × ℕ → ℝ → ℂ, summand = fun (pj : ℕ × ℕ) (t : ℝ) =>
      ∑ σ, twistedCorrelationTransform T F σ (c + t * I) * frobeniusPowerTerm sh σ (2 + t * I) pj := ⟨_, rfl⟩
  have hIntegrable11 : ∀ pj, Integrable (summand pj) := fun pj => by
    simp only [hFn]
    exact integrable_finset_sum _ fun σ _ => hTermIntegrable σ pj
  have hbound : ∀ pj, ∫ t, ‖summand pj t‖ ≤
      ∑ σ, (∫ t : ℝ, ‖twistedCorrelationTransform T F σ (c + t * I)‖) * w σ pj := by
    intro pj
    calc ∫ t, ‖summand pj t‖ ≤ ∫ t : ℝ, ∑ σ, ‖twistedCorrelationTransform T F σ (c + t * I)‖ * w σ pj := by
          refine integral_mono (hIntegrable11 pj).norm
            (integrable_finset_sum _ fun σ _ => (hVerticalIntegrable σ).norm.mul_const _) fun t => ?_
          simp only [hFn]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => le_of_eq ?_)
          rw [norm_mul, hnorm, hWeightEq]
      _ = ∑ σ, (∫ t : ℝ, ‖twistedCorrelationTransform T F σ (c + t * I)‖) * w σ pj := by
          rw [integral_finset_sum _ fun σ _ => (hVerticalIntegrable σ).norm.mul_const _]
          exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _
  have hsum : Summable fun pj => ∫ t, ‖summand pj t‖ :=
    Summable.of_nonneg_of_le (fun pj => integral_nonneg fun t => norm_nonneg _) hbound
      (summable_sum fun σ _ => (hw σ).mul_left _)
  have hHasSumIntegral := hasSum_integral_of_summable_integral_norm hIntegrable11 hsum
  have hTsumEqSum : ∀ t : ℝ, ∑' pj, summand pj t = ∑ σ, twistedCorrelationTransform T F σ (c + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I))) := fun t => by
    simp only [hFn]
    exact (hasSum_sum fun σ _ => (D.seriesHasSum σ (2 + t * I) (by norm_num)).mul_left
      (twistedCorrelationTransform T F σ (c + t * I))).tsum_eq
  have hSumOverGroup : ∀ pj : ℕ × ℕ, ∑ σ : G, frobeniusPowerTerm sh σ (1 / 2 + δ) pj *
      (shiftedCorrelation T F σ (pj.2 * Real.log pj.1) : ℂ) = 1 / (2 * Real.pi) * ∫ t, summand pj t := by
    intro pj
    simp only [hFn]
    rw [integral_finset_sum _ fun σ _ => hTermIntegrable σ pj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc frobeniusPowerTerm sh σ (1 / 2 + δ) pj * (shiftedCorrelation T F σ (pj.2 * Real.log pj.1) : ℂ) =
          frobeniusPowerTerm sh σ (1 / 2 + δ) pj * (1 / (2 * Real.pi) * ∫ t : ℝ,
            twistedCorrelationTransform T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [correlation_inversion_formula hT hF σ c]
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ, frobeniusPowerTerm sh σ (1 / 2 + δ) pj *
            (twistedCorrelationTransform T F σ (c + t * I) *
              cexp (-(((c : ℂ) + t * I) * ((pj.2 * Real.log pj.1 : ℝ) : ℂ)))) := by
          rw [integral_const_mul]; ring
      _ = 1 / (2 * Real.pi) * ∫ t : ℝ,
            twistedCorrelationTransform T F σ (c + t * I) * frobeniusPowerTerm sh σ (2 + t * I) pj := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          rw [← hFactorProduct σ pj t]
          ring
  have hfin := hHasSumIntegral.mul_left ((1 : ℂ) / (2 * Real.pi))
  convert hfin using 1
  · funext pj
    exact hSumOverGroup pj
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (hTsumEqSum t).symm)

end ZetaTheory.ExplicitFormula
