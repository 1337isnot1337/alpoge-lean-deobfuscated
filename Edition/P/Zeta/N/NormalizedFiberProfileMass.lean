/- Reading edition
Computes the mass of a normalized fiber weight profile multiplied by A as a scaled sum of
the original fiber values.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.G.GridLayerStepIntegrals
public import P.ZeroEstimates.G.GeometricGridRectangleIntegrals

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : ZeroDensityData2 L)

theorem scaled_fiber_weight_mass_eq_sum (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m) (h0 : ∀ V j, 0 ≤ σ V j)
    (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) * totalWeightSum m (E.weight3 (E.fixedSiteProfile σ F)) = ∑ V ∈ E.siteImage, E.bandWidth * ∑ j ∈ Finset.range F, σ V j := by
  classical
  have hind : ∀ j μ, (E.bandSet j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.gradedFamily j, (E.g.schemeTensor t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.bandSet j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.gradedFamily j, μ ∈ E.g.schemeTensor t := by
        simpa [bandSet] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (Set.disjoint_left.1 (ExtendedGridPoint.grid_intervals_disjoint _ ht'.symm) hμt) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [bandSet, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.gradedFamily j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.hFiberCondition
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [gradedFamily, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have hIndicatorDivIntegrable : ∀ j, IntegrableOn (fun μ : ℝ => (E.bandSet j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => ShiftedStep.integrableOn_shell_div E.g t
  have hIndicatorDivIntegral : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.bandSet j).indicator (1 : ℝ → ℝ) μ / μ = E.bandWidth := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => ShiftedStep.integrableOn_shell_div E.g t]
    simp_rw [ShiftedStep.integral_shell_div_eq_eta]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, bandWidth]
  have hWeightedIntegralEq : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.weight3 (E.fixedSiteProfile σ F) τ k μ : ℝ≥0) : ℝ) / μ =
      ∑ j ∈ Finset.range E.index7, (E.fixedSiteProfile σ F τ j k : ℝ) * E.bandWidth := by
    intro τ k
    have h : (fun μ : ℝ => ((E.weight3 (E.fixedSiteProfile σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.index7, (E.fixedSiteProfile σ F τ j k : ℝ) * ((E.bandSet j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      simp only [weight3, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ShiftedStep.coe_indicator_one_nnreal, mul_div_assoc]
    rw [h, integral_finsetSum _ fun j _ => (hIndicatorDivIntegrable j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hIndicatorDivIntegral]
  have hθ : ∀ τ j k, (E.A : ℝ) * (E.fixedSiteProfile σ F τ j k : ℝ) =
      if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k else 0 := by
    intro τ j k
    unfold fixedSiteProfile
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have hPairIntegralEq := h1 (τ, j) k
        rw [hA] at hPairIntegralEq ⊢
        rw [zero_mul]
        linarith [h0 (τ, j) k]
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.index7 →
      E.frobeniusNormalize (E.frobeniusNormalize x) = E.frobeniusNormalize x ∧ (E.frobeniusNormalize x).2 < E.index7 := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.hFiberBound2
    have h1 := Nat.mod_add_div (E.index7 - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.index7 - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have hRemainderDivZero : (E.index7 - 1 - (j' + (E.index7 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.Frame2⁻¹ ^ ((E.index7 - 1 - (j' + (E.index7 - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.Frame2⁻¹ ^ ((E.index7 - 1 - j') / E.m₁) * τ'),
          j' + (E.index7 - 1 - j') / E.m₁ * E.m₁ + (E.index7 - 1 - (j' + (E.index7 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.Frame2⁻¹ ^ ((E.index7 - 1 - j') / E.m₁) * τ', j' + (E.index7 - 1 - j') / E.m₁ * E.m₁)
      rw [hRemainderDivZero, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.index7 - 1 - j') / E.m₁ * E.m₁ < E.index7
      simp only at hj'
      omega
  have hFixedPointFilter : E.siteImage = (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = x) := by
    ext x
    simp only [siteImage, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold totalWeightSum totalWeight5
  simp_rw [hWeightedIntegralEq]
  rw [hFixedPointFilter, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.index7 := Finset.mem_range.1 hj
  by_cases ht : E.frobeniusNormalize (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end ZetaTheory.ZeroDensityData2

end
