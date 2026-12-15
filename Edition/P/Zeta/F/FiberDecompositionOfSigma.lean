/- Reading edition
Reindexes the weighted pair sum Σ by fibers and prefix sums, then incorporates this
identity into a lower bound for the total adjusted profile sum.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : ZeroDensityData2 L)

namespace SigmaFiberDecomposition

open Classical

theorem fiber_endpoint_bounds {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) : V.2 < E.index7 ∧ E.index7 ≤ V.2 + E.m₁ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV
  have hx2 : x.2 < E.index7 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have hm := E.hFiberBound2
  have h1 := Nat.div_add_mod' (E.index7 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.index7 - 1 - x.2) (show E.m₁ > 0 by omega)
  simp only [frobeniusNormalize]
  omega

theorem step_mul_le_endpoint {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.chainLength3 V) : k * E.m₁ ≤ V.2 := by
  have h : k ≤ V.2 / E.m₁ := by unfold chainLength3 at hk; omega
  exact (Nat.mul_le_mul h le_rfl).trans (Nat.div_mul_le_self _ _)

theorem fiber_step_quotient_eq {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) {k : ℕ} (hk : k < E.chainLength3 V) :
    (E.index7 - 1 - (V.2 - k * E.m₁)) / E.m₁ = k := by
  obtain ⟨h1, h2⟩ := fiber_endpoint_bounds E hV
  have h3 := step_mul_le_endpoint E hk
  have hm := E.hFiberBound2
  have e : E.index7 - 1 - (V.2 - k * E.m₁) = (E.index7 - 1 - V.2) + k * E.m₁ := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem fiber_of_step_eq {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) {k : ℕ} (hk : k < E.chainLength3 V) :
    E.frobeniusNormalize (E.shiftSite V k) = V := by
  have h3 := step_mul_le_endpoint E hk
  have hq := fiber_step_quotient_eq E hV hk
  show (E.Frame2⁻¹ ^ ((E.index7 - 1 - (V.2 - k * E.m₁)) / E.m₁) * (E.Frame2 ^ k * V.1),
      V.2 - k * E.m₁ + (E.index7 - 1 - (V.2 - k * E.m₁)) / E.m₁ * E.m₁) = V
  rw [hq]
  refine Prod.ext ?_ ?_
  · simp only [inv_pow, inv_mul_cancel_left]
  · exact Nat.sub_add_cancel h3

theorem prefix_sum_le_fiber_size {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) (f : DepthProfile L) :
    Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V) ≤ E.classMass f V := by
  have hm := E.hFiberBound2
  have hT := fiber_endpoint_bounds E hV
  have e1 : Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V) =
      ∑ k ∈ Finset.range (E.chainLength3 V), f (E.shiftSite V k).1 (E.shiftSite V k).2 := by
    unfold Local2.LocalFiltration2.prefixSum2
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold chainDepth
    exact if_pos (Finset.mem_range.mp hk)
  have hinj : ∀ a ∈ Finset.range (E.chainLength3 V), ∀ b ∈ Finset.range (E.chainLength3 V),
      E.shiftSite V a = E.shiftSite V b → a = b := by
    intro a ha b hb hab
    have ha' := step_mul_le_endpoint E (Finset.mem_range.mp ha)
    have hb' := step_mul_le_endpoint E (Finset.mem_range.mp hb)
    have h2 : V.2 - a * E.m₁ = V.2 - b * E.m₁ := congrArg Prod.snd hab
    have h4 : a * E.m₁ = b * E.m₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right (show 0 < E.m₁ by omega) h4
  rw [e1]
  calc ∑ k ∈ Finset.range (E.chainLength3 V), f (E.shiftSite V k).1 (E.shiftSite V k).2
      = ∑ x ∈ (Finset.range (E.chainLength3 V)).image (E.shiftSite V), f x.1 x.2 := (Finset.sum_image (f := fun x => f x.1 x.2) hinj).symm
    _ ≤ E.classMass f V := by
      unfold classMass
      apply Finset.sum_le_sum_of_subset
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      have h1 := step_mul_le_endpoint E hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩,
        fiber_of_step_eq E hV hk'⟩
      show V.2 - k * E.m₁ < E.index7
      omega

def sigmaIndices : Finset ((L ≃ₐ[ℚ] L) × ℕ × ℕ) :=
  (Finset.univ ×ˢ (Finset.range E.index7 ×ˢ Finset.Icc 1 E.index7)).filter (fun x => x.2.1 + x.2.2 * E.m₁ < E.index7)

def sigmaSummand (f : DepthProfile L) (x : (L ≃ₐ[ℚ] L) × ℕ × ℕ) : ℝ :=
  E.bandScale x.2.1 * (f (E.Frame2 ^ x.2.2 * x.1) x.2.1 : ℝ) * f x.1 (x.2.1 + x.2.2 * E.m₁)

theorem sigma_eq_scaled_sum (f : DepthProfile L) : E.weightedShiftCorrelation f = E.bandWidth * ∑ x ∈ sigmaIndices E, sigmaSummand E f x := by
  unfold weightedShiftCorrelation sigmaIndices sigmaSummand
  simp only [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem sigma_index_fiber_mem : ∀ x ∈ sigmaIndices E, E.frobeniusNormalize (x.1, x.2.1 + x.2.2 * E.m₁) ∈ E.siteImage := by
  intro x hx
  simp only [sigmaIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and] at hx
  exact Finset.mem_image.mpr ⟨(x.1, x.2.1 + x.2.2 * E.m₁),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hx.2⟩, rfl⟩

theorem fiber_prefix_sum_eq_sigma_sum {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) (f : DepthProfile L) :
    ∑ k ∈ Finset.range (E.chainLength3 V),
        (E.chainDepth f V k : ℝ) * E.chainScale f V k * (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) k : ℝ) =
      ∑ x ∈ (sigmaIndices E).filter (fun x => E.frobeniusNormalize (x.1, x.2.1 + x.2.2 * E.m₁) = V), sigmaSummand E f x := by
  have hm := E.hFiberBound2
  have hT := fiber_endpoint_bounds E hV
  have step : ∀ k ∈ Finset.range (E.chainLength3 V),
      (E.chainDepth f V k : ℝ) * E.chainScale f V k * (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) k : ℝ) =
        ∑ k' ∈ Finset.range k, (E.chainDepth f V k : ℝ) * E.bandScale (V.2 - k * E.m₁) * E.chainDepth f V k' := by
    intro k _
    simp only [Local2.LocalFiltration2.prefixSum2, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    by_cases hz : E.chainDepth f V k' = 0
    · simp [hz]
    · have hEvalSubEq : E.chainScale f V k = E.bandScale (V.2 - k * E.m₁) := by
        unfold chainScale
        exact if_neg fun h => hz (h k' (Finset.mem_range.mp hk'))
      rw [hEvalSubEq]
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : (_ : ℕ) × ℕ => (E.Frame2 ^ p.2 * V.1, V.2 - p.1 * E.m₁, p.1 - p.2))
    (fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => (⟨(E.index7 - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁ + x.2.2,
      (E.index7 - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := step_mul_le_endpoint E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have h3 : k * 1 ≤ k * E.m₁ := Nat.mul_le_mul le_rfl hm
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have ht := fiber_of_step_eq E hV (show k' < E.chainLength3 V by omega)
    unfold shiftSite at ht
    rw [← hs] at ht
    simp only [sigmaIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and]
    exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ht⟩
  · rintro ⟨τ, j, d⟩ hx
    simp only [sigmaIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, hIndexLower2, hIndexUpper⟩, hc⟩, rfl⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_range, chainLength3, frobeniusNormalize]
    generalize (E.index7 - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : j + d * E.m₁ + q * E.m₁ = j + (d + q) * E.m₁ := by ring
    rw [e, Nat.add_mul_div_right _ _ (by omega)]
    generalize j / E.m₁ = r
    omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := step_mul_le_endpoint E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hn := fiber_step_quotient_eq E hV (show k' < E.chainLength3 V by omega)
    have e : k' + (k - k') = k := by omega
    dsimp only
    rw [hs, hn, e]
  · rintro ⟨τ, j, d⟩ hx
    simp only [sigmaIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, hIndexLower2, hIndexUpper⟩, hc⟩, rfl⟩ := hx
    simp only [frobeniusNormalize]
    generalize (E.index7 - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : (q + d) * E.m₁ = q * E.m₁ + d * E.m₁ := add_mul _ _ _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [inv_pow, mul_inv_cancel_left]
    · dsimp only
      rw [e]
      omega
    · dsimp only
      omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := step_mul_le_endpoint E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hF : E.Frame2 ^ (k - k') * (E.Frame2 ^ k' * V.1) = E.Frame2 ^ k * V.1 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk'.le]
    have hEvalAtK : E.chainDepth f V k = f (E.Frame2 ^ k * V.1) (V.2 - k * E.m₁) := by
      unfold chainDepth
      exact if_pos hk
    have hEvalAtKPrime : E.chainDepth f V k' = f (E.Frame2 ^ k' * V.1) (V.2 - k' * E.m₁) := by
      unfold chainDepth
      exact if_pos (by omega)
    simp only [sigmaSummand, hs, hF, hEvalAtK, hEvalAtKPrime]
    ring

end SigmaFiberDecomposition

open Classical in
theorem scaled_fiber_prefix_sum_eq_sigma (f : DepthProfile L) :
    E.bandWidth * ∑ V ∈ E.siteImage, ∑ k ∈ Finset.range (E.chainLength3 V),
      (E.chainDepth f V k : ℝ) * E.chainScale f V k * (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) k : ℝ) = E.weightedShiftCorrelation f := by
  rw [SigmaFiberDecomposition.sigma_eq_scaled_sum E f, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => E.frobeniusNormalize (x.1, x.2.1 + x.2.2 * E.m₁)) (SigmaFiberDecomposition.sigma_index_fiber_mem E)]
  congr 1
  exact Finset.sum_congr rfl fun V hV => SigmaFiberDecomposition.fiber_prefix_sum_eq_sigma_sum E hV f

theorem adjusted_profile_sum_lower_bound (f : DepthProfile L) {F : ℕ} (hF : ∀ V, E.classMass f V ≤ F) :
    E.bandWidth * ∑ V ∈ E.siteImage, ∑ j ∈ Finset.range F, E.chainProfile f V j + E.weightedShiftCorrelation f -
        E.bandWidth * (E.g.β / E.sc.T * ∑ V ∈ E.siteImage, (E.classMass f V : ℝ)) ≤
      E.bandWidth * ∑ V ∈ E.siteImage, ∑ k ∈ Finset.range (E.chainLength3 V), ∑ j ∈ Finset.range (E.chainDepth f V k),
        E.chainProfileStep f V k j := by
  have hβ := E.g.betaPos
  have hP : (0 : ℝ) < (E.P : ℝ) := by
    have h5 : 5 ≤ E.P := E.primeBound
    exact_mod_cast (show 0 < E.P by omega)
  have ht : 0 < E.g.β / E.sc.T := div_pos hβ (by linarith [E.sc.hundred_le_T])
  have hScaleNonneg : 0 ≤ E.bandWidth := by
    unfold bandWidth
    have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
    exact mul_nonneg (by linarith) E.g.etaPos.le
  have hμ : ∀ V k, 0 ≤ E.chainScale f V k := by
    intro V k
    have hl : 0 < E.bandScale (E.shiftSite V k).2 := mul_pos hβ (Real.exp_pos _)
    unfold chainScale
    split_ifs
    · exact div_nonneg hl.le hP.le
    · exact hl.le
  have key : ∀ V ∈ E.siteImage,
      ∑ j ∈ Finset.range F, E.chainProfile f V j +
          ∑ k ∈ Finset.range (E.chainLength3 V),
            (E.chainDepth f V k : ℝ) * E.chainScale f V k * (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) k : ℝ) -
          E.g.β / E.sc.T * (E.classMass f V : ℝ) ≤
        ∑ k ∈ Finset.range (E.chainLength3 V), ∑ j ∈ Finset.range (E.chainDepth f V k), E.chainProfileStep f V k j := by
    intro V hV
    simp only [chainProfile, chainProfileStep]
    have hMuNonneg : ∀ i < E.chainLength3 V, 0 ≤ E.chainScale f V i := fun i _ => hμ V i
    have hSumEstimate := Local2.LocalFiltration2.sum_tangent_sub_sum_sigma (h := E.chainLength3 V) (f := E.chainDepth f V) (μ := E.chainScale f V) hMuNonneg
    have hInnerSumLe : ∀ k ∈ Finset.range (E.chainLength3 V),
        ∑ j ∈ Finset.range (E.chainDepth f V k),
            Local2.LocalFiltration2.positiveRemainder (E.chainLength3 V) (E.chainDepth f V) (E.chainScale f V) k j -
          (E.chainDepth f V k : ℝ) * (E.g.β / E.sc.T) ≤
        ∑ j ∈ Finset.range (E.chainDepth f V k),
          Local2.LocalFiltration2.droppedTangent (E.chainLength3 V) (E.chainDepth f V) (E.chainScale f V) (E.g.β / E.sc.T) k j :=
      fun k _ => Local2.LocalFiltration2.sum_tangent_sub_le_sum_droppedTangent ht (hμ V k)
    have hTotalSumLe := Finset.sum_le_sum hInnerSumLe
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hTotalSumLe
    have hc : (∑ k ∈ Finset.range (E.chainLength3 V), (E.chainDepth f V k : ℝ)) =
        (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V) : ℝ) := by
      simp [Local2.LocalFiltration2.prefixSum2]
    rw [hc] at hTotalSumLe
    have hcs : (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V) : ℝ) ≤ E.classMass f V := by
      exact_mod_cast SigmaFiberDecomposition.prefix_sum_le_fiber_size E hV f
    have hct := mul_le_mul_of_nonneg_left hcs ht.le
    have hσ : ∑ j ∈ Finset.range F, Local2.LocalFiltration2.sigma2 (E.chainLength3 V) (E.chainDepth f V) (E.chainScale f V) j ≤
        ∑ j ∈ Finset.range (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V)),
          Local2.LocalFiltration2.sigma2 (E.chainLength3 V) (E.chainDepth f V) (E.chainScale f V) j := by
      rcases le_total F (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V)) with hle | hle
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun j _ _ => Local2.LocalFiltration2.sigma_nonneg hMuNonneg j
      · have e := Finset.sum_range_add_sum_Ico
          (fun j => Local2.LocalFiltration2.sigma2 (E.chainLength3 V) (E.chainDepth f V) (E.chainScale f V) j) hle
        have hz : ∑ j ∈ Finset.Ico (Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V)) F,
            Local2.LocalFiltration2.sigma2 (E.chainLength3 V) (E.chainDepth f V) (E.chainScale f V) j = 0 :=
          Finset.sum_eq_zero fun j hj => Local2.LocalFiltration2.sigma_eq_zero_of_ge (Finset.mem_Ico.mp hj).1
        linarith
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← scaled_fiber_prefix_sum_eq_sigma E f, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hsum hScaleNonneg

end ZetaTheory.ZeroDensityData2

end
