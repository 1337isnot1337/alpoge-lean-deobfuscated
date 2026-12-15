/- Reading edition
Proves elementary logarithm and product inequalities for large T, finds a cap threshold
constant giving sphere cap estimates for prime stage contexts, and combines these with
band component data to derive the truncated rectangle estimate.
-/

module
public import P.AuxiliaryBounds.P.PrimeStageContextExistence
public import P.AuxiliaryBounds.T.TrivialTwistSphereCapBound
public import P.AuxiliaryBounds.S.SphereCapLayerIndexing
public import P.AuxiliaryBounds.C.CopyIndexEmbeddings
public import P.AuxiliaryBounds.C.ComponentEstimateClosure
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_ratio_bound2 {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * Real.log (β * T ^ 61) ≤ 200 * Real.log (β * T) := by
  have hTPos4 : 0 < T := by linarith
  have hBetaPos5 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hLogTPowLeLogBeta : 39 * Real.log T ≤ Real.log β := by
    have := Real.log_le_log (by positivity) hβ
    rwa [Real.log_pow] at this
  rw [Real.log_mul hBetaPos5.ne' (by positivity), Real.log_mul hBetaPos5.ne' hTPos4.ne', Real.log_pow]
  push_cast
  linarith

theorem small_product_le {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (hCardNe2 : 0 ≤ k) (hk : k ≤ T) (hnNonneg : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have hTPos4 : 0 < T := by linarith
  have hKNLeTT : k * n ≤ T * T := mul_le_mul hk hn hnNonneg hTPos4.le
  have h1 : k * (n * (β * (T ^ 50)⁻¹)) ≤ T * T * (β * (T ^ 50)⁻¹) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKNLeTT (by positivity)
  refine h1.trans ?_
  have hTwoLeTPowFortySeven : 2 ≤ T ^ 47 := by
    have : (100 : ℝ) ≤ T ^ 47 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  rw [div_eq_mul_inv, show T * T * (β * (T ^ 50)⁻¹) = β * (T * T * (T ^ 50)⁻¹) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [show T ^ 50 = T * T * (T * T ^ 47) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact inv_anti₀ (by positivity) (by nlinarith)

open Classical in
theorem exists_cap_threshold_bound (hH : BandApproximantExists L) : ∃ cMin2 : ℕ, 10 ≤ cMin2 ∧ ∀ c₂ : ℕ, cMin2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero; ∀ p (hp : p ∈ Ps),
      capPairingValue w J X V U.lv.basePoint6 s p ≤ capErrorBudget sc g iA Θ s p := by
  obtain ⟨a₁, ha₁, h₁⟩ := trivial_twist_cap_bound hH
  obtain ⟨a₂, -, h₂⟩ := sphere_cap_threshold_of_layer_bounds hH
  obtain ⟨a₃, -, h₃⟩ := sphere_cap_threshold_of_separation hH
  refine ⟨max a₁ (max a₂ a₃), ha₁.trans (le_max_left _ _), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ ((le_max_left _ _).trans hc₂) cF hcF
  obtain ⟨b₂, hb₂⟩ := h₂ c₂ (((le_max_left _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  obtain ⟨b₃, hBThreeSpec⟩ := h₃ c₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  refine ⟨max 39 (max b₁ (max b₂ b₃)), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp U
  have hThirtyNineLeC : 39 ≤ c := (le_max_left _ _).trans hc
  have hBOneLeC : b₁ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hBTwoLeC : b₂ ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have hBThreeLeC : b₃ ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  by_cases hσ : σ = 1
  · exact hb₁ c hBOneLeC w sc g σ κ iA tA S q J Θ X V Ps s hyp hσ U
  intro p hp
  have e1 := Effective2.prime_component_bound hyp U p hp
  have e2 := hb₂ c hBTwoLeC w sc g σ κ iA tA S q J Θ X V Ps s hyp hσ U p hp
  have hAppliedEstimate := hBThreeSpec c hBThreeLeC w sc g σ κ iA tA S q J Θ X V Ps s hyp hσ U p hp
  have hT := sc.hundred_le_T
  have hTPowCLeBeta : sc.T ^ c ≤ g.β := hyp.hGood14.1.2.2.2.1
  have hTPowThirtyNineLeBeta : sc.T ^ 39 ≤ g.β := le_trans (pow_le_pow_right₀ (by linarith) hThirtyNineLeC) hTPowCLeBeta
  have hBetaPos5 : 0 ≤ g.β := g.beta_pos.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have hBetaEstimate := log_ratio_bound2 hT hTPowThirtyNineLeBeta
  have hnNonneg : (0 : ℝ) ≤ sc.n := by positivity
  have hCardEstimate := small_product_le hT hBetaPos5 (by positivity) hyp.card hnNonneg sc.n_le_T2
  have hD : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * gridValue g (iA α) / (underlyingPrime p : ℝ)) +
      g.β * (sc.T ^ 50)⁻¹) ≤
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) +
        g.β / (2 * sc.T) := by
    have hsplit : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * gridValue g (iA α) / (underlyingPrime p : ℝ)) +
        g.β * (sc.T ^ 50)⁻¹) = ∑ α, (16 * 5 * Real.log (g.β * sc.T ^ 61)) *
          (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
        (Fintype.card κ : ℝ) * (sc.n * (g.β * (sc.T ^ 50)⁻¹)) := by
      rw [← smul_eq_mul (Fintype.card κ : ℝ), ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [gridValue, underlyingPrime]
      ring
    rw [hsplit]
    refine add_le_add (Finset.sum_le_sum fun α _ => ?_) hCardEstimate
    rw [show 200 * (sc.n : ℝ) * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) =
      (200 * Real.log (g.β * sc.T)) * (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right hBetaEstimate (by positivity)
  have hR : capErrorBudget sc g iA Θ s p = ∑ α, s α p * (Real.log (underlyingPrime p : ℝ) + 3 * g.η) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) + g.β / sc.T := by
    simp only [capErrorBudget, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [underlyingPrime]
    ring
  have hTPos4 : 0 < sc.T := by linarith
  have hq : g.β / (4 * sc.T) + g.β / (2 * sc.T) ≤ g.β / sc.T := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hTPos4]
    nlinarith [mul_pos hTPos4 hTPos4]
  rw [hR]
  linarith

theorem cap_estimates_of_band_approximant (hH : BandApproximantExists L) : TruncatedRectangleEstimate L := by
  obtain ⟨c₂, hc₂, hcap⟩ := exists_cap_threshold_bound hH
  obtain ⟨cF, hcF, hCFSpec⟩ := exists_component_data_of_band hH c₂ hc₂
  obtain ⟨c₁, hc₁⟩ := hcap c₂ le_rfl cF hcF
  obtain ⟨c₃, hc₃⟩ := hCFSpec cF le_rfl
  refine ⟨max c₁ c₃, ?_⟩
  intro w sc g hApply hImage σ κ _ _ hcard iA tA hIndices S hNormMul hDepthOne hbelow q _ hValid J Θ _ _ _ hThetaAux X V hunif Ps
    hprimes s hCoverAux7
  have hyp : SphereCapInput w (max c₁ c₃) sc g σ iA tA S q X V Ps s :=
    ⟨hApply, hImage, hcard, hIndices, hNormMul, hDepthOne, hbelow, hValid, hThetaAux, hunif, hprimes, hCoverAux7⟩
  obtain ⟨U⟩ := hc₃ (max c₁ c₃) (le_max_right _ _) w sc g σ κ iA tA S q J Θ X V Ps s hyp
  have htop := hc₁ (max c₁ c₃) (le_max_left _ _) w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  exact ⟨U.lv.targetType, U.lv.instFintype7, U.lv.instDecidableEq7, U.lv.Z, U.lv.basePoint6, U.lv.exists_uniform_multiplier_of_lifts, U.lv.outputNode, U.lv.fix, U.lv.norm_le_of_boundedBy, U.lv.approx,
    fun p hp => htop p hp⟩

end ZeroEstimates.Field.Quantitative2.LowerBound
