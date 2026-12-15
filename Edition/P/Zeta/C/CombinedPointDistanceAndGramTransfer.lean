/- Reading edition
Combines prime reduction estimates and metric error bounds to transfer distance and Gram
inequalities from cone sums to good combined points with scaled partitions.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
import P.Zeta.L.LocalAdditionEstimates
import P.ZeroEstimates.P.PathApproximationBoundsAndReduction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

private theorem polarization_perturbation_bound {a a' b b' D baseDist Dc α γ M : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hCoeffNonneg2 : 0 ≤ baseDist) (hCont8 : 0 ≤ Dc) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hab : |a - b| ≤ α) (hab' : |a' - b'| ≤ α)
    (h1 : baseDist ≤ D) (h2 : D ≤ baseDist + γ) (h3 : |baseDist - Dc| ≤ 2 * α) (hM : a ≤ M) (hM' : a' ≤ M) (hDistLe27 : baseDist ≤ a + a') :
    |(a ^ 2 + a' ^ 2 - D ^ 2) / 2 - (b ^ 2 + b' ^ 2 - Dc ^ 2) / 2| ≤ (α + γ) * (10 * M + 10 * α + 10 * γ) := by
  obtain ⟨hABLower, hABUpper⟩ := abs_le.mp hab
  obtain ⟨hDiffPrimeLower, hDiffPrimeUpper⟩ := abs_le.mp hab'
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  have hMNonneg : 0 ≤ M := le_trans ha hM
  have e1 : |a ^ 2 - b ^ 2| ≤ α * (2 * M + α) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    exact mul_le_mul hab (by linarith) (by linarith) hα
  have e2 : |a' ^ 2 - b' ^ 2| ≤ α * (2 * M + α) := by
    rw [show a' ^ 2 - b' ^ 2 = (a' - b') * (a' + b') by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a' + b')]
    exact mul_le_mul hab' (by linarith) (by linarith) hα
  have hDistSqDiffBound : |D ^ 2 - Dc ^ 2| ≤ (2 * α + γ) * (4 * M + 2 * α + γ) := by
    rw [show D ^ 2 - Dc ^ 2 = (D - Dc) * (D + Dc) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ D + Dc)]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨hFirstSqDiffLower, hFirstSqDiffUpper⟩ := abs_le.mp e1
  obtain ⟨hSecondSqDiffLower, hSecondSqDiffUpper⟩ := abs_le.mp e2
  obtain ⟨hDistSqDiffLower, hDistSqDiffUpper⟩ := abs_le.mp hDistSqDiffBound
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hα hMNonneg, mul_nonneg hα hα, mul_nonneg hα hγ, mul_nonneg hγ hMNonneg,
    mul_nonneg hγ hγ]

private theorem scaled_partition_approx_and_norm (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (sd : InfiniteDepthScaling) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hH : H Z ≤ sd.T ^ 2) {s : ℝ≥0} (hs : s ≤ 1) :
    (s • partitionValue w.W Z).mean2 = 0 ∧
      w.PathApproximation (s • partitionValue w.W Z) (10 * (sd.T / sd.e)) (w.supportedSet * (sd.T + 1)) (sd.e * sd.T) ∧
      norm2 (s • partitionValue w.W Z) ≤ sd.T := by
  have he := sd.tPowInvPos
  have hT : 100 ≤ sd.T := sd.hundred_le_T
  have hETLeOne : sd.e ≤ 1 / sd.T := sd.power_bound
  have hEScaleLeOne : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hETLeOne; linarith
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hA := ZeroEstimates.Field.Quantitative2.pathApprox_partitionElement w hDataZ (N := sd.T) (e := sd.e * sd.T) (by linarith) (mul_pos he (by linarith)) hEScaleLeOne hH
  have hR : 10 * sd.T ^ 2 / (sd.e * sd.T) = 10 * (sd.T / sd.e) := by
    have he0 : sd.e ≠ 0 := he.ne'
    have hTNeZero : sd.T ≠ 0 := by linarith
    field_simp
  rw [hR] at hA
  have hExpNonneg3 : 0 ≤ w.supportedSet := le_trans (Nat.cast_nonneg _) w.card_index_le_scale
  have hsA := ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.smul w hA s
  have hF0 : (partitionValue w.W Z).mean2 = 0 := (w.W.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hn : norm2 (partitionValue w.W Z) ≤ sd.T := by
    have h2 := normFromZero_partitionElement_sq (W := w.W) hDataZ
    have h0 := normOf_nonneg (partitionValue w.W Z)
    nlinarith
  refine ⟨by rw [Filtration2.degree_smul, hF0, mul_zero], ?_, ?_⟩
  · refine ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono w hsA ?_ ?_ ?_
    · exact mul_le_of_le_one_left (by have := div_pos (by linarith : (0 : ℝ) < sd.T) he; linarith) hs'
    · exact mul_le_of_le_one_left (mul_nonneg hExpNonneg3 (by linarith)) hs'
    · exact mul_le_of_le_one_left (mul_nonneg he.le (by linarith)) hs'
  · rw [normOf_smul]
    calc (s : ℝ) * norm2 (partitionValue w.W Z) ≤ 1 * sd.T := mul_le_mul hs' hn (normOf_nonneg _) (by norm_num)
      _ = sd.T := one_mul _

private theorem gram_transfer_error_le {e T N : ℝ} (he : 0 < e) (hT : 100 ≤ T) (hEScaleLeOne : e * T ≤ 1) (hNPos7 : 0 ≤ N) :
    (4 * e + 2 * (e * T) + (5 * e + 4 * (e * T))) *
      (10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T))) ≤ e * T ^ 3 * (N + 1) := by
  have heTNonneg2 : 0 ≤ e * T := mul_nonneg he.le (by linarith)
  have hαγ : 4 * e + 2 * (e * T) + (5 * e + 4 * (e * T)) ≤ 7 * (e * T) := by
    have : 9 * e ≤ e * T := by nlinarith
    linarith
  have he1 : 100 * e ≤ 1 := by nlinarith
  have hNLeTMulN : N ≤ T * N := by nlinarith
  have hTNNonneg : 0 ≤ T * N := mul_nonneg (by linarith) hNPos7
  have hM : 10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T)) ≤ 11 * T * (N + 1) := by
    have : 11 * T * (N + 1) = 11 * (T * N) + 11 * T := by ring
    rw [this]
    linarith
  have hq : 0 ≤ e * T ^ 2 * (N + 1) := mul_nonneg (mul_nonneg he.le (sq_nonneg _)) (by linarith)
  calc _ ≤ 7 * (e * T) * (11 * T * (N + 1)) := mul_le_mul hαγ hM (by linarith) (by linarith)
    _ = 77 * (e * T ^ 2 * (N + 1)) := by ring
    _ ≤ T * (e * T ^ 2 * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) hq
    _ = e * T ^ 3 * (N + 1) := by ring

private theorem dist_le_five_step_sum {X : Type} [PseudoMetricSpace X] (p₁ p₂ p₃ p₄ p₅ p₆ : X) :
    dist p₁ p₆ ≤ dist p₁ p₂ + dist p₂ p₃ + dist p₃ p₄ + dist p₄ p₅ + dist p₅ p₆ := by
  have h1 := dist_triangle4 p₁ p₂ p₃ p₄
  have h2 := dist_triangle4 p₁ p₄ p₅ p₆
  linarith

private theorem combined_reduction_dist_bounds {sd : InfiniteDepthScaling} (hc : w.supportedSet ≤ sd.T) (hBounds2 : w.Support2 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → SampleDomain → 𝓞 L} {V' : ν' → SampleDomain → 𝓞 L} {x x' : w.W.M.F} (hx : w.IsGoodCombinedPoint sd a V x)
    (hx' : w.IsGoodCombinedPoint sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : SampleDomain → Δ} {Z' : SampleDomain → Δ'}
    (hDataZ : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (hHZPrime : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) :
    ∃ P ∈ sd.ω.S,
      (∀ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sd.n), w.conjugatesNearResidues P sd.n sd.τ E V →
        dist (w.reduce2 P x) (coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ≤ sd.e) ∧
      (∀ E' : ν' × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sd.n), w.conjugatesNearResidues P sd.n sd.τ E' V' →
        dist (w.reduce2 P x') (coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ≤ sd.e) ∧
      dist (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) (w.reduce2 P x ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z')) (w.reduce2 P x' ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (x ⊞₂ s • partitionValue w.W Z) (x' ⊞₂ s' • partitionValue w.W Z') ≤
        dist (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z')) + 5 * sd.e + 4 * (sd.e * sd.T) := by
  obtain ⟨-, hxA, hXBound⟩ := hx
  obtain ⟨-, hXPrimeA, hXPrimeBound⟩ := hx'
  obtain ⟨hF, hfA, -⟩ := scaled_partition_approx_and_norm w sd hDataZ hH hs
  obtain ⟨hFPrime, hFPrimeA, -⟩ := scaled_partition_approx_and_norm w sd hZ' hHZPrime hs'
  have he := sd.tPowInvPos
  have hT : 100 ≤ sd.T := sd.hundred_le_T
  have hTLeG : sd.T ≤ sd.G := sd.threshold_le_half
  have hETLeOne : sd.e ≤ 1 / sd.T := sd.power_bound
  have hEScaleLeOne : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hETLeOne; linarith
  have hExpNonneg3 : 0 ≤ w.supportedSet := le_trans (Nat.cast_nonneg _) w.card_index_le_scale
  have hR1 : 1 ≤ 10 * (sd.T / sd.e) := by
    have : 1 ≤ sd.T / sd.e := by rw [le_div_iff₀ he]; nlinarith
    linarith
  have hTenTDivELeTenGDivE : 10 * (sd.T / sd.e) ≤ 10 * (sd.G / sd.e) := by
    have := (div_le_div_iff_of_pos_right he).2 hTLeG
    linarith
  have hScaledTAddOneNonneg : 0 ≤ w.supportedSet * (sd.T + 1) := mul_nonneg hExpNonneg3 (by linarith)
  have hBf : w.supportedSet * (sd.T + 1) ≤ 3000 * w.supportedSet * sd.G := by
    nlinarith [mul_le_mul_of_nonneg_left (show sd.T + 1 ≤ 3000 * sd.G by linarith) hExpNonneg3]
  have hB := ZetaTheory.RealizationSystem.LocalAdditionEstimates.local_boxAdd_estimates w sd hBounds2 hc hxA hXPrimeA hF hFPrime hfA hFPrimeA hR1 hTenTDivELeTenGDivE hScaledTAddOneNonneg hBf
  obtain ⟨P, hP, ⟨h1, h2⟩, h3, h4, h5⟩ :=
    PrimeWeights2.ForMostGoodPrimes.exists sd.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sd.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sd.ω hXBound hXPrimeBound) hB) (by norm_num)
  refine ⟨P, hP, h1, h2, ?_, ?_, h5⟩
  · rw [← w.reduction_smul3 P s (partitionValue w.W Z)]
    exact h3
  · rw [← w.reduction_smul3 P s' (partitionValue w.W Z')]
    exact h4

theorem dist_combined_le_of_cone_dist {sd : InfiniteDepthScaling} (hc : w.supportedSet ≤ sd.T) (hBounds2 : w.Support2 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → SampleDomain → 𝓞 L} {V' : ν' → SampleDomain → 𝓞 L} {x x' : w.W.M.F} (hx : w.IsGoodCombinedPoint sd a V x)
    (hx' : w.IsGoodCombinedPoint sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : SampleDomain → Δ} {Z' : SampleDomain → Δ'}
    (hDataZ : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (hHZPrime : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {η : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sd.n)), w.conjugatesNearResidues P sd.n sd.τ E V ∧
        w.conjugatesNearResidues P sd.n sd.τ E' V' ∧
        dist ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z))
          ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ≤ η) :
    dist (x ⊞₂ s • partitionValue w.W Z) (x' ⊞₂ s' • partitionValue w.W Z') ≤ η + sd.e * sd.T ^ 2 := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := combined_reduction_dist_bounds hc hBounds2 hx hx' hDataZ hZ' hH hHZPrime hs hs'
  obtain ⟨E, E', hE, hRenamed, hη⟩ := h P hP
  have b1 : dist (w.reduce2 P x ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ≤ sd.e := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h1 E hE
  have b2 : dist (w.reduce2 P x' ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ≤ sd.e := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2 E' hRenamed
  rw [dist_comm] at b2 h4
  have t := dist_le_five_step_sum (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) (w.reduce2 P x ⊞₂ s • w.reduce2 P (partitionValue w.W Z))
    ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z'))
    (w.reduce2 P x' ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z'))
  have he := sd.tPowInvPos
  have hT : 100 ≤ sd.T := sd.hundred_le_T
  have hk : 13 * sd.e + 8 * (sd.e * sd.T) ≤ sd.e * sd.T ^ 2 := by
    have : 13 + 8 * sd.T ≤ sd.T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this he.le]
  have s1 := t.trans (add_le_add (add_le_add (add_le_add (add_le_add h3 b1) hη) b2) h4)
  linarith

theorem gram_combined_bounds_of_cone_gram {sd : InfiniteDepthScaling} (hc : w.supportedSet ≤ sd.T) (hBounds2 : w.Support2 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → SampleDomain → 𝓞 L} {V' : ν' → SampleDomain → 𝓞 L} {x x' : w.W.M.F} (hx : w.IsGoodCombinedPoint sd a V x)
    (hx' : w.IsGoodCombinedPoint sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : SampleDomain → Δ} {Z' : SampleDomain → Δ'}
    (hDataZ : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (hHZPrime : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {N : ℝ} (hN : norm2 x ≤ N) (hN' : norm2 x' ≤ N) {η₁ η₂ : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sd.n)), w.conjugatesNearResidues P sd.n sd.τ E V ∧
        w.conjugatesNearResidues P sd.n sd.τ E' V' ∧
        η₁ ≤ pairing2 ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z))
          ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ∧
        pairing2 ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z))
          ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ≤ η₂) :
    η₁ - sd.e * sd.T ^ 3 * (N + 1) ≤ pairing2 (x ⊞₂ s • partitionValue w.W Z) (x' ⊞₂ s' • partitionValue w.W Z') ∧
      pairing2 (x ⊞₂ s • partitionValue w.W Z) (x' ⊞₂ s' • partitionValue w.W Z') ≤ η₂ + sd.e * sd.T ^ 3 * (N + 1) := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := combined_reduction_dist_bounds hc hBounds2 hx hx' hDataZ hZ' hH hHZPrime hs hs'
  obtain ⟨E, E', hE, hRenamed, hη₁, hη₂⟩ := h P hP
  have hSp : P ∈ w.SubFamily := hBounds2 hP
  have he := sd.tPowInvPos
  have hT : 100 ≤ sd.T := sd.hundred_le_T
  have hETLeOne : sd.e ≤ 1 / sd.T := sd.power_bound
  have hEScaleLeOne : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hETLeOne; linarith
  have hNPos7 : 0 ≤ N := le_trans (normOf_nonneg x) hN
  have heTNonneg2 : 0 ≤ sd.e * sd.T := mul_nonneg he.le (by linarith)
  have b1 : dist (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.reduce2 P x ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ≤ sd.e := by
      refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h1 E hE
    linarith [dist_triangle (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) (w.reduce2 P x ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z))]
  have b2 : dist (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z')) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.reduce2 P x' ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ≤ sd.e := by
      refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2 E' hRenamed
    linarith [dist_triangle (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z')) (w.reduce2 P x' ⊞₂ s' • w.reduce2 P (partitionValue w.W Z')) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z'))]
  have hf := (scaled_partition_approx_and_norm w sd hDataZ hH hs).2.2
  have hf' := (scaled_partition_approx_and_norm w sd hZ' hHZPrime hs').2.2
  have n1 : norm2 (x ⊞₂ s • partitionValue w.W Z) ≤ N + sd.T := by
    have hd := dist_box_eq_of_compatible x (s • partitionValue w.W Z) 0 0
    rw [box_zero] at hd
    exact hd.trans (add_le_add hN hf)
  have hShiftedXPrimeNormLe : norm2 (x' ⊞₂ s' • partitionValue w.W Z') ≤ N + sd.T := by
    have hd := dist_box_eq_of_compatible x' (s' • partitionValue w.W Z') 0 0
    rw [box_zero] at hd
    exact hd.trans (add_le_add hN' hf')
  have r1 := (w.reduceAt_firstMoment_and_norm hSp (x ⊞₂ s • partitionValue w.W Z)).2
  have r2 := (w.reduceAt_firstMoment_and_norm hSp (x' ⊞₂ s' • partitionValue w.W Z')).2
  have hab : |norm2 (x ⊞₂ s • partitionValue w.W Z) - norm2 ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r1]
    exact (abs_dist_sub_le _ _ 0).trans b1
  have hab' : |norm2 (x' ⊞₂ s' • partitionValue w.W Z') - norm2 ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z'))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r2]
    exact (abs_dist_sub_le _ _ 0).trans b2
  have hDistApproxBound : |dist (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z')) - dist ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z'))| ≤
      2 * (4 * sd.e + 2 * (sd.e * sd.T)) := by
    have hDistDiffLe := dist_dist_dist_le (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z')) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z'))
    rw [Real.dist_eq] at hDistDiffLe
    exact hDistDiffLe.trans ((add_le_add b1 b2).trans (le_of_eq (by ring)))
  have hDistLe27 : dist (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z')) ≤
      norm2 (x ⊞₂ s • partitionValue w.W Z) + norm2 (x' ⊞₂ s' • partitionValue w.W Z') := by
    rw [← r1, ← r2]
    have := dist_triangle (w.reduce2 P (x ⊞₂ s • partitionValue w.W Z)) 0 (w.reduce2 P (x' ⊞₂ s' • partitionValue w.W Z'))
    rw [dist_comm (0 : (w.A.res P).M.F)] at this
    exact this
  have key := polarization_perturbation_bound (α := 4 * sd.e + 2 * (sd.e * sd.T)) (γ := 5 * sd.e + 4 * (sd.e * sd.T))
    (normOf_nonneg _) (normOf_nonneg _) (normOf_nonneg _) (normOf_nonneg _) dist_nonneg dist_nonneg
    (by linarith) (by linarith) hab hab' (w.local_map_dist_le P _ _) (h5.trans (le_of_eq (by ring))) hDistApproxBound n1 hShiftedXPrimeNormLe hDistLe27
  change |pairing2 (x ⊞₂ s • partitionValue w.W Z) (x' ⊞₂ s' • partitionValue w.W Z') - pairing2 ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a i) (E i)) ⊞₂ s • w.reduce2 P (partitionValue w.W Z)) ((coneSum Finset.univ fun i => w.toBase5.cone2 P sd.n (a' i) (E' i)) ⊞₂ s' • w.reduce2 P (partitionValue w.W Z'))| ≤ _ at key
  have hK := gram_transfer_error_le he hT hEScaleLeOne hNPos7
  obtain ⟨hDistDiffLower, hDistDiffUpper⟩ := abs_le.mp (key.trans hK)
  constructor <;> linarith

end ZetaTheory.RealizationSystem
