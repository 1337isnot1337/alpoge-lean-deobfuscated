/- Reading edition
Shows that lifts at subfamily primes agree with reductions and commute with orbit samples.
Uses this to find rational vectors near projections whose lifts remain close at most good
primes.
-/

module
public import P.AuxiliaryBounds.R.RationalBoxSumApproximation
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem for_most_good_primes_of_weighted_sum_le (ω : PrimeWeights2) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.ForMostGoodPrimes (M / t) fun P => f P ≤ t := by
  unfold PrimeWeights2.ForMostGoodPrimes
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

private theorem lift_eq_reduce_of_mem2 (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (y : w.W.M.F) :
    w.reduce2 P y = w.restrictValue (w.primePoint P hP) y := by
  unfold Setup2.reduce2
  rw [dif_pos hP]
  rfl

private theorem lift_orbitSample_comm (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {S : Subgroup RenamingGroup} {N : ℕ}
    (θ : Fin N → S) (v : w.W.M.F) (i : ℕ) :
    w.reduce2 P (Lift.orbitSample θ v i) = Lift.orbitSample θ (w.reduce2 P v) i := by
  rw [lift_eq_reduce_of_mem2 w hP, lift_eq_reduce_of_mem2 w hP]
  unfold Lift.orbitSample
  by_cases hi : i < N
  · simp only [hi, ↓reduceDIte, EquivariantModel.smul_eq_actOn, LocalExpansionData.reduce_action]
    rfl
  · simp only [hi, ↓reduceDIte]
    rfl

theorem exists_rat_stabilizer_proj_approx (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supportedSet ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {v : w.W.M.F} (hWitness : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (hSigmaLe7 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.supportedSet * N * (R + 1) * Real.log S) ∧
      dist u (stabilizerProj Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.ForMostGoodPrimes (σ + δ) fun P => dist (w.reduce2 P u) (stabilizerProj Z (w.reduce2 P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hNormVLeR : norm2 v ≤ R := (hWitness.range.norm_le_of_boundedBy w.W.mass).1
  have hRNonneg : 0 ≤ R := hWitness.range.radius_nonneg2 w.W.mass
  have hNRealPos : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.eventually_dist_stabilizerProj_le hDataZ v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.eventually_dist_stabilizerProj_le hDataZ (w.reduce2 P v) hε)).exists
  haveI : Finite (Lift.finiteStabilizer Z I) := Lift.finite_finiteStabilizer Z I
  letI : Fintype (Lift.finiteStabilizer Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.finiteStabilizer Z I) → ℝ := fun θ =>
    dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ v) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.finiteStabilizer Z I) → ℝ := fun P θ =>
    dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ (w.reduce2 P v)) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) (w.reduce2 P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.expected_sq_dist_orbit_average_le _ hNormVLeR hN₀
  have hMeanLeSqDivN : ∀ P ∈ ω.S, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P hP =>
    Lift.expected_sq_dist_orbit_average_le _ (by
      rw [lift_eq_reduce_of_mem2 w (hω hP)]; exact (LocalExpansionData.degree_reduce w.toLocalExpansionData _ v).2.trans_le hNormVLeR) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (hMeanLeSqDivN P hP) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.weightSum3, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have hSizeLeSSq : w.supportedSet ≤ S ^ 2 := by nlinarith
  have hOneLeDeltaMulS : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, w.IsRat (Lift.orbitSample θ v i) R B := fun i hi => by
    unfold Lift.orbitSample
    rw [dif_pos hi, EquivariantModel.smul_eq_actOn]
    exact hWitness.modularAction _
  obtain ⟨y, hy, hYBound, hYEstimate⟩ := exists_rat_box_average_approx w ω hω hS2 hSizeLeSSq hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have hLogSq : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt hNRealPos.le]; ring
  have hRSqDivNNonneg : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ v) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨y, hy.mono (by linarith) (le_of_eq (by rw [hLogSq]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 y (PrimeCoordinates.boxAverage (Lift.orbitSample θ v) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) v) (stabilizerProj Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with htDef
    have hQuotNonneg : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos hQuotNonneg (by positivity)
    have hMk := for_most_good_primes_of_weighted_sum_le ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have hQuotLeSigma : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, htDef, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hYEstimate hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => w.reduce2 P (Lift.orbitSample θ v i)) = Lift.orbitSample θ (w.reduce2 P v) :=
      funext fun i => lift_orbitSample_comm w (hω hP) θ v i
    rw [e] at h₂
    have hNSigmaNonneg : 0 ≤ (N : ℝ) * σ := mul_nonneg hNRealPos.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt hNSigmaNonneg]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ (w.reduce2 P v)) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) (w.reduce2 P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (w.reduce2 P y) (PrimeCoordinates.boxAverage (Lift.orbitSample θ (w.reduce2 P v)) N)
      (Lift.subgroupProj (Lift.finiteStabilizer Z I) (w.reduce2 P v)) (stabilizerProj Z (w.reduce2 P v))]

theorem Setup2.exists_rat_near_projection_core (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.supportedSet ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {v : w.W.M.F} (hWitness : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (hSigmaLe7 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.supportedSet * N * (R + 1) * Real.log S) ∧
      dist u (stabilizerProj Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.ForMostGoodPrimes (σ + δ) fun P => ∀ x : (w.core P).W'.M.F,
        dist (w.reduce2 P u) ((w.core P).shiftIncrement (stabilizerProj Z x)) ≤
          dist (w.reduce2 P v) ((w.core P).shiftIncrement x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, hUEstimate⟩ := exists_rat_stabilizer_proj_approx w ω hω hS hc hδ hδ₁ hR hB hDataZ hWitness hN₀ hN hσ hSigmaLe7 hΛ
  refine ⟨u, hu, hud, PrimeWeights2.ForMostGoodPrimes.mono ω hUEstimate le_rfl fun P _ hP x => ?_⟩
  rw [shiftIncrement_stabilizerProj (w.core P) hDataZ x]
  have hl : dist (stabilizerProj Z (w.reduce2 P v)) (stabilizerProj Z ((w.core P).shiftIncrement x)) ≤ dist (w.reduce2 P v) ((w.core P).shiftIncrement x) := by
    have := (CompleteCATZeroSpace.lipschitz_proj ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2)).dist_le_mul (w.reduce2 P v) ((w.core P).shiftIncrement x)
    simpa [stabilizerProj] using this
  linarith [dist_triangle (w.reduce2 P u) (stabilizerProj Z (w.reduce2 P v)) (stabilizerProj Z ((w.core P).shiftIncrement x))]

end ZeroEstimates.Field.Quantitative2
