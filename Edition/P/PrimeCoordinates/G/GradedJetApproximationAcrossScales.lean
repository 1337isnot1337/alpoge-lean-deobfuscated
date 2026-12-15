/- Reading edition
Compares graded jet spaces at different large scales through pushforward, first for
cellwise shifts and then for two compatible opposite filtration pairs.
-/

module

public import P.PrimeCoordinates.R.RoundedOppositeJetComparison
import P.PrimeCoordinates.A.AsymptoticGradedFiltrationPushforward

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] [Infinite K] {M N : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem eventually_jet_dist_le_of_cell_shifts (hM : M.mass2 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : Filtration2.IsOpposite α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : LocalModels.CellDecomposition M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, Filtration2.CancelsOnSteps e.z e.z' (z v)) → Filtration2.CancelsOnSteps e.z e.z' α → Filtration2.CancelsOnSteps e.z e.z' α' →
      GluedAlongPieces e c (fun m => primePowerCell p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((projectiveLimit p T z).gradedJetSpace j' (0 : K) (primePowerCell p h j' 0 ϱ))
          ((primePowerCell p h j' 0 ϱ).pushforward2.toFiltration3 ((projectiveLimit p T z).gradedJetSpace j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (tendsto_projective_limit p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, hEventuallyFrom⟩ := eventually_atTop.1 (FiltrationSplitting.eventually_dist_graded_pushforward_le hM h ϱ f (scaledSupportData (FrobeniusData.iterateFrobenius2 K p) T z f).supportFiltration
    (inv_ne_zero ((FrobeniusData.iterateFrobenius2 K p).qpow_pos f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hEventuallyFrom j hj e c τ hτ
    (fun u hu => FiltrationSplitting.scaled_support_step_map_le T z f u fun v hWitness a => hu _ (hz v hWitness a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((ProjectiveFiltration.dist_gradedJetSpace_le ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((Filtration2.lipschitz_map _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (ProjectiveFiltration.dist_gradedJetSpace_le ..).trans hf.le
theorem exists_scales_jet_pushforward_dist_le (hM : M.mass2 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β) (hz : ∀ v ∈ T, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ rhoThreshold : ℕ) : ∃ ϱ ≥ rhoThreshold, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((projectiveLimit p T z).gradedJetSpace j' (0 : K) (primePowerCell p H.second_opposite j' 0 ϱ))
        ((primePowerCell p H.second_opposite j' 0 ϱ).pushforward2.toFiltration3 ((projectiveLimit p T z).gradedJetSpace j (0 : K) (primePowerCell p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨hSwapCancelsLeft, hSwapCancelsRight⟩ := cancelsOnSteps_swap_opposite_pairs H.opposite2 H.second_opposite H.eval_pairing_cancels.1 H.eval_pairing_cancels.2
  obtain ⟨hOpposite2, hParams⟩ := box_opposite_pairs_compatible H.opposite2 H.second_opposite (H.opposite2.compatible_iff_params_ok.1 hSwapCancelsLeft) (H.opposite2.compatible_iff_params_ok.1 hSwapCancelsRight)
  have hOpposite2 : Filtration2.IsOpposite (α ⊞₂ β) (α' ⊞₂ β') := hOpposite2
  have hCancels4 {x} (h₁ : Filtration2.CancelsOnSteps α α' x) (h₂ : Filtration2.CancelsOnSteps β β' x) : Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') x :=
    hOpposite2.compatible_iff_params_ok.2 (hParams x (H.opposite2.compatible_iff_params_ok.1 h₂) (H.second_opposite.compatible_iff_params_ok.1 h₁))
  have fib (t) : Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') ((projectiveLimit p T z).eval2 t) := generic_fiber_projective_limit p T z t ▸ support_fiber_cancels_on_steps p T z t hOpposite2 hz
  obtain ⟨thresholdLeft, J, hBound, hControlledApprox⟩ := exists_averaged_jet_approximation hM H hβ (projectiveLimit p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := eventually_jet_dist_le_of_cell_shifts (p := p) hM T z H.second_opposite (max rhoThreshold thresholdLeft) (half_pos hε)
  obtain ⟨e, c, eval_pairing_cancels, -, hCoeffApprox, sum⟩ := hControlledApprox (max rhoThreshold thresholdLeft) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, hBound⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, hRefined⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v hWitness t => eval_pairing_cancels _ (hz v hWitness t))
    (fun t => eval_pairing_cancels _ (hCancels4 H.second_opposite.compatible_left hSwapCancelsLeft t)) (fun t => eval_pairing_cancels _ (hCancels4 H.second_opposite.compatible_right hSwapCancelsRight t)) (hCoeffApprox i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 hBound
  refine ⟨max rhoThreshold thresholdLeft, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (lipschitz_toFiltration (primePowerCell p H.second_opposite (max j₀ j₂) 0 (max rhoThreshold thresholdLeft)).pushforward2).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (hRefined _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end AuxiliaryTheory.PrimeCoordinates
