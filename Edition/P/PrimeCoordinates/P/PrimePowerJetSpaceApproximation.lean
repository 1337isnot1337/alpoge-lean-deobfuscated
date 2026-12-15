/- Reading edition
Establishes eventual distance bounds between graded jet spaces and pushed-forward earlier
jet spaces, then obtains approximations using cells from two opposite filtration pairs.
-/

module

public import P.PrimeCoordinates.P.PrimePowerCellsAndJetAveraging
import P.PrimeCoordinates.P.ProjectiveFiltrationJetApproximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] [Infinite K] {M N : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem eventually_jet_dist_le_of_cell_shifts (hM : M.mass2 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' : M.F} (h : Filtration2.IsOpposite α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : LocalModels.CellDecomposition M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, Filtration2.CancelsOnSteps e.z e.z' (z v)) → Filtration2.CancelsOnSteps e.z e.z' α → Filtration2.CancelsOnSteps e.z e.z' α' →
      GluedAlongPieces e c (fun m => primePowerCell p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((projectiveLimit p T z).gradedJetSpace j' (0 : K) (primePowerCell p h j' 0 ϱ))
          ((primePowerCell p h j' 0 ϱ).pushforward2.toFiltration3 ((projectiveLimit p T z).gradedJetSpace j (0 : K) c)) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨f, hf⟩ := ((tendsto_projective_limit p T z).eventually (Metric.ball_mem_nhds _ h3)).exists
  obtain ⟨j₀, hEventuallyFromJ⟩ := eventually_atTop.1 (FrobeniusEstimates.eventually_dist_graded_pushforward_le hM h ϱ f
    (scaledSupportData (FrobeniusData.iterateFrobenius2 K p) T z f).supportFiltration (inv_ne_zero ((FrobeniusData.iterateFrobenius2 K p).qpow_pos f).ne') h3)
  set ξ := ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • (scaledSupportData (FrobeniusData.iterateFrobenius2 K p) T z f).supportFiltration.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hEventuallyFromJ j hj e c τ hτ
    (fun u hu => FrobeniusEstimates.scaled_support_step_map_le T z f u fun v hWitness a => hu _ (hz v hWitness a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => ?_⟩
  have b := (lipschitz_toFiltration (primePowerCell p h j' 0 ϱ).pushforward2).dist_le_mul (ξ.gradedJetSpace j (0 : K) c)
    ((projectiveLimit p T z).gradedJetSpace j (0 : K) c)
  simp at b
  refine (dist_triangle4 _ (ξ.gradedJetSpace j' (0 : K) (primePowerCell p h j' 0 ϱ))
    ((primePowerCell p h j' 0 ϱ).pushforward2.toFiltration3 (ξ.gradedJetSpace j (0 : K) c)) _).trans ?_
  linarith [ProjectiveFiltration.dist_gradedJetSpace_le (projectiveLimit p T z) ξ j' (0 : K) (primePowerCell p h j' 0 ϱ), hj₁ j' hj',
    ProjectiveFiltration.dist_gradedJetSpace_le ξ (projectiveLimit p T z) j (0 : K) c, dist_comm ξ (projectiveLimit p T z), hf.le]

theorem exists_scales_jet_pushforward_dist_le (hM : M.mass2 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' β β' : M.F} (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β)
    (hz : ∀ v ∈ T, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ constC2 : ℕ) : ∃ ϱ ≥ constC2, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((projectiveLimit p T z).gradedJetSpace j' (0 : K) (primePowerCell p H.second_opposite j' 0 ϱ))
        ((primePowerCell p H.second_opposite j' 0 ϱ).pushforward2.toFiltration3 ((projectiveLimit p T z).gradedJetSpace j (0 : K) (primePowerCell p hβ j θ' ϱ))) ≤ ε := by
  have e₁ := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero H.second_opposite β).1 H.eval_pairing_cancels.1
  have e₂ := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero H.second_opposite β').1 H.eval_pairing_cancels.2
  obtain ⟨hV, par⟩ := box_opposite_pairs_compatible H.second_opposite H.hOpposite7 e₁ e₂
  rw [box_comm β, box_comm β'] at hV par
  have l₁ := Filtration2.IsOpposite.inner_add_inner_nonpos H.hOpposite7 α
  have l₂ := Filtration2.IsOpposite.inner_add_inner_nonpos H.hOpposite7 α'
  rw [inner_comm β, inner_comm β α'] at e₁
  rw [inner_comm β', inner_comm β' α'] at e₂
  have hα := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hV α).2 (par α (compatible_self_of_box_eq_zero H.second_opposite) (by unfold Orthogonal2; linarith))
  have hα' := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hV α').2
    (par α' (compatible_self_of_box_eq_zero (Filtration2.IsOpposite.symm H.second_opposite)).symm (by unfold Orthogonal2; linarith))
  obtain ⟨jetScale, J, hJetBound, hJetApproximation⟩ := exists_averaged_jet_approximation (p := p) hM H hβ (projectiveLimit p T z)
    (fun t => generic_fiber_projective_limit p T z t ▸ support_fiber_cancels_on_steps p T z t hV hz) (0 : K) (half_pos hε)
  obtain ⟨j₂, refine⟩ := eventually_jet_dist_le_of_cell_shifts hM T z H.second_opposite (max constC2 jetScale) (half_pos hε)
  obtain ⟨e, c, he, -, hc, hsum⟩ := hJetApproximation _ (le_max_right constC2 jetScale) (max j₀ j₂)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨⟨0, hJetBound⟩, Finset.mem_univ _⟩
    (hsum.trans_eq (by simp) : _ ≤ ∑ _i : Fin J, ε / 2)
  obtain ⟨j₁, hj₁⟩ := refine _ (le_max_right j₀ j₂) e (c i) _
    (fun m => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v hWitness a => he _ (hz v hWitness a))
    (fun a => he _ (hα a)) (fun a => he _ (hα' a)) (hc i)
  refine ⟨_, le_max_left _ _, _, le_max_left _ _, max j₀ j₁, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one (by exact_mod_cast hJetBound)).2 (by exact_mod_cast i.2)⟩,
    ((dist_triangle _ _ _).trans (add_le_add (hj₁ _ (le_max_right _ _))
      (((lipschitz_toFiltration _).dist_le_mul _ _).trans (by simpa using hi)))).trans_eq
      (add_halves ε)⟩

end AuxiliaryTheory.PrimeCoordinates
