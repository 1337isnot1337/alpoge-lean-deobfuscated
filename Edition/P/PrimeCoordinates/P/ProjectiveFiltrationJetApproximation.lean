/- Reading edition
Establishes invariance for chart and scaled support filtrations and proves eventual
approximation of graded jets for scaled generated projective filtrations under
compatibility assumptions.
-/

module

public import P.PrimeCoordinates.G.GradedJetCellClosureApproximation
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem dist_truncate_eq_of_same_law {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] {x : Filtration2 L} {y : Filtration2 L'}
    (h : x.extendedGroupLaw = y.extendedGroupLaw) (A : ℝ≥0) :
    dist x (x.truncate2 A) = dist y (y.truncate2 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Filtration2.dist_truncate_sq, Filtration2.dist_truncate_sq, h]

theorem chart_support_step_map_le (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ)
    (u : M.toSubmoduleModel.endomorphismAlgebra) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).mapEnd u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((chartSupportData T z R).supportFiltration.step a).b q).mapEnd u ≤ ((chartSupportData T z R).supportFiltration.step a).b q := by
  refine (endo_preserves_sections_and_fibers _ u fun v b => ?_).2.1 _ q
  simp only [chartSupportData, normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs
  exacts [le_top, hu _ (T.equivFin.symm v).2 _, (SubmoduleModel.Sub.gc_mapEnd_comapEnd u).l_bot.le]

theorem scaled_support_step_map_le (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ)
    (u : M.toSubmoduleModel.endomorphismAlgebra) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).mapEnd u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((scaledSupportData (FrobeniusData.iterateFrobenius2 K p) T z f).supportFiltration.step a).b q).mapEnd u ≤
      ((scaledSupportData (FrobeniusData.iterateFrobenius2 K p) T z f).supportFiltration.step a).b q := by
  classical
  refine chart_support_step_map_le _ _ _ u (fun v hVMemImage b => ?_) a q
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hVMemImage
  rw [Filtration2.smul_step_of_ne_zero (FrobeniusData.qpow_pos _ f).ne', FrobeniusData.up_down2]
  exact hu s hs _

theorem eventually_dist_graded_pushforward_le (hM : M.mass2 = 1) {α α' : M.F} (h : Filtration2.IsOpposite α α') (ϱ f : ℕ) (b : SaturatedFiltration M)
    {t : ℝ≥0} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (e c : LocalModels.CellDecomposition M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubmoduleModel.endomorphismAlgebra, (∀ S, Filtration2.IsCellSplit e.z e.z' S → S.mapEnd u ≤ S) →
        ∀ a q, ((b.step a).b q).mapEnd u ≤ (b.step a).b q) →
      Filtration2.CancelsOnSteps e.z e.z' α → Filtration2.CancelsOnSteps e.z e.z' α' →
      GluedAlongPieces e c (fun m => primePowerCell p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (ProjectiveFiltration.gradedJetSpace (t • b.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f) j' (0 : K) (primePowerCell p h j' 0 ϱ))
          ((primePowerCell p h j' 0 ϱ).pushforward2.toFiltration3
            (ProjectiveFiltration.gradedJetSpace (t • b.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f) j (0 : K) c)) ≤ ε := by
  set ξ := t • b.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f
  obtain ⟨A, hA⟩ := ((Filtration2.tendsto_truncate ξ).eventually
    (Metric.closedBall_mem_nhds ξ (show 0 < ε / 4 by positivity))).exists
  have hη : 0 < (ε / (4 * (A + 1))) ^ 2 := by positivity
  have := b.fin.to_subtype
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step =>
    eventually_dist_generated_split_le h ϱ f (X := B) (by obtain ⟨_, a, rfl⟩ := B; exact b.deg a) hη]
    with j hj e c τ hτ hu h₁ h₂ hc
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step => hj B e c τ hτ
    (fun u hu' q => by obtain ⟨_, a, rfl⟩ := B; exact hu u hu' a q) h₁ h₂ hc] with j' hj'
  refine (dist_le_trunc_errors_of_step_dist hM (η := (ε / (4 * (A + 1))) ^ 2) (fun s => ?_) A).trans ?_
  · rw [ProjectiveFiltration.gradedJetSpace_smul, ProjectiveFiltration.gradedJetSpace_smul, FiniteRankModel.DimensionPreservingMap.transfer_smul, Filtration2.smul_step_of_ne_zero ht, Filtration2.smul_step_of_ne_zero ht]
    exact hj' ⟨_, s / t, rfl⟩
  rw [dist_truncate_eq_of_same_law (ProjectiveFiltration.distribution_gradedJetSpace _ _ _ _) A, dist_truncate_eq_of_same_law ((FiniteRankModel.DimensionPreservingMap.transfer_preserves_total _ _).trans
    (ProjectiveFiltration.distribution_gradedJetSpace _ _ _ _)) A, Real.sqrt_sq (by positivity), dist_comm]
  have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [A.2]
  linarith [Metric.mem_closedBall.1 hA]

end AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
