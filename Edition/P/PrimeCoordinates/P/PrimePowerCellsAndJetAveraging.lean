/- Reading edition
Establishes cancellation and truncation bounds for prime-power cells and averages shifted
cell decompositions to compare Gram pairings of graded jet spaces.
-/

module

public import P.PrimeCoordinates.P.PrimePowerCellsAndGluing
import P.PrimeCoordinates.R.RoundedCellGramComparison

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : Filtration2.IsOpposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem rounded_pair_z_eq_normalize_trunc :
    (primePowerCell p h j θ ϱ).z = normalizeTrunc (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).translate2 θ) :=
  (primePowerCell_spec p h j θ ϱ).z
theorem rounded_pair_cancels_on_steps {x} (hx : Filtration2.CancelsOnSteps n n' x) :
    Filtration2.CancelsOnSteps (primePowerCell p h j θ ϱ).z (primePowerCell p h j θ ϱ).z' x :=
  (primePowerCell_spec p h j θ ϱ).eval_pairing_cancels hx
theorem cancels_on_steps_of_discretization : Filtration2.CancelsOnSteps n n' (primePowerCell p h j θ ϱ).z ∧ Filtration2.CancelsOnSteps n n' (primePowerCell p h j θ ϱ).z' :=
  (primePowerCell_spec p h j θ ϱ).admissibleMultiplicityFamilies
theorem cancels_on_rounded_pair {u u'} (hu : Filtration2.IsOpposite u u') (h₁ : Filtration2.CancelsOnSteps u u' n)
    (h₂ : Filtration2.CancelsOnSteps u u' n') :
    Filtration2.CancelsOnSteps u u' (primePowerCell p h j θ ϱ).z ∧ Filtration2.CancelsOnSteps u u' (primePowerCell p h j θ ϱ).z' :=
  (primePowerCell_spec p h j θ ϱ).cancels_cell_of_cancels hu h₁ h₂
theorem map_rounded_pair_of_opposite (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
    (h' : Filtration2.IsOpposite (FiniteRankModel.mapFiltration φ hφ n) (FiniteRankModel.mapFiltration φ hφ n')) :
    (primePowerCell p h' j θ ϱ).z = FiniteRankModel.mapFiltration φ hφ (primePowerCell p h j θ ϱ).z ∧
      (primePowerCell p h' j θ ϱ).z' = FiniteRankModel.mapFiltration φ hφ (primePowerCell p h j θ ϱ).z' := by
  have hz : (primePowerCell p h' j θ ϱ).z = FiniteRankModel.mapFiltration φ hφ (primePowerCell p h j θ ϱ).z := by
    rw [rounded_pair_z_eq_normalize_trunc, rounded_pair_z_eq_normalize_trunc]
    exact (map_normalizeTrunc_smul_translate _ hφ _ _ _ _ _).symm
  refine ⟨hz, (primePowerCell_spec p h' j θ ϱ).zPrime_eq_of_isOpposite ?_ ((mapFiltration_cancelsOnSteps_iff φ hφ).2 (cancels_on_steps_of_discretization h j θ ϱ).2)⟩
  exact hz ▸ (isoTransfer_equiv φ hφ).2 (CellDecomposition.of_equiv2 _)
theorem rescaled_rounded_pair_dist_le (hM : M.mass2 = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (primePowerCell p h j θ ϱ).z) n ≤ dist n (n.truncate2 ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (primePowerCell p h j θ ϱ).z') n' ≤ dist n (n.truncate2 ϱ) + 2 / p ^ j := by
  simpa only [NNReal.coe_pow, NNReal.coe_natCast] using (primePowerCell_spec p h j θ ϱ).dist_le2 hM
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ((abs_of_nonneg hθ.1).trans_le hθ.2.le) (ϱ := ϱ) (by push_cast; ring)
theorem dist_le_trunc_errors_of_step_dist (hMassOne : M.mass2 = 1) {x y : M.F} {η : ℝ}
    (hxy : ∀ t, ValuedLattice.dist2 (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.truncate2 A) + dist y (y.truncate2 A) + 2 * A * √η :=
  Filtration2.dist_le_truncation_errors hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem exists_averaged_jet_approximation (hM : M.mass2 = 1) (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β)
    (ξ : FrobeniusProjectiveFiltration p M) (hξ : ∀ t, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.eval2 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ constC2 J : ℕ, 0 < J ∧ ∀ ϱ ≥ constC2, ∀ j, ∃ (e : LocalModels.CellDecomposition M) (c : Fin J → LocalModels.CellDecomposition M),
      (∀ S, Filtration2.IsCellSplit (α ⊞₂ β) (α' ⊞₂ β') S → Filtration2.IsCellSplit e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = normalizeTrunc R (κ • (α ⊞₂ β))) ∧
      (∀ i, GluedAlongPieces e (c i) fun m => primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.gradedJetSpace j s (c i)) (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨constC2, J, hJ, main⟩ := exists_average_jet_dist_le (p := p) hM H hβ ξ hξ s hε
  exact ⟨constC2, J, hJ, fun ϱ hGammaLe10 j => let ⟨e, c, κ, R, _, he, hc, controlled_approx_of_same_point⟩ := main ϱ hGammaLe10 j
    ⟨e, c, he.cellSplit_transport, ⟨κ, R, by rw [he.z, Filtration2.translate_zero]⟩, hc, controlled_approx_of_same_point⟩⟩
theorem exists_shifts_gram_jet_le (hM : M.mass2 = 1) (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β)
    (ξ : FrobeniusProjectiveFiltration p M) (hξ : ∀ t, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.eval2 t)) (s : OnePoint K)
    (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 (α ⊞₂ β)) (d.toFiltration3 (α' ⊞₂ β'))) (z : N.F)
    (hz : Filtration2.CancelsOnSteps (d.toFiltration3 (α ⊞₂ β)) (d.toFiltration3 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ constC2 : ℕ, ∀ ϱ ≥ constC2, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p hβ j θ' ϱ))) z - ε ≤
        pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p H.second_opposite j θ ϱ))) z := by
  obtain ⟨constC2, main⟩ := eventually_gram_chart_compare (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨constC2, fun ϱ hGammaLe10 j => (main ϱ hGammaLe10 j).imp fun θ ⟨hθ, le⟩ => ⟨hθ, θ, hθ, le⟩⟩
end AuxiliaryTheory.PrimeCoordinates
