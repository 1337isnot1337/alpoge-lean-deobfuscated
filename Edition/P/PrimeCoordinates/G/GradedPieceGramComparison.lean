/- Reading edition
Shows dimension-preserving maps push rounded cells and commute with gradedPiece, and
equates Gram sums under graded permutations. Under M.mass2 = 1 and CancelsOnSteps,
bounds one chart pairing by another plus ε for some θ in [0, 1) and large ϱ.
-/

module

public import P.PrimeCoordinates.A.AveragedApproximationOfGradedJetSpaces

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

theorem IsRoundedCell.exists_pushforward {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : LocalModels.CellDecomposition M} (he : IsRoundedCell V V' κ θ R e)
    (hκ : κ ≠ 0) (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 V) (d.toFiltration3 V')) :
    ∃ e' : LocalModels.CellDecomposition N, IsRoundedCell (d.toFiltration3 V) (d.toFiltration3 V') κ θ R e' ∧ e'.z = d.toFiltration3 e.z ∧ e'.z' = d.toFiltration3 e.z' := by
  obtain ⟨e', hRoundedPush⟩ := exists_roundedCell hd hκ θ R
  have hz : e'.z = d.toFiltration3 e.z := by
    rw [hRoundedPush.z, he.z]
    exact (map_normalizeTrunc_smul_translate _ _ _ R κ θ V).symm
  obtain ⟨hZPrimeCancels, prod, -⟩ := map_cancellation_and_gram d hd he.cancelsOnSteps_cell.2
  refine ⟨e', hRoundedPush, hz, hRoundedPush.zPrime_eq_of_isOpposite (box_eq_zero_of_norm_eq_inner_le ?_ ?_) hZPrimeCancels⟩
  · rw [hz, norm_toFiltration, norm_toFiltration, (norm_inner_dist_of_box_eq_zero e.isOpposite).1]
  · rw [hz, norm_toFiltration, ← (norm_inner_dist_of_box_eq_zero e.isOpposite).2.1]
    exact (Filtration2.inner_map_eq_of_steps_subset _ _ _ (by rw [inner_comm, inner_comm V]; exact prod.le) (he.step_trichotomy hκ)).le

theorem map_inf_gradedPiece {e : LocalModels.CellDecomposition M} {e' : LocalModels.CellDecomposition N} (d : FiniteRankModel.DimensionPreservingMap M N) (hR : e'.R = e.R) (hz : e'.z = d.toFiltration3 e.z)
    (hz' : e'.z' = d.toFiltration3 e.z') {S : M.Sub Unit} (hS : Filtration2.IsCellSplit e.z e.z' S)
    (hS' : Filtration2.IsCellSplit e'.z e'.z' (d.inducedMap Unit S)) {m : ℤ} (hm : m ∈ pieceRange e') :
    d.inducedMap Unit S ⊓ gradedPiece e' m = d.inducedMap Unit (S ⊓ gradedPiece e m) := by
  have le : ∀ m, d.inducedMap Unit (S ⊓ gradedPiece e m) ≤ d.inducedMap Unit S ⊓ gradedPiece e' m := fun m => by
    rw [gradedPiece, gradedPiece, hz, hz']
    exact ((d.inducedMap Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.inducedMap Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ pieceRange e', val (d.inducedMap Unit (S ⊓ gradedPiece e m)) = ∑ m ∈ pieceRange e', val (d.inducedMap Unit S ⊓ gradedPiece e' m) := by
    rw [← val_eq_sum_pieces hS', pieceRange, hR]
    simp only [FiniteRankModel.val_eq_dim, d.rank_split_eq]
    exact (val_eq_sum_pieces hS).symm
  exact (ValuedLattice.eq_of_le_of_val_le (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => ValuedLattice.val_mono (le m)).1 sum m hm).ge).symm

theorem sum_gram_eq_of_graded_perm {ι : Type} [Fintype ι] {e : LocalModels.CellDecomposition M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, Filtration2.CancelsOnSteps e.z e.z' (x i)) (hy : ∀ i, Filtration2.CancelsOnSteps e.z e.z' (y i)) (hz : Filtration2.CancelsOnSteps e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ pieceRange e, ∀ t, (x i).step t ⊓ gradedPiece e m = (y (σ m i)).step t ⊓ gradedPiece e m) :
    ∑ i, pairing2 (x i) z = ∑ i, pairing2 (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => Filtration2.inner_eq_integral_centered_step (x i) z,
    Finset.sum_congr rfl fun i _ => Filtration2.inner_eq_integral_centered_step (y i) z,
    ← integral_finsetSum _ fun i _ => Filtration2.integrable_centered_inner_step _ z,
    ← integral_finsetSum _ fun i _ => Filtration2.integrable_centered_inner_step _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, gram_indicator_eq_sum_pieces (hx _ t) hz, gram_indicator_eq_sum_pieces (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => pairing2 (Filtration2.indicator2 ((y i).step t ⊓ gradedPiece e m)) z

private theorem exists_fract_bijection {J : ℕ} (hJPos : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 hJPos
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : FrobeniusData K} {α α' β β' : M.F}
theorem eventually_gram_chart_compare (hM : M.mass2 = 1) (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β) (ξ : ProjectiveFiltration Λ M)
    (hξ : ∀ t, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.eval2 t)) (s : OnePoint K) (d : FiniteRankModel.DimensionPreservingMap M N)
    (hd : Filtration2.IsOpposite (d.toFiltration3 (α ⊞₂ β)) (d.toFiltration3 (α' ⊞₂ β'))) (z : N.F)
    (hz : Filtration2.CancelsOnSteps (d.toFiltration3 (α ⊞₂ β)) (d.toFiltration3 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ rhoThreshold : ℕ, ∀ ϱ ≥ rhoThreshold, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p hβ j θ ϱ))) z - ε ≤ pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p H.first_opposite j θ ϱ))) z := by
  have hn := normOf_nonneg z
  obtain ⟨rhoThreshold, J, hJPos, main⟩ := exists_average_jet_dist_le (p := p) hM H hβ ξ hξ s (show 0 < ε / (norm2 z + 1) by positivity)
  refine ⟨rhoThreshold, fun ϱ hRhoBound j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, hDistSum⟩ := main ϱ hRhoBound j
  obtain ⟨e', hRoundedPush, hPushZ, hPushZPrime⟩ := he.exists_pushforward hκ d hd
  have hEvalCancels : ∀ t, Filtration2.CancelsOnSteps e.z e.z' (ξ.eval2 t) := fun t => he.cancelsOnSteps_transport (hξ t)
  have hCellJetCancels := fun i => ξ.gradedJetSpace_cancels_of_eval j s (c i) e.isOpposite hEvalCancels (hc i).cancelsOnSteps.1 (hc i).cancelsOnSteps.2
  have hChartJetCancels := fun θ => ξ.gradedJetSpace_cancels_of_eval j s (primePowerCell p H.first_opposite j θ ϱ) e.isOpposite hEvalCancels (H.cancels_on_steps_of_discretization he j θ ϱ).1
    (H.cancels_on_steps_of_discretization he j θ ϱ).2
  have down : ∀ {x : M.F}, Filtration2.CancelsOnSteps e.z e.z' x → Filtration2.CancelsOnSteps e'.z e'.z' (d.toFiltration3 x) := fun hx => by
    have of_equiv2 := e'.isOpposite
    rw [hPushZ, hPushZPrime] at of_equiv2 ⊢
    exact (map_cancellation_and_gram d of_equiv2 hx).1
  choose σ hσ fract using exists_fract_bijection hJPos
  have perm : ∑ i, pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (c i))) z =
      ∑ i : Fin J, pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p H.first_opposite j ((i : ℕ) / J) ϱ))) z := by
    refine sum_gram_eq_of_graded_perm (fun i => down (hCellJetCancels i)) (fun i => down (hChartJetCancels _)) (hRoundedPush.cancelsOnSteps_transport hz) hσ fun i m hm t => ?_
    have hR := hRoundedPush.range.trans he.range.symm
    refine (map_inf_gradedPiece d hR hPushZ hPushZPrime (hCellJetCancels i t) (down (hCellJetCancels i) t) hm).trans
      (Eq.trans ?_ (map_inf_gradedPiece d hR hPushZ hPushZPrime (hChartJetCancels _ t) (down (hChartJetCancels _) t) hm).symm)
    rw [gradedJet_step_inf_graded j s ξ hEvalCancels (hc i).cancelsOnSteps (H.cancels_on_steps_of_discretization he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ))) z - pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (c i))) z ≤
      norm2 z * dist (ξ.gradedJetSpace j s (c i)) (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [inner_comm _ z, inner_comm _ z, dist_comm]
    refine (inner_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (lipschitz_toFiltration d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : norm2 z * (J * (ε / (norm2 z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, hJPos⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p H.first_opposite j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hDistSum hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 hJPos)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end AuxiliaryTheory.PrimeCoordinates
