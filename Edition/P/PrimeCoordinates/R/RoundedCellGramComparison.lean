/- Reading edition
Transfers rounded cells through dimension-preserving maps and permutes graded pieces to
compare Gram pairings of graded jet spaces at a common rounding parameter.
-/

module

public import P.PrimeCoordinates.R.RoundedCellApproximationError

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}
theorem IsRoundedCell.exists_pushforward {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : LocalModels.CellDecomposition M}
    (he : IsRoundedCell V V' κ θ R e) (hκ : κ ≠ 0) (d : FiniteRankModel.DimensionPreservingMap M N)
    (hd : Filtration2.IsOpposite (d.toFiltration3 V) (d.toFiltration3 V')) : ∃ e' : LocalModels.CellDecomposition N, IsRoundedCell (d.toFiltration3 V) (d.toFiltration3 V') κ θ R e' ∧
      e'.z = d.toFiltration3 e.z ∧ e'.z' = d.toFiltration3 e.z' := by
  obtain ⟨e', hOneLeE4⟩ := exists_roundedCell hd hκ θ R
  have hz : e'.z = d.toFiltration3 e.z := by rw [hOneLeE4.z, he.z]; exact (map_normalizeTrunc_smul_translate _ _ _ R κ θ V).symm
  have hMapAux := map_cancellation_and_gram d hd he.admissibleMultiplicityFamilies.2
  have hip : pairing2 (d.toFiltration3 e.z) (d.toFiltration3 e.z') = pairing2 e.z e.z' :=
    Filtration2.inner_map_eq_of_steps_subset _ _ _ (by rw [inner_comm]; exact (hMapAux.2.1.trans (inner_comm _ _)).le)
      (he.step_trichotomy hκ)
  have of_equiv2 : Filtration2.IsOpposite e'.z (d.toFiltration3 e.z') := by
    rw [hz]; exact (d.transfer_add_of_inner_eq hip).symm.trans ((congrArg d.toFiltration3 e.of_equiv2).trans d.transfer_zero)
  exact ⟨e', hOneLeE4, hz, hOneLeE4.zPrime_eq_of_isOpposite of_equiv2 hMapAux.1⟩
theorem map_inf_gradedPiece {e : LocalModels.CellDecomposition M} {e' : LocalModels.CellDecomposition N} (d : FiniteRankModel.DimensionPreservingMap M N) (hR : e'.R = e.R)
    (hz : e'.z = d.toFiltration3 e.z) (hz' : e'.z' = d.toFiltration3 e.z') {S : M.Sub Unit}
    (hS : Filtration2.IsCellSplit e.z e.z' S)
    (hS' : Filtration2.IsCellSplit e'.z e'.z' (d.inducedMap Unit S)) {m : ℤ} (hm : m ∈ pieceRange e') :
    d.inducedMap Unit S ⊓ gradedPiece e' m = d.inducedMap Unit (S ⊓ gradedPiece e m) := by
  have g := (d.inducedMap Unit).mono
  have le : ∀ m, d.inducedMap Unit (S ⊓ gradedPiece e m) ≤ d.inducedMap Unit S ⊓ gradedPiece e' m := fun m => by
    unfold gradedPiece; rw [hz, hz']
    exact le_inf (g inf_le_left)
      (le_inf (g (inf_le_right.trans inf_le_left)) (g (inf_le_right.trans inf_le_right)))
  have hr : pieceRange e' = pieceRange e := by rw [pieceRange, pieceRange, hR]
  have sum : ∑ m ∈ pieceRange e, val (d.inducedMap Unit (S ⊓ gradedPiece e m)) =
      ∑ m ∈ pieceRange e, val (d.inducedMap Unit S ⊓ gradedPiece e' m) := by
    rw [← hr, ← val_eq_sum_pieces hS', hr, show val (d.inducedMap Unit S) = val S from d.rank_split_eq Unit S,
      val_eq_sum_pieces hS]
    exact Finset.sum_congr rfl fun m _ => d.rank_split_eq Unit _
  exact (ValuedLattice.eq_of_le_of_val_le (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => ValuedLattice.val_mono (le m)).1 sum m (hr ▸ hm)).ge).symm
theorem sum_gram_eq_of_graded_perm {ι : Type} [Fintype ι] {e : LocalModels.CellDecomposition M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, Filtration2.CancelsOnSteps e.z e.z' (x i)) (hy : ∀ i, Filtration2.CancelsOnSteps e.z e.z' (y i))
    (hz : Filtration2.CancelsOnSteps e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ pieceRange e, ∀ t, (x i).step t ⊓ gradedPiece e m = (y (σ m i)).step t ⊓ gradedPiece e m) :
    ∑ i, pairing2 (x i) z = ∑ i, pairing2 (y i) z := by
  have step : ∀ a, ∑ i, pairing2 (Filtration2.indicator2 ((x i).step a)) z = ∑ i, pairing2 (Filtration2.indicator2 ((y i).step a)) z :=
    fun a => by
    simp only [gram_indicator_eq_sum_pieces (hx _ a) hz, gram_indicator_eq_sum_pieces (hy _ a) hz]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun m hm => ?_).trans Finset.sum_comm)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Equiv.ofBijective _ (hσ m)).sum_comp fun i => pairing2 (Filtration2.indicator2 ((y i).step a ⊓ gradedPiece e m)) z)
    rw [h i m hm a, Equiv.ofBijective_apply]
  simp only [Filtration2.inner_eq_integral_centered_step (x _), Filtration2.inner_eq_integral_centered_step (y _)]
  rw [← integral_finsetSum _ fun i _ => Filtration2.integrable_centered_inner_step _ _,
    ← integral_finsetSum _ fun i _ => Filtration2.integrable_centered_inner_step _ _]
  congr 1
  ext a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, step]
private theorem exists_fract_bijection {J : ℕ} (hIndexJ : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast hIndexJ
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i => ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i => ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by have := r i; omega⟩,
    Finite.injective_iff_bijective.1 fun i i' e => Fin.ext ?_, fun i => ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp only [Fin.ext_iff] at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : FrobeniusData K} {α α' β β' : M.F}
theorem eventually_gram_chart_compare (hM : M.mass2 = 1) (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β)
    (ξ : ProjectiveFiltration Λ M) (hξ : ∀ t, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.eval2 t)) (s : OnePoint K)
    (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 (α ⊞₂ β)) (d.toFiltration3 (α' ⊞₂ β'))) (z : N.F)
    (hz : Filtration2.CancelsOnSteps (d.toFiltration3 (α ⊞₂ β)) (d.toFiltration3 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ constC2 : ℕ, ∀ ϱ ≥ constC2, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p hβ j θ ϱ))) z - ε ≤
        pairing2 (d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p H.second_opposite j θ ϱ))) z := by
  have n0 := normOf_nonneg z
  obtain ⟨constC2, J, hIndexJ, hApproximation⟩ := exists_average_jet_dist_le (p := p) hM H hβ ξ hξ s (ε := ε / (norm2 z + 1))
    (div_pos hε (by linarith))
  refine ⟨constC2, fun ϱ hRho j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hRAux, hsum⟩ := hApproximation ϱ hRho j
  obtain ⟨e', hOneLeE4, hz₁, hz₂⟩ := he.exists_pushforward hκ d hd
  have ke : ∀ {X}, Filtration2.CancelsOnSteps e.z e.z' X → Filtration2.CancelsOnSteps e'.z e'.z' (d.toFiltration3 X) := fun hX => by
    rw [hz₁, hz₂]; exact (map_cancellation_and_gram d (hz₁ ▸ hz₂ ▸ e'.of_equiv2) hX).1
  have hPairingCancels : ∀ t, Filtration2.CancelsOnSteps e.z e.z' (ξ.eval2 t) := fun t => he.eval_pairing_cancels (hξ t)
  have hTauFamily := fun τ => H.cancels_on_steps_of_discretization (p := p) he j τ ϱ
  have hCancelPairAux := fun {c : LocalModels.CellDecomposition M} (hc : Filtration2.CancelsOnSteps e.z e.z' c.z ∧ Filtration2.CancelsOnSteps e.z e.z' c.z') =>
    ξ.gradedJetSpace_cancels_of_eval j s c e.of_equiv2 hPairingCancels hc.1 hc.2
  choose σ hσ hfr using exists_fract_bijection hIndexJ
  have perm := sum_gram_eq_of_graded_perm (x := fun i => d.toFiltration3 (ξ.gradedJetSpace j s (c i)))
    (y := fun k : Fin J => d.toFiltration3 (ξ.gradedJetSpace j s (primePowerCell p H.second_opposite j ((k : ℕ) / J) ϱ)))
    (fun i => ke (hCancelPairAux (hRAux i).eval_pairing_cancels)) (fun k => ke (hCancelPairAux (hTauFamily _))) (hOneLeE4.eval_pairing_cancels hz) hσ fun i m hm t => by
      have gp := fun {c : LocalModels.CellDecomposition M} hc => map_inf_gradedPiece d (hOneLeE4.range.trans he.range.symm) hz₁ hz₂
        (hCancelPairAux (c := c) hc t) (ke (hCancelPairAux hc) t) hm
      rw [FiniteRankModel.DimensionPreservingMap.toFiltration_step, FiniteRankModel.DimensionPreservingMap.toFiltration_step, gp (hRAux i).eval_pairing_cancels, gp (hTauFamily _),
        gradedJet_step_inf_graded j s ξ hPairingCancels (hRAux i).eval_pairing_cancels (hTauFamily _)
          (fun t => by simpa only [hfr m i] using (hRAux i).eq m t) t]
  have bound : ∀ x y, pairing2 (d.toFiltration3 x) z ≤ pairing2 (d.toFiltration3 y) z + norm2 z * dist y x := fun x y => by
    have := d.lipschitz_one_transfer.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [inner_comm, inner_comm (d.toFiltration3 y)]
    nlinarith [inner_sub_le_norm_mul_dist z (d.toFiltration3 x) (d.toFiltration3 y), dist_comm x y]
  have q : norm2 z * (J * (ε / (norm2 z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hIndexJ⟩, Finset.mem_univ _⟩ fun (i : Fin J) _ =>
    hn ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by exact_mod_cast hIndexJ)).2 (by exact_mod_cast i.2)⟩
  have hs := Finset.sum_le_sum fun (i : Fin J) (_ : i ∈ Finset.univ) =>
    bound (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)) (ξ.gradedJetSpace j s (c i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, perm] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  linarith [mul_le_mul_of_nonneg_left hsum n0]
end AuxiliaryTheory.PrimeCoordinates
