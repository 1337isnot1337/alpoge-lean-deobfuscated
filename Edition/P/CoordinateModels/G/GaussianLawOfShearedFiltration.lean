/- Reading edition
Identifies the coupled cell decomposition measure as a product of centered Gaussians via
Gram computations on zeta vectors, then proves meet volume bounds and packages the
interpolating geometric point structure.
-/

module

public import P.CoordinateModels.S.ShearedFiltrationCellDecomposition
import P.CoordinateModels.G.GaussianTailAndRegression
import P.CoordinateModels.S.SplitBlockLineSubmodules
import P.CoordinateModels.F.FrameLevelWeightGram
import P.Auxiliary.D.DimensionPreservingHomTransfer
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

private theorem cell_split_step_of_opposite {Ω L : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : MeasureLattice Ω L)
    {x x' : Filtration2 L} (o : Filtration2.IsOpposite x x') (h : ∀ F, MeasurableSet F → Filtration2.IsCellSplit x x' (C.cell F))
    (c : ℝ) : C.IsCellSplit (x.step c) := by
  have k : ∀ f : Lp ℝ 2 C.ν, pairing2 x (C.level2 f) + pairing2 x' (C.level2 f) = 0 := fun f => by
    rw [inner_comm x, inner_comm x']
    exact (o.compatible_iff_inner_add_eq_zero _).1 fun a =>
      h _ ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici)
  refine (C.isCellSplit_iff _).2 fun f => ((C.filtration_neg_pair f).compatible_iff_inner_add_eq_zero x).2 ?_ c
  linarith [k f, k (-f), (C.filtration_neg_pair f).inner_add_inner_nonpos x, (C.filtration_neg_pair f).inner_add_inner_nonpos x']
namespace GaussianFiltrationData
open FrameEstimates
variable (d : GaussianFiltrationData ζ κ j E)

private theorem transfer_first_line_eq_zeta (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0) i)) = ζ E (levelWeight2 n (β, false) i) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [levelWeight_zero, zeta_zero h d.exists_uniform_multiplier_of_lifts, linearCombo, Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_smul,
      Submodule.span_zero_singleton, (d.b.X β).additionLawsExistIff.bot]
    exact FiniteRankModel.isoTransfer_zero _ _
  · have := d.b.shiftValue β 0 ⟨i, (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)⟩
      (Nat.le_of_succ_le_succ hi)
    simp only [reduce2, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at this
    exact this.trans (zeta_levelWeight_succ h d.exists_uniform_multiplier_of_lifts (β, false) ⟨i, _⟩).symm
private theorem transfer_second_line_eq_zeta (β : σ) {i : ℕ} (hi : i ≤ j β) :
    mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 1) (i + 1))) = ζ E (levelWeight2 n (β, true) (i + 1)) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  exact (d.b.unitValue β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (zeta_levelWeight_succ h d.exists_uniform_multiplier_of_lifts (β, true) ⟨i, _⟩).symm
private theorem translated_up_eq_transfer_line (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.shearedGrading β z).up = mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0 + z • basisVector 1) (j β + 1))) :=
  congrArg (mapFilt (d.b.size2 β)) ((d.b.X β).slope_grading_up z)
private theorem zero_up_eq_transfer_first_line (β : σ) :
    (d.shearedGrading β 0).up = mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0) (j β + 1))) := by
  rw [translated_up_eq_transfer_line, zero_smul, add_zero]
private def pairedGrading : σ × Bool → GradingRep W.M
  | (β, false) => d.shearedGrading β 0
  | (β, true) => d.secondGrading β

private def flattenedMeasureLattice : MeasureLattice (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.comap2 (flat σ) (flat σ).measurable

private theorem exists_coordinate_lp_representation : ∃ f : σ × Bool → Lp ℝ 2 d.flattenedMeasureLattice.ν,
    (∀ q, f q =ᵐ[d.flattenedMeasureLattice.ν] fun x => x q) ∧ ∀ q, d.flattenedMeasureLattice.level2 (f q) = ζ E (levelWeight2 n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.flattenedMeasureLattice.cell {x | a ≤ x q} = (ζ E (levelWeight2 n q (j q.1 + 1))).step a := by
    rintro ⟨β, _ | _⟩ a
    · rw [← d.transfer_first_line_eq_zeta β le_rfl, ← d.zero_up_eq_transfer_first_line]
      exact d.roundedOppositePair_C.cell_up_fst β a
    · rw [← d.transfer_second_line_eq_zeta β le_rfl]
      exact d.roundedOppositePair_C.cell_up_snd β a
  have mem : ∀ q, MemLp (fun x : σ × Bool → ℝ => x q) 2 d.flattenedMeasureLattice.ν := fun q =>
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply q).aemeasurable).1
      ((Filtration2.extendedGroupLaw_eq_of_tail _ fun a =>
        (map_measureReal_apply (measurable_pi_apply q) measurableSet_Ici).trans
        ((d.flattenedMeasureLattice.valCell _ (measurable_pi_apply q measurableSet_Ici)).symm.trans
          (congrArg val (cells q a)))) ▸ Filtration2.memLp_two_id2 _)
  exact ⟨fun q => (mem q).toLp _, fun q => (mem q).coeFn_toLp, fun q => Filtration2.ext (funext fun a =>
    (d.flattenedMeasureLattice.step_level_relation _ (measurable_pi_apply q) (mem q).coeFn_toLp a).trans (cells q a))⟩
include d in
private theorem matched_generated_coord_combination (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    MatchedGenerated (b • ζ E w ⊞₂ coneSum Finset.univ fun q => a q • ζ E (levelWeight2 n q (j q.1 + 1))) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  simpa [h.add _ _ _ d.exists_uniform_multiplier_of_lifts, h.smul _ _ _ d.exists_uniform_multiplier_of_lifts, zeta_finset_sum h d.exists_uniform_multiplier_of_lifts] using
    d.ex.normal E (b • w + ∑ q, a q • levelWeight2 n q (j q.1 + 1)) d.exists_uniform_multiplier_of_lifts
include d in
private theorem gram_coordinate_filtrations (q q' : σ × Bool) :
    pairing2 (ζ E (levelWeight2 n q (j q.1 + 1))) (ζ E (levelWeight2 n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts q q' (d.lt q.1) (d.lt q'.1)]
  split_ifs with e <;> simp [e]
private theorem flat_measure_eq_gaussian_product :
    d.flattenedMeasureLattice.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, hx⟩ := d.exists_coordinate_lp_representation
  rw [law_eq_pi_gaussian d.flattenedMeasureLattice hf hx (fun a => by simpa using d.matched_generated_coord_combination 0 a 0)
    fun q q' e => by rw [d.gram_coordinate_filtrations, if_neg e]]
  simp only [← inner_self, d.gram_coordinate_filtrations, if_true]
theorem extendedGroupLaw : d.C.ν = coordinateFamily j κ := by
  rw [← (flat σ).map_symm_map (μ := coordinateFamily j κ), map_flat_eq_pi_gaussianReal, ← d.flat_measure_eq_gaussian_product]
  exact (flat σ).map_symm_map.symm
theorem shifted_step_split_sum_cell (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (lowerUnit ⁻¹' F) ⊔
        (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (lowerUnit ⁻¹' F)ᶜ := by
  rw [d.shearedFiltration_single_left]
  exact cell_split_step_of_opposite (d.C.comap2 lowerUnit measurable_coordSum) (d.shearedGrading β _).of_equiv2
    (fun _ => d.sheared_split_coord_sum_cell β _) c F hF
def mixedFiltration (β : σ) : W.M.F :=
  mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0) (j β)) ⊞₂ (d.b.X β).ζ (linearCombo (basisVector 1) 1))
private theorem mixedFiltration_eq_transfer (β : σ) : d.mixedFiltration β = mapFilt (d.b.size2 β) ((d.b.X β).ζ (splitBlock p (j β))) := by
  rw [mixedFiltration, zeta_split_block_eq_sum (d.b.X β).additionLawsExistIff.toIsModularEmbedding]
theorem zero_add_shift_eq_mixed_add_zero (β : σ) : (d.shearedGrading β 0).up ⊞₂ (d.shearedGrading β (p ^ j β)).up = d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up := by
  rw [zero_up_eq_transfer_first_line, translated_up_eq_transfer_line, mixedFiltration_eq_transfer, ← FiniteRankModel.isoTransfer_add, ← FiniteRankModel.isoTransfer_add, zeta_sheared_pair_eq (d.b.X β).additionLawsExistIff.toIsModularEmbedding]
private theorem coordinate_pair_cancels_mixed (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    Filtration2.CancelsOnSteps (mapFilt (d.b.size2 β') ((d.b.X β').ζ (linearCombo (basisVector l) (j β' + 1))))
      (mapFilt (d.b.size2 β') ((d.b.X β').ζ (hyp 1 l))) (d.mixedFiltration β) := by
  have additionLawsExistIff := (d.b.X β').additionLawsExistIff.toIsModularEmbedding
  have o : Filtration2.IsOpposite ((d.b.X β').ζ (linearCombo (basisVector l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    linePoint_full (p := p) (basisVector l) ▸ (additionLawsExistIff.span_hyp_filtration_relation 1).of_equiv2 l
  rw [mixedFiltration_eq_transfer]
  rcases eq_or_ne β β' with rfl | ne
  · exact FiniteRankModel.mapFiltration_cancelsOnSteps_iff _ _ o (line_cancels_on_steps additionLawsExistIff hl)
  · refine ((FiniteRankModel.isoTransfer_equiv _ _ o).compatible_iff_inner_add_eq_zero _).2 ?_
    rw [d.b.trace_zero_on_real_span β β' _ _ ne (.inl split_block_fg) (.inl (linePoint_fg _ _)),
      d.b.trace_zero_on_real_span β β' _ _ ne (.inl split_block_fg) (.inr (cofinite_hyp _ _)), add_zero]
theorem mixed_step_cell_split (β : σ) (a : ℝ) : d.C.IsCellSplit ((d.mixedFiltration β).step a) :=
  d.roundedOppositePair_C.eval_pairing_cancels _ fun β' =>
    ⟨by rw [GradingRep.IsCellSplit, zero_up_eq_transfer_first_line]; exact d.coordinate_pair_cancels_mixed β β' (.inl rfl) a,
      d.coordinate_pair_cancels_mixed β β' (.inr rfl) a⟩
private def combinedWeight (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  levelWeight2 n (β, false) (j β) + levelWeight2 n (β, true) 1 + levelWeight2 n (β, false) (j β + 1)

private theorem mixed_add_zero_eq_zeta (β : σ) : d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up = ζ E (combinedWeight n j β) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [combinedWeight, h.add _ _ _ d.exists_uniform_multiplier_of_lifts, h.add _ _ _ d.exists_uniform_multiplier_of_lifts, ← d.transfer_first_line_eq_zeta β (Nat.le_succ _),
    ← d.transfer_first_line_eq_zeta β le_rfl, ← d.transfer_second_line_eq_zeta β (Nat.zero_le _), mixedFiltration, d.zero_up_eq_transfer_first_line]
  exact congrArg (· ⊞₂ _) (FiniteRankModel.isoTransfer_add _ _ _ _)
private theorem step_is_cell_split (β : σ) (a : ℝ) : d.flattenedMeasureLattice.IsCellSplit ((ζ E (combinedWeight n j β)).step a) :=
    fun F hF => by
  refine ((d.C.isCellSplit_iff _).2 fun f => ?_) _ ((flat σ).measurable hF)
  rw [← d.mixed_add_zero_eq_zeta]
  refine (d.C.filtration_neg_pair f).step_is_cell_split (fun b => (d.C.isCellSplit_iff _).1 (d.mixed_step_cell_split β b) f)
    (fun b => ?_) a
  rw [← d.roundedOppositePair_C.cell_up_fst]
  exact (d.C.isCellSplit_iff _).1
    (d.C.cell_isCellSplit (measurableSet_le measurable_const (by fun_prop))) f
private def regressionCoeffs (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem regressionCoeffs_dot (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, regressionCoeffs j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp [regressionCoeffs, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  field_simp
  ring
include d in
private theorem gram_prefix_combinedWeight (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    pairing2 (ζ E (levelWeight2 n q i)) (ζ E (combinedWeight n j β)) = (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
      (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [combinedWeight, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi this.le,
    gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi (by omega), gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi this]
include d in
private theorem gram_coord_eq_regression_mul_var (β : σ) (q : σ × Bool) :
    pairing2 (ζ E (levelWeight2 n q (j q.1 + 1))) (ζ E (combinedWeight n j β)) = regressionCoeffs j β q * ((j q.1 + 1) * κ) := by
  rw [d.gram_prefix_combinedWeight β q (d.lt q.1)]
  rcases q with ⟨β', _ | _⟩ <;> by_cases e : β' = β
  all_goals first | (subst e; simp [regressionCoeffs] <;> field_simp <;> ring) | simp [regressionCoeffs, e, Pi.single_apply]
include d in
private theorem combinedWeight_norm_sq (β : σ) : norm2 (ζ E (combinedWeight n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [← inner_self]
  nth_rw 2 [combinedWeight]
  rw [gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, inner_comm, d.gram_prefix_combinedWeight β _ this.le, inner_comm,
    d.gram_prefix_combinedWeight β _ (by omega), inner_comm, d.gram_prefix_combinedWeight β _ this]
  simp
  ring
private theorem regression_variance_sum (β : σ) :
    ∑ q, regressionCoeffs j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  rw [Fintype.sum_eq_add (β, false) (β, true) (by simp) fun q hq => by
    simp [regressionCoeffs, Pi.single_apply, hq.1, hq.2]]
  simp [regressionCoeffs]
  field_simp
  ring
theorem meet2 (β : σ) (A : Set (logT σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    size2 (d.C.cell A ⊓ (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  have hκ := d.ex.pos
  have hj : (j β : ℝ) / (j β + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  obtain ⟨f, hf, hx⟩ := d.exists_coordinate_lp_representation
  obtain ⟨μ, _, fst, hSecondMarginal, law⟩ := exists_joint_gaussian d.flattenedMeasureLattice hf hx (d.step_is_cell_split β) (d.matched_generated_coord_combination _)
  have hA' := (flat σ).symm.measurable hA
  have pre : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have key := gaussian_prod_Ici_le μ (v := fun q => (j q.1 + 1) * κ) (r := regressionCoeffs j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [regression_variance_sum]; exact sub_le_self _ (by positivity)) (by positivity)
    (by rw [regression_variance_sum]; nlinarith [mul_le_mul_of_nonneg_left hj hκ.le]) (fun c b => by
      rw [law, d.combinedWeight_norm_sq]
      congr 2
      simp [d.gram_coordinate_filtrations, d.gram_coord_eq_regression_mul_var, mul_ite, _root_.sq]) hA' hs (a := a + a')
    fun q hq => by rw [regressionCoeffs_dot]; exact (h _ hq).2
  rw [← FiniteRankModel.val_eq_dim]
  refine le_trans (Filtration2.val_mono (le_inf (inf_le_left.trans (congrArg d.C.cell pre).ge) ?_))
    ((hSecondMarginal _ _ hA').symm.le.trans (key.trans_eq ?_))
  · rw [d.shearedFiltration_single_left, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, ← d.mixed_add_zero_eq_zeta, ← d.zero_add_shift_eq_mixed_add_zero]
    refine le_trans (inf_le_inf_right _ ?_) (Filtration2.inf_step_le_box_step_add _ _ a a')
    rw [← d.roundedOppositePair_C.cell_up_fst]
    exact d.C.cell_mono_ae hA (measurableSet_le measurable_const (by fun_prop))
      (ae_of_all _ fun ω hω => (h ω hω).1)
  · rw [fst, show 2 * (2 * κ) = 4 * κ by ring]
    exact congrArg _ ((map_measureReal_apply (flat σ).measurable hA').trans (congrArg _ pre))
def interp : GeometricPoint2 p W.M j κ where
  C := d.C
  law := d.extendedGroupLaw
  Y z s t := (shearedFiltration ζ j E z s t).step
  zero_eq_cell := d.zero_shear_step_eq_cell
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.perm_apply_eq_of_fixes_torsion z h)
  move := d.move
  shifted_step_split_sum_cell := d.shifted_step_split_sum_cell
  meet := d.meet2
end GaussianFiltrationData

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
