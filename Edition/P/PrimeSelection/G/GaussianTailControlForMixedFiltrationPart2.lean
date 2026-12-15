/- Reading edition
Constructs a tail-controlled point from Gaussian filtration data by computing Gram
pairings of level vectors, showing mixed steps split cells, and bounding cell
intersections by a Gaussian tail exp(−s²/4κ).
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2
import P.CoordinateModels.G.GaussianGeometricPointFromFiltrations
import P.CoordinateModels.G.GaussianResidualAndTailBounds
import P.CoordinateModels.S.ShearedLineBlockDecomposition
import P.CoordinateModels.F.FrameCoordinateGramFormula
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.FrameEstimates

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

section Auxiliary22
variable (d : GaussianFiltrationData ζ κ j E)

private theorem mapFilt_linePoint_false (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0) i)) = ζ E (levelWeight2 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [linePoint_zero, (d.b.X β).additionLawsExistIff.bot, levelWeight_zero, zeta_zero h d.exists_uniform_multiplier_of_lifts, mapFilt, FiniteRankModel.isoTransfer_zero]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [zeta_levelWeight_succ h d.exists_uniform_multiplier_of_lifts _ ⟨i, lt⟩, reduce2] using
      d.b.shiftValue β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem mapFilt_linePoint_true (β : σ) {i : ℕ} (hi : i ≤ j β) :
    mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 1) (i + 1))) = ζ E (levelWeight2 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.unitValue β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (zeta_levelWeight_succ h d.exists_uniform_multiplier_of_lifts (β, true) ⟨i, _⟩).symm

private theorem shearedGrading_up_eq (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.shearedGrading β z).up = mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0 + z • basisVector 1) (j β + 1))) :=
  congrArg (mapFilt (d.b.size2 β)) ((d.b.X β).slope_grading_up z)

private theorem shearedGrading_zero_up (β : σ) :
    (d.shearedGrading β 0).up = mapFilt (d.b.size2 β) ((d.b.X β).ζ (linearCombo (basisVector 0) (j β + 1))) := by
  rw [shearedGrading_up_eq, _root_.zero_smul, add_zero]

private def flagGrading : σ × Bool → AuxiliaryTheory.CoordinateModels.GradingRep W.M
  | (β, false) => d.shearedGrading β 0
  | (β, true) => d.secondGrading β

private theorem flagGrading_up_eq_zeta : ∀ q, (flagGrading d q).up = ζ E (levelWeight2 n q (j q.1 + 1))
  | (β, false) => (shearedGrading_zero_up d β).trans (mapFilt_linePoint_false d β le_rfl)
  | (β, true) => mapFilt_linePoint_true d β le_rfl

private def flatLatticeMeasure : MeasureLattice (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.comap2 (flat σ) (flat σ).measurable

private theorem exists_coord_lp_reps : ∃ f : σ × Bool → Lp ℝ 2 (flatLatticeMeasure d).ν,
    (∀ q, f q =ᵐ[(flatLatticeMeasure d).ν] fun x => x q) ∧
      ∀ q, (flatLatticeMeasure d).level2 (f q) = ζ E (levelWeight2 n q (j q.1 + 1)) := by
  have cells : ∀ q a, (flatLatticeMeasure d).cell {x | a ≤ x q} = (flagGrading d q).up.step a ∧
      (flatLatticeMeasure d).cell {x | a ≤ -x q} = (flagGrading d q).down2.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.roundedOppositePair_C.cell_up_fst β a, d.roundedOppositePair_C.cell_down_fst β a⟩
    · exact ⟨d.roundedOppositePair_C.cell_up_snd β a, d.roundedOppositePair_C.cellStep β a⟩
  choose f hf level2 _ using Filtration2.exists_lp_coordinate_of_cells (flatLatticeMeasure d) cells
  exact ⟨f, hf, fun q => (level2 q).trans (flagGrading_up_eq_zeta d q)⟩

include d in
private theorem matched_generated_combo (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    MatchedGenerated (b • ζ E w ⊞₂ coneSum Finset.univ fun q => a q • ζ E (levelWeight2 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.exists_uniform_multiplier_of_lifts, ← zeta_finset_sum h d.exists_uniform_multiplier_of_lifts, ← h.add E _ _ d.exists_uniform_multiplier_of_lifts]
  exact d.ex.normal E _ d.exists_uniform_multiplier_of_lifts

include d in
private theorem gram_levelZeta_orthogonal (q q' : σ × Bool) :
    pairing2 (ζ E (levelWeight2 n q (j q.1 + 1))) (ζ E (levelWeight2 n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private def combinedLevelWeight (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  levelWeight2 n (β, false) (j β) + levelWeight2 n (β, true) 1 + levelWeight2 n (β, false) (j β + 1)

private theorem mixed_add_sheared_eq_zeta (β : σ) : d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up = ζ E (combinedLevelWeight n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [GaussianFiltrationData.mixedFiltration, mapFilt, FiniteRankModel.isoTransfer_add, combinedLevelWeight, h.add E _ _ d.exists_uniform_multiplier_of_lifts, h.add E _ _ d.exists_uniform_multiplier_of_lifts,
    ← mapFilt_linePoint_false d β (j β).le_succ, ← mapFilt_linePoint_true d β (Nat.zero_le _),
    ← mapFilt_linePoint_false d β le_rfl, shearedGrading_zero_up]

private theorem zeta_combined_step_property (β : σ) (a : ℝ) :
    (flatLatticeMeasure d).IsCellSplit ((ζ E (combinedLevelWeight n j β)).step a) := fun F hF => by
  obtain ⟨f, -, level2⟩ := exists_coord_lp_reps d
  rw [← mixed_add_sheared_eq_zeta d, show (d.shearedGrading β 0).up = _ from flagGrading_up_eq_zeta d (β, false), ← level2]
  exact ((flatLatticeMeasure d).add_assoc_split (fun b G hG => d.mixed_step_cell_split β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

private def tailCoeffs (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem tailCoeffs_dot_eq (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, tailCoeffs j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [tailCoeffs, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem gram_levelZeta_combined (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    pairing2 (ζ E (levelWeight2 n q i)) (ζ E (combinedLevelWeight n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [combinedLevelWeight, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi (d.lt β).le,
    gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), gram_zeta_levelWeight h d.exists_uniform_multiplier_of_lifts _ _ hi (d.lt β)]

include d in
private theorem gram_topZeta_combined (β : σ) (q : σ × Bool) :
    pairing2 (ζ E (levelWeight2 n q (j q.1 + 1))) (ζ E (combinedLevelWeight n j β)) =
      tailCoeffs j β q * ((j q.1 + 1) * κ) := by
  rw [gram_levelZeta_combined d β q (d.lt _), tailCoeffs, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem combined_norm_sq (β : σ) : norm2 (ζ E (combinedLevelWeight n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← inner_self]
  nth_rw 2 [combinedLevelWeight]
  rw [gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts, gram_zeta_add_right h d.exists_uniform_multiplier_of_lifts]
  simp only [inner_comm (ζ E (combinedLevelWeight n j β))]
  rw [gram_levelZeta_combined d β _ (d.lt β).le, gram_levelZeta_combined d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    gram_levelZeta_combined d β _ (d.lt β)]
  simp
  ring

private theorem tailCoeffs_weighted_sq_sum (β : σ) :
    ∑ q, tailCoeffs j β q ^ 2 * ((j q.1 + 1) * κ) =
      (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, tailCoeffs_dot_eq]
  simp [tailCoeffs]
  field_simp
  ring

private theorem mixedStep_isCellSplit (β : σ) (c : ℝ) :
    d.C.IsCellSplit ((d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up).step c) := fun F hF => by
  have h := zeta_combined_step_property d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← mixed_add_sheared_eq_zeta d] at h

private theorem cell_inf_step_le_mixed (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (shearedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up).step (c + c') := by
  rw [d.shearedFiltration_single_left, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.roundedOppositePair_C.cell_up_fst, ← d.zero_add_shift_eq_mixed_add_zero]
  exact Filtration2.inf_step_le_box_step_add _ _ c c'

private theorem cell_inf_step_gaussian_bound (β : σ) (A : Set (logT σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    size2 (d.C.cell A ⊓ (d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, level2⟩ := exists_coord_lp_reps d
  obtain ⟨μ, _, fst, hSnd, law⟩ :=
    exists_joint_gaussian (flatLatticeMeasure d) hf level2 (zeta_combined_step_property d β) (matched_generated_combo d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have hRatioBounds : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := gaussian_prod_Ici_le μ (v := fun q => (j q.1 + 1) * κ) (r := tailCoeffs j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [tailCoeffs_weighted_sq_sum]; nlinarith [hRatioBounds.1]) (by positivity)
    (by rw [tailCoeffs_weighted_sq_sum]; nlinarith [hRatioBounds.2])
    (fun c b => by simpa only [gram_levelZeta_orthogonal d, gram_topZeta_combined d, combined_norm_sq d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' hs (a := c) fun x hx => by rw [tailCoeffs_dot_eq]; exact h _ hx
  rw [hSnd _ _ hA', fst, show (flatLatticeMeasure d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (flatLatticeMeasure d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [mixed_add_sheared_eq_zeta d]
  exact tail

end Auxiliary22

theorem extendWithThresholds : tailPointExists := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.interp with
    Ξ := fun β c => (d.mixedFiltration β ⊞₂ (d.shearedGrading β 0).up).step c
    eval_pairing_cancels := mixedStep_isCellSplit d
    inf_le := cell_inf_step_le_mixed d
    tail := fun β A c s hA hs h => cell_inf_step_gaussian_bound d β A c s hA hs h }, rfl⟩

end ArithmeticCore.PrimeBounds
