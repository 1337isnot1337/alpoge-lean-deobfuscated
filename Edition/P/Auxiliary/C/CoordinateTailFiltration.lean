/- Reading edition
Constructs probability filtrations from coordinate submodules by proving monotonicity,
left continuity, endpoint limits, and integrability using exponential estimates for both
tails.
-/

module

public import P.Auxiliary.D.DirectionalCutsAndFiniteApproximation
public import P.AdditionalResults.P.PairedImportBundleE
public import P.Auxiliary.V.ValuedLatticeDistanceLemmas
public import P.Auxiliary.F.FiltrationDistributionRigidity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.CoordinateFiltrations

section len
variable {M : StrictMeasuredSystem.{0} ℚ}

theorem rel_sup_add_rel_inf {A B K : M.toSubmoduleModel.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left : A ⊓ B ≤ A), M.rel_sup_left, M.rel_refl]
  ring

theorem rel_sup_le_add2 (A B S : M.toSubmoduleModel.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  refine (M.rel_triangle _ (S ⊔ B) _).trans (add_le_add (M.rel_sup_le A S B) ?_)
  rw [M.rel_sup_left_comm]

variable {A B S T : M.toSubmoduleModel.Sub Unit} (W : IntervalDimensionModel M A B)

theorem rel_read_eq (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.rel_read_eq Unit S T (by rwa [SubmoduleModel.Sub.pow_unit]) (by rwa [SubmoduleModel.Sub.pow_unit]) (by rwa [SubmoduleModel.Sub.pow_unit])
    (by rwa [SubmoduleModel.Sub.pow_unit])

theorem read_inf_eq (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.read_inf_eq Unit S T (by rwa [SubmoduleModel.Sub.pow_unit]) (by rwa [SubmoduleModel.Sub.pow_unit]) (by rwa [SubmoduleModel.Sub.pow_unit])
    (by rwa [SubmoduleModel.Sub.pow_unit])

theorem val_read_eq_rel (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have bot : W.read Unit B = ⊥ := by simpa only [SubmoduleModel.Sub.pow_unit] using W.read_pow_bot Unit
  rw [FiniteRankModel.val_eq_dim, FiniteRankModel.size2, ← bot, rel_read_eq W hS hS' le_rfl (hS.trans hS')]

theorem mass_eq_rel (h : B ≤ A) : mass2 (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top : W.read Unit A = ⊤ := by simpa only [SubmoduleModel.Sub.pow_unit] using W.read_pow_top Unit
  rw [mass2, ← top, val_read_eq_rel W h le_rfl]

theorem le_of_read_le (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← rel_read_eq W hS hS' hT hT', W.N.rel_eq_zero_of_le h])

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixRank E E}

section order
variable (ρ : RankRealization r)

theorem base_le_coordinate (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.coordinateSubmodule e b a :=
  (ρ.isGLB_ray_cut _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem coordinate_le_scaled_sup_base (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.coordinateSubmodule e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [upperRay] using (ρ.isGLB_ray_cut ⟨0, 0⟩ (upperRay 0 e) c b).1 ⟨y, hy, rfl⟩

theorem coordinate_le_const_sup_base (e : E) (b c : ℝ) : ρ.coordinateSubmodule e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using coordinate_le_scaled_sup_base ρ e b c le_rfl

theorem coordinate_le_vector_sup_base (e : E) (b c : ℝ) : ρ.coordinateSubmodule e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using coordinate_le_scaled_sup_base ρ e b (c + b) zero_le_one

theorem coordinate_mono (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.coordinateSubmodule e b ⟨0, c⟩ ≤ ρ.coordinateSubmodule e b' ⟨0, c'⟩ :=
  ρ.ray_cut_mono_height_antitone_slope _ _ hc hb

theorem coordinate_pos_smul (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) : ρ.coordinateSubmodule (y • e) (y * b) ⟨0, c⟩ = ρ.coordinateSubmodule e b ⟨0, c⟩ := by
  refine (ρ.isGLB_ray_cut _ _ _ _).unique ?_
  convert ρ.isGLB_ray_cut ⟨0, 0⟩ (upperRay 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by simp only [upperRay, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    simp only [upperRay, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']

def coordinateTail (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem coordinate_tail_nonneg (e : E) (b : ℝ) : 0 ≤ coordinateTail ρ e b := ENNReal.toReal_nonneg

abbrev UnitIntervalModel : Type 1 := IntervalDimensionModel ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : IsGaussianRank r) (ρ : RankRealization r)
include h

theorem rel_vector_sup_base (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_sup_left, ρ.rel_U_K_eq_one, h.one_eq_exp, sub_zero, sub_zero]

theorem rel_unit_interval_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [rel_vector_sup_base h]

theorem nonempty_unit_interval_model : Nonempty (UnitIntervalModel ρ) := nonempty_interval_dimension_model _ _ _ le_sup_right (by simp [rel_unit_interval_eq_one h])

theorem rel_coordinate_submodule_ne_top (e : E) (b c : ℝ) : ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [rel_vector_sup_base h]; exact ENNReal.ofReal_ne_top) (ρ.M.rel_mono_left (coordinate_le_const_sup_base ρ e b c) _)

theorem ofReal_coordinate_tail (e : E) (b : ℝ) : ENNReal.ofReal (coordinateTail ρ e b) = ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (rel_coordinate_submodule_ne_top h ρ e b 0)

theorem coordinate_tail_antitone (e : E) : Antitone (coordinateTail ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (rel_coordinate_submodule_ne_top h ρ e _ 0) (ρ.M.rel_mono_left (coordinate_mono ρ e le_rfl hb) _)

theorem coordinate_tail_le_one (e : E) (b : ℝ) : coordinateTail ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_unit_interval_eq_one h ρ]
  exact ρ.M.rel_mono_left (coordinate_le_const_sup_base ρ _ _ _) _

theorem coordinate_mass_le_exp (e : E) (b : ℝ) : coordinateTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have := ρ.M.rel_mono_left (coordinate_le_vector_sup_base ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, rel_vector_sup_base h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

private theorem opposite_tail_sum_eq (e : E) (b b' : ℝ) : coordinateTail ρ e b + coordinateTail ρ (-e) b' =
    (ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩ ⊔ ρ.coordinateSubmodule (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩ ⊓ ρ.coordinateSubmodule (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [rel_sup_add_rel_inf (base_le_coordinate ρ _ _ _) (base_le_coordinate ρ _ _ _),
    ENNReal.toReal_add (rel_coordinate_submodule_ne_top h ρ _ _ _) (rel_coordinate_submodule_ne_top h ρ _ _ _), coordinateTail, coordinateTail]

theorem one_le_opposite_tail_sum (e : E) (b : ℝ) : 1 ≤ coordinateTail ρ e b + coordinateTail ρ (-e) (-b) := by
  rw [opposite_tail_sum_eq h, h.coordinate_submodule_sup, rel_unit_interval_eq_one h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (rel_coordinate_submodule_ne_top h ρ _ _ _) (ρ.M.rel_mono_left inf_le_left _))]
  simp

theorem separated_tail_sum_le_one (e : E) {b b' : ℝ} (hb : b' < b) : coordinateTail ρ e b + coordinateTail ρ (-e) (-b') ≤ 1 := by
  have indep : ρ.coordinateSubmodule e b ⟨0, 0⟩ ⊓ ρ.coordinateSubmodule (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.inf_opposite_cut_sups_le_base ρ e hb (fun _ : Unit => ⟨0, 0⟩) (fun _ : Unit => ⟨0, 0⟩)
  rw [opposite_tail_sum_eq h, ρ.M.rel_eq_zero_of_le indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_unit_interval_eq_one h ρ]
  exact ρ.M.rel_mono_left (sup_le (coordinate_le_const_sup_base ρ _ _ _) (coordinate_le_const_sup_base ρ _ _ _)) _

theorem one_sub_tail_le_exp (e : E) (b : ℝ) : 1 - coordinateTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have h₁ := one_le_opposite_tail_sum h ρ e b
  have h₂ := coordinate_mass_le_exp h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith

variable {ρ} (W : UnitIntervalModel ρ)

theorem unit_interval_mass_eq_one : mass2 (W.N.Sub Unit) = 1 := by rw [mass_eq_rel W le_sup_right, rel_unit_interval_eq_one h, ENNReal.toReal_one]

omit h in
theorem val_read_coordinate_eq_tail (e : E) (b : ℝ) : val (W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩)) = coordinateTail ρ e b :=
  val_read_eq_rel W (base_le_coordinate ρ _ _ _) (coordinate_le_const_sup_base ρ _ _ _)

omit h in
private theorem read_coordinate_antitone (e : E) : Antitone fun b => W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (coordinate_mono ρ e le_rfl hb)

private theorem read_coordinate_eq_iInf_left (e : E) (b : ℝ) :
    W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.coordinateSubmodule e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => read_coordinate_antitone W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.coordinateSubmodule e b' ⟨0, 0⟩))
  rw [SubmoduleModel.Sub.pow_unit] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.isGLB_ray_cut_of_smaller_slopes h.symmetry2 _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact le_of_read_le W hS hS' (base_le_coordinate ρ e b' ⟨0, 0⟩) (coordinate_le_const_sup_base ρ _ _ _) (eq ▸ iInf₂_le b' hb)

private theorem iSup_read_coordinate_eq_top (e : E) : ⨆ b, W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) = ⊤ := by
  refine CompleteValuedLattice.eq_top_of_mass_le_val ?_
  have lim : Tendsto (fun b => 1 - Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_sub 1
  rw [unit_interval_mass_eq_one h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (ValuedLattice.val_mono3 (le_iSup _ b))
  rw [val_read_coordinate_eq_tail]
  linarith [one_sub_tail_le_exp h ρ e b]

private theorem iInf_read_coordinate_eq_bot (e : E) : ⨅ b, W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) = ⊥ := by
  refine CompleteValuedLattice.eq_bot_of_val_nonpos2 ?_
  have lim : Tendsto (fun b => Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2 / 2))
  refine ge_of_tendsto' lim fun b => le_trans (ValuedLattice.val_mono3 (iInf_le _ b)) ?_
  rw [val_read_coordinate_eq_tail]
  exact coordinate_mass_le_exp h ρ e b

omit h in
private theorem integrableOn_mul_exp_neg (C : ℝ) : IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring

private theorem integrableOn_mul_tail_pos (e : E) : IntegrableOn (fun a => a * coordinateTail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_mul_exp_neg (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (coordinate_tail_antitone h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (coordinate_tail_nonneg ρ e a))]
  exact mul_le_mul_of_nonneg_left (coordinate_mass_le_exp h ρ e a) (le_of_lt ha)

private theorem integrableOn_mul_one_sub_tail_neg (e : E) : IntegrableOn (fun a => a * (1 - coordinateTail ρ e a)) (Iio 0) := by
  have int : IntegrableOn (fun a : ℝ => -a * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp a)) (Iio 0) := by
    simpa using (integrableOn_mul_exp_neg (Real.exp (‖e‖ ^ 2 / 2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((coordinate_tail_antitone h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (coordinate_tail_le_one h ρ e a))]
  exact mul_le_mul_of_nonneg_left (one_sub_tail_le_exp h ρ e a) (neg_nonneg.2 (le_of_lt ha))

theorem is_filtration_read_coordinate (e : E) : IsFiltration fun b => W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) where
  anti := read_coordinate_antitone W e
  left := read_coordinate_eq_iInf_left h W e
  top := iSup_read_coordinate_eq_top h W e
  bot := iInf_read_coordinate_eq_bot h W e
  lowerIntegrable := by simpa only [val_read_coordinate_eq_tail] using integrableOn_mul_tail_pos h e
  upperIntegrable := by simpa only [val_read_coordinate_eq_tail, unit_interval_mass_eq_one h] using integrableOn_mul_one_sub_tail_neg h e

def importedProjectiveLevelBound (e : E) : Filtration2 (W.N.Sub Unit) := Filtration2.of_dist_le2 _ (is_filtration_read_coordinate h W e)

theorem step_eq_read_coordinate_submodule (e : E) (b : ℝ) : (importedProjectiveLevelBound h W e).step b = W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) := rfl

theorem measure_real_Ici_eq_tail (e : E) (b : ℝ) : (importedProjectiveLevelBound h W e).extendedGroupLaw.real (Ici b) = coordinateTail ρ e b := by
  rw [Filtration2.distribution_Ici, step_eq_read_coordinate_submodule, val_read_coordinate_eq_tail]

instance (e : E) : IsProbabilityMeasure (importedProjectiveLevelBound h W e).extendedGroupLaw :=
  isProbabilityMeasure_iff_real.2 (by rw [Filtration2.distribution_univ, unit_interval_mass_eq_one h])

instance (ξ η : E) : IsProbabilityMeasure (Filtration2.jointMeasure (importedProjectiveLevelBound h W ξ) (importedProjectiveLevelBound h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [Filtration2.jointMeasure_univ, unit_interval_mass_eq_one h])

end AuxiliaryTheory.PlanarValuation.CoordinateFiltrations
