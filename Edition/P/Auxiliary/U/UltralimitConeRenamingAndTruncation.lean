/- Reading edition
Constructs renaming and truncation maps on the rescaled ultralimit cone through Lipschitz
sequence maps, and proves representation, box, scaling and Gram compatibility plus closure
of the admissible subset.
-/

module

public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnessesPart2
public import P.Auxiliary.P.PrimeWindowDensityFilter
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.L.LambdaScaleAsymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone FiltrationApproximation
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
abbrev ambientCone := AuxiliaryTheory.EffectiveMixedShimuraModelForm.ambientCone R S.lam S.A
abbrev IsAdmissibleExtension := AuxiliaryTheory.EffectiveMixedShimuraModelForm.IsAdmissibleExtension S.d R S.lam
abbrev DegreeCompatible := AuxiliaryTheory.EffectiveMixedShimuraModelForm.DegreeCompatible S.d R S.lam
abbrev boundedStepSet := AuxiliaryTheory.EffectiveMixedShimuraModelForm.boundedStepSet S.d R S.lam
abbrev ShiftChainCondition := AuxiliaryTheory.EffectiveMixedShimuraModelForm.ShiftChainCondition S.d R S.lam
abbrev infimalHeight := AuxiliaryTheory.EffectiveMixedShimuraModelForm.infimalHeight S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := exists_ultrafilter_limit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem lipschitz_renaming (g : ProjectiveVarieties2) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y := by
  exact (isometry_smul _ (g i)).lipschitzWith
theorem actOn_zero (g : ProjectiveVarieties2) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by simp [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_zero]⟩
def renameCone (g : ProjectiveVarieties2) : S.ambientCone → S.ambientCone :=
  (MetricUltralimit.exists_hom_of_kernel_preserving (fun i y => g i • y) 1 (S.lipschitz_renaming g) (S.actOn_zero g)).choose
theorem lipschitz_truncate (a : ℝ≥0) (i : ℕ) :
    LipschitzWith 1 fun y : S.A.M.F => (y.truncate2 (a * S.lam i)).center2 := by
  exact .of_dist_le_mul fun x y =>
    (Filtration2.dist_truncation_le (mass_eq_one S.A) _ _).trans ((Filtration2.lipschitz_truncate (a * S.lam i)).dist_le_mul x y)
theorem centered_truncate_zero_bounded (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).truncate2 (a * S.lam i)).center2) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by rw [FiltrationApproximation.centered_truncate_zero_bounded, Filtration2.truncation_zero, dist_self, mul_zero]⟩
def truncateCone (a : ℝ≥0) : S.ambientCone → S.ambientCone :=
  (MetricUltralimit.exists_hom_of_kernel_preserving (fun i y => (y.truncate2 (a * S.lam i)).center2) 1 (S.lipschitz_truncate a) (S.centered_truncate_zero_bounded a)).choose

private abbrev ScaledSequenceSpace := BoundedUltralimitFamily R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem lipschitz_renameCone (g : ProjectiveVarieties2) : LipschitzWith 1 (S.renameCone g) := by
  exact (MetricUltralimit.exists_hom_of_kernel_preserving _ 1 (S.lipschitz_renaming g) (S.actOn_zero g)).choose_spec.1
private def ScaledSequenceSpace.map {S : FinitePlace2 R} (f : ℕ → S.A.M.F → S.A.M.F) (distBound2 : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.ScaledSequenceSpace) : S.ScaledSequenceSpace :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (distBound2 i).dist_le_mul (p.val i) 0)
      (abs_nonneg _)) hi⟩
private def ScaledSequenceSpace.modularAction {S : FinitePlace2 R} (g : ProjectiveVarieties2) : S.ScaledSequenceSpace → S.ScaledSequenceSpace :=
  ScaledSequenceSpace.map (fun i y => g i • y) (S.lipschitz_renaming g) fun i => S.A.toEquivariantModel.actOn_zero (g i)
private def ScaledSequenceSpace.truncate2 {S : FinitePlace2 R} (a : ℝ≥0) : S.ScaledSequenceSpace → S.ScaledSequenceSpace :=
  ScaledSequenceSpace.map (fun i y => (y.truncate2 (a * S.lam i)).center2) (S.lipschitz_truncate a) fun i => by
    rw [FiltrationApproximation.centered_truncate_zero_bounded, Filtration2.truncation_zero]

private theorem renameCone_mk (g : ProjectiveVarieties2) (p : S.ScaledSequenceSpace) : S.renameCone g (MetricUltralimit.mk p) = MetricUltralimit.mk (p.modularAction g) := by
  exact (MetricUltralimit.exists_hom_of_kernel_preserving _ 1 (S.lipschitz_renaming g) (S.actOn_zero g)).choose_spec.2 p _ fun _ => rfl
private theorem truncateCone_mk (a : ℝ≥0) (p : S.ScaledSequenceSpace) : S.truncateCone a (MetricUltralimit.mk p) = MetricUltralimit.mk (p.truncate2 a) := by
  exact (MetricUltralimit.exists_hom_of_kernel_preserving _ 1 (S.lipschitz_truncate a) (S.centered_truncate_zero_bounded a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.ambientCone} {y y' : ℕ → S.A.M.F}
private theorem ScaledSequenceSpace.tendsto_dist_ultraproduct (p q : S.ScaledSequenceSpace) :
    Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (MetricUltralimit.mk p) (MetricUltralimit.mk q))) := by
  exact (MetricUltralimit.tendsto_dist_ultraproduct p q).congr fun i => abs_inv_lambda_mul S i _
private theorem ScaledSequenceSpace.rep (p : S.ScaledSequenceSpace) (h : S.IsAdmissibleExtension y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    S.DegreeCompatible y (MetricUltralimit.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, MetricUltralimit.mk_eq_iff_scaled_dist_tendsto_zero.2 (e.congr fun i => (abs_inv_lambda_mul S i _).symm)⟩
  filter_upwards [hC, e.eventually (Iic_mem_nhds one_pos)] with i h₁ h₂
  rw [abs_inv_lambda_mul] at h₁ ⊢
  have := div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i))
    (Nat.cast_nonneg (S.lam i))
  rw [add_div] at this
  linarith
private theorem firstMoment_small_of_dist_small (h : (fun i => (y i).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine (h.add (isLittleO_lambda_of_div_tendsto S (squeeze_zero_norm (fun i => ?_) e))).congr_left
    fun i => add_sub_cancel _ _
  rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (Filtration2.abs_degree_sub_le_dist (mass_eq_one S.A) _ _) (Nat.cast_nonneg _)
private theorem tendsto_dist_div_lam_zero_of_bounded {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_div_lambda_of_bounded S (h.mono fun i hi => by rwa [abs_of_nonneg dist_nonneg])
private theorem ceil_mul_lam_isBigO_root (c : ℝ≥0) :
    (fun i => ((⌈(c : ℝ) * S.lam i⌉₊ : ℕ) : ℝ)) =O[(R.U : Filter ℕ)]
      fun i => R.J i ^ (1 / 10 : ℝ) := by
  simpa using ceil_add_isBigO_J_tenth (fun i => by positivity) ((lambda_isBigO_J_tenth S).const_mul_left _) 0
private theorem IsAdmissibleExtension.height_isBigO_of_le_mul (h : S.IsAdmissibleExtension y) (fin : ∀ i, S.A.isFiniteBasic (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  exact (IsBigO.of_norm_le fun i => by
    rw [Real.norm_of_nonneg (S.d.D_nonneg (fin i))]; exact le i).trans (h.height.const_mul_left t)
theorem DegreeCompatible.tendsto_dist_ultraproduct (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact ScaledSequenceSpace.tendsto_dist_ultraproduct ⟨y, hy⟩ ⟨y', hy'⟩
theorem DegreeCompatible.tendsto_scaled_inner (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y' z) :
    Tendsto (fun i => MetricCone.pairing2 (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 (MetricCone.pairing2 x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact (MetricUltralimit.tendsto_scaled_inner (⟨y, hy⟩ : S.ScaledSequenceSpace) ⟨y', hy'⟩).congr fun i => by ring
theorem DegreeCompatible.tendsto_scaled_norm (h : S.DegreeCompatible y x) :
    Tendsto (fun i => MetricCone.norm2 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.norm2 x)) ∧
    Tendsto (fun i => MetricCone.norm2 (y i).center2 / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.norm2 x)) ∧
    Tendsto (fun i => dist (y i) (y i).center2 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨ha, hy, rfl⟩ := h
  have n₁ := (MetricUltralimit.tendsto_scaled_norm (⟨y, hy⟩ : S.ScaledSequenceSpace)).congr
    (f₂ := fun i => MetricCone.norm2 (y i) / S.lam i) fun i => abs_inv_lambda_mul S i _
  have n₃ : Tendsto (fun i => dist (y i) (y i).center2 / S.lam i) R.U (𝓝 0) := by
    simpa [FiltrationApproximation.dist_centered_eq_abs_first_moment (mass_eq_one S.A), abs_div] using
      ha.mean.tendsto_div_nhds_zero.abs
  refine ⟨n₁, n₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) n₃), n₃⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (Nat.cast_nonneg _)
theorem IsAdmissibleExtension.tendsto_height_and_nonneg (h : S.IsAdmissibleExtension y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧
      0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := eventually_bounded_div_lambda_sq_J S h.height
  have t := tendsto_ultrafilterLimit_of_bounded R.U hC
  refine ⟨t, ge_of_tendsto t ?_⟩
  filter_upwards [eventually_pos_lam_sq_mul_J S] with i hi
  exact div_nonneg (S.d.D_nonneg (h.fin i)) hi.le
theorem IsAdmissibleExtension.exists_measurable_rep (h : S.IsAdmissibleExtension y)
    (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), MetricCone.norm2 (y i) ≤ C * S.lam i) :
    ∃ x, S.DegreeCompatible y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨MetricUltralimit.mk ⟨y, C, ?_⟩, h, _, rfl⟩
  filter_upwards [hC, eventually_one_le_lam S] with i hi hl
  rw [abs_inv_lambda_mul, div_le_iff₀ (by linarith)]
  exact hi
theorem DegreeCompatible.of_uniform_approx (h : S.DegreeCompatible y x) (h' : S.IsAdmissibleExtension y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.DegreeCompatible y' x := by
  obtain ⟨-, hy, rfl⟩ := h
  exact ScaledSequenceSpace.rep ⟨y, hy⟩ h' e
theorem exists_admissible_eventually_eq (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.IsAdmissibleExtension y' ∧ (∀ i, LocalModels.IsIntegerStep (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  obtain ⟨y', k, e⟩ : ∃ y' : ℕ → S.A.M.F, (∀ i, S.A.isFiniteBasic (y' i) ∧ LocalModels.IsIntegerStep (y' i) (ρ i)) ∧
      y' =ᶠ[(R.U : Filter ℕ)] y :=
    ⟨fun i => if S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (ρ i) then y i else 0, fun i => by
      dsimp only
      split_ifs with hi
      exacts [hi, ⟨.topPath, LocalModels.IsIntegerStep.topPath.of_le2 (Nat.zero_le _)⟩], h.mono fun i hi => ite_eq_left hi⟩
  exact ⟨y', ⟨fun i => (k i).1, ⟨ρ, fun i => (k i).2, hρ⟩,
    hm.congr' (e.fun_comp Filtration2.mean2).symm .rfl,
    hD.congr' (e.fun_comp S.d.D).symm .rfl⟩, fun i => (k i).2, e⟩
private theorem IsAdmissibleExtension.height_le_mul_of_le (h : S.IsAdmissibleExtension y) (h' : S.IsAdmissibleExtension y') {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y := by
  refine le_of_tendsto_of_tendsto (IsAdmissibleExtension.tendsto_height_and_nonneg h').1 ((IsAdmissibleExtension.tendsto_height_and_nonneg h).1.const_mul t) ?_
  filter_upwards [eventually_pos_lam_sq_mul_J S] with i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem zero_represents_zero : S.DegreeCompatible (fun _ => 0) 0 := by
  refine ⟨⟨fun _ => .topPath, ⟨fun _ => 0, fun _ => LocalModels.IsIntegerStep.topPath, ?_⟩, ?_, ?_⟩, _, MetricUltralimit.zero_eq_mk2⟩
  · simp only [Nat.cast_zero]; exact isBigO_zero _ _
  · simp only [Filtration2.first_moment_eq_zero2]; exact isLittleO_zero _ _
  · simp only [DegreeTheory.D_zero]; exact isBigO_zero _ _
private theorem IsAdmissibleExtension.box (h : S.IsAdmissibleExtension y) (h' : S.IsAdmissibleExtension y') :
    S.IsAdmissibleExtension (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, hρ, hRange24⟩ := h.range
  obtain ⟨ρ', hRhoSpec, hRhoRange⟩ := h'.range
  have box (i : ℕ) := defect_sum_le_add_quadratic S.d S.hA.nonneg S.hA.box (r := ρ i + ρ' i + 1) (by omega)
    (h.fin i) (h'.fin i) ((hρ i).of_le2 (by omega)) ((hRhoSpec i).of_le2 (by omega))
  have m := (sq_isLittleO_lambda_sq_mul_J S (f := fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ))
    (by simpa using (hRange24.add hRhoRange).add (const_isBigO_J_tenth R 1))).const_mul_left (2 * S.c₀)
  have adm : S.IsAdmissibleExtension (fun i => y i ⊞₂ y' i) := ⟨fun i => (h.fin i).box (h'.fin i),
    ⟨_, fun i => (hρ i).box (hRhoSpec i), by push_cast; exact hRange24.add hRhoRange⟩,
    by simpa only [Filtration2.degree_box] using h.mean.add h'.mean,
    (IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (S.d.D_nonneg ((h.fin i).box (h'.fin i)))]
      exact box i).trans ((h.height.add h'.height).add m.isBigO)⟩
  refine ⟨adm, (le_of_tendsto_of_tendsto (IsAdmissibleExtension.tendsto_height_and_nonneg adm).1 (((IsAdmissibleExtension.tendsto_height_and_nonneg h).1.add
    (IsAdmissibleExtension.tendsto_height_and_nonneg h').1).add m.tendsto_div_nhds_zero) ?_).trans_eq (add_zero _)⟩
  filter_upwards [eventually_pos_lam_sq_mul_J S] with i hi
  exact (div_le_div_of_nonneg_right (box i) hi.le).trans_eq (by ring)
theorem DegreeCompatible.box (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y' z) :
    S.DegreeCompatible (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ha', hy', rfl⟩ := h'
  have hb := IsAdmissibleExtension.box ha ha'
  obtain ⟨⟨w, hwMem⟩, hw, e⟩ := MetricUltralimit.exists_box_representative (⟨y, hy⟩ : S.ScaledSequenceSpace) ⟨y', hy'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext hw
  exact ⟨⟨hb.1, hwMem, e⟩, hb.2⟩
theorem DegreeCompatible.smul (h : S.DegreeCompatible y x) (t : ℝ≥0) : ∃ y', S.DegreeCompatible y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, LocalModels.IsIntegerStep (y i) ρ → LocalModels.IsIntegerStep (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨ha, hy, rfl⟩ := h
  choose y' fin le controlled_approx_of_same_point component2 using fun i => exists_finite_approx_smul S.d (ha.fin i) t
  obtain ⟨ρ, hρ, hRange24⟩ := ha.range
  have e := tendsto_dist_div_lam_zero_of_bounded (y := fun i => t • y i) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (controlled_approx_of_same_point i))
  have adm : S.IsAdmissibleExtension y' := ⟨fin, ⟨_, fun i => component2 i _ (hρ i),
      ceil_add_isBigO_J_tenth (fun i => by positivity) (hRange24.const_mul_left _) 1⟩,
    firstMoment_small_of_dist_small (by simpa only [Filtration2.degree_smul] using ha.mean.const_mul_left (t : ℝ)) e,
    IsAdmissibleExtension.height_isBigO_of_le_mul ha fin le⟩
  refine ⟨y', ?_, IsAdmissibleExtension.height_le_mul_of_le ha adm le, controlled_approx_of_same_point, component2⟩
  exact ScaledSequenceSpace.rep (MetricUltralimit.smulRepresentative t ⟨y, hy⟩) adm e
theorem DegreeCompatible.modularAction (h : S.DegreeCompatible y x) (g : ProjectiveVarieties2) :
    S.DegreeCompatible (fun i => g i • y i) (S.renameCone g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, hRange24⟩ := ha.range
  have hD i : S.d.D (g i • y i) = S.d.D (y i) := S.d.D_modularAction (g i) (ha.fin i)
  have adm : S.IsAdmissibleExtension (fun i => g i • y i) :=
    ⟨fun i => (ha.fin i).modularAction (g i), ⟨ρ, fun i => isIntegerStep_modularAction (hρ i) (g i), hRange24⟩,
      ha.mean.congr_left fun i => (S.A.toEquivariantModel.degree_actOn (g i) (y i)).symm,
      ha.height.congr_left fun i => (hD i).symm⟩
  exact ⟨⟨adm, _, S.renameCone_mk g ⟨y, hy⟩⟩, by simp only [FinitePlace2.ht, hD]⟩
theorem DegreeCompatible.truncate2 (h : S.DegreeCompatible y x) (a : ℝ≥0) : ∃ y', S.DegreeCompatible y' (S.truncateCone a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).truncate2 (a * S.lam i)).center2) ≤ 3) ∧
    ∀ i, LocalModels.IsIntegerStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, -⟩ := ha.range
  choose y' fin le controlled_approx_of_same_point component2 using fun i => exists_truncate_rep_stepsIn S.d (ha.fin i) (hρ i) (a * S.lam i)
  have hCeilBound i : LocalModels.IsIntegerStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
    convert component2 i using 2; push_cast; ring
  have e := tendsto_dist_div_lam_zero_of_bounded (y := fun i => ((y i).truncate2 (a * S.lam i)).center2) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (controlled_approx_of_same_point i))
  have hDLe i : S.d.D (y' i) ≤ 1 * S.d.D (y i) := by rw [one_mul]; exact le i
  have adm : S.IsAdmissibleExtension y' := ⟨fin, ⟨_, hCeilBound, ceil_mul_lam_isBigO_root (2 * a)⟩, firstMoment_small_of_dist_small (by
    simp only [Filtration2.degree_truncation (mass_eq_one S.A)]; exact isLittleO_zero _ _) e,
    IsAdmissibleExtension.height_isBigO_of_le_mul ha fin hDLe⟩
  refine ⟨y', ?_, by simpa using IsAdmissibleExtension.height_le_mul_of_le ha adm hDLe, fun i => (controlled_approx_of_same_point i).trans (by norm_num), hCeilBound⟩
  rw [S.truncateCone_mk]
  exact ScaledSequenceSpace.rep (ScaledSequenceSpace.truncate2 a ⟨y, hy⟩) adm e
theorem boundedStepSet.pairModel_property {a} (h : x ∈ S.boundedStepSet a) : x ∈ S.ShiftChainCondition := by
  exact ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem boundedStepSet.mono {a a'} (h : x ∈ S.boundedStepSet a) (ha : a ≤ a') : x ∈ S.boundedStepSet a' := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨y, hy, hl.mono fun i hi => hi.of_le2 (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)))⟩
theorem boundedStepSet.smul {a} (h : x ∈ S.boundedStepSet a) (t : ℝ≥0) : t • x ∈ S.boundedStepSet (t * a) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y₁, h₁, -, -, hyOneSpec⟩ := DegreeCompatible.smul hy t
  obtain ⟨ρ₁, hRhoSpec2, -⟩ := h₁.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e := tendsto_dist_div_lam_zero_of_bounded (y' := fun i => (y₁ i).truncate2 (n i)) (c := t + 2) (by
    filter_upwards [hl] with i hi
    set c := ⌈(a : ℝ) * S.lam i⌉₊
    have := dist_truncate_le_abs_sub (mass_eq_one S.A) (y₁ i) (⌈(t : ℝ) * c⌉₊ + 1 : ℕ) (n i)
    rw [FiltrationApproximation.truncate_eq_self (hyOneSpec i _ hi)] at this
    have c₁ : (c : ℝ) < a * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    have c₂ : (a : ℝ) * S.lam i ≤ c := Nat.le_ceil _
    have c₃ : ((t * a : ℝ≥0) : ℝ) * S.lam i ≤ n i := Nat.le_ceil _
    have c₄ : (n i : ℝ) < (t * a : ℝ≥0) * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at this c₃ c₄
    refine this.trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [Nat.le_ceil ((t : ℝ) * c), t.coe_nonneg,
      Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ t * c)])
  have hFin i : S.A.isFiniteBasic ((y₁ i).truncate2 (n i)) := (h₁.1.fin i).truncate2 _
  exact ⟨_, DegreeCompatible.of_uniform_approx h₁ ⟨hFin, ⟨n, fun i => integer_step_truncate_nat (hRhoSpec2 i) _, ceil_mul_lam_isBigO_root (t * a)⟩,
    firstMoment_small_of_dist_small h₁.1.mean e, IsAdmissibleExtension.height_isBigO_of_le_mul h₁.1 hFin (t := 1) fun i => by
      rw [one_mul]; exact S.d.D_truncate_le (h₁.1.fin i) _⟩ e, .of_forall fun i => integer_step_truncate_nat (hRhoSpec2 i) _⟩
private theorem boundedStepSet.box {a a'} (h : x ∈ S.boundedStepSet a) (h' : z ∈ S.boundedStepSet a') :
    x ⊞₂ z ∈ S.boundedStepSet (a + a' + 2) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y', hy', hl'⟩ := h'
  refine ⟨_, (DegreeCompatible.box hy hy').1, ?_⟩
  filter_upwards [hl, hl', eventually_one_le_lam S] with i h₁ h₂ h₃
  refine (h₁.box h₂).of_le2 ((Nat.cast_le (α := ℝ)).1 ?_)
  have := Nat.le_ceil (((a + a' + 2 : ℝ≥0) : ℝ) * S.lam i)
  push_cast at this ⊢
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * S.lam i),
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a' * S.lam i)]
private theorem boundedStepSet.modularAction {a} (h : x ∈ S.boundedStepSet a) (g : ProjectiveVarieties2) : S.renameCone g x ∈ S.boundedStepSet a := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨_, (DegreeCompatible.modularAction hy g).1, hl.mono fun i hi => isIntegerStep_modularAction hi (g i)⟩
private theorem DegreeCompatible.truncate_mem_boundedStepSet (h : S.DegreeCompatible y x) (a : ℝ≥0) : S.truncateCone a x ∈ S.boundedStepSet (2 * a) := by
  obtain ⟨y', hy', -, -, component2⟩ := DegreeCompatible.truncate2 h a
  exact ⟨y', hy', .of_forall component2⟩
theorem DegreeCompatible.pairModel_property (h : S.DegreeCompatible y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
      dist (y i) ((y i).truncate2 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.ShiftChainCondition := by
  have hn := (DegreeCompatible.tendsto_scaled_norm h).2.2
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 4) (by positivity)
  refine ⟨S.truncateCone a x, Set.mem_iUnion.2 ⟨2 * a, DegreeCompatible.truncate_mem_boundedStepSet h a⟩, ?_⟩
  obtain ⟨-, hy, rfl⟩ := h
  rw [S.truncateCone_mk]
  refine (le_of_tendsto_of_tendsto (ScaledSequenceSpace.tendsto_dist_ultraproduct _ _) (hn.add_const (ε / 4)) ?_).trans_lt
    (by linarith)
  filter_upwards [ha, (FiltrationApproximation.tendsto_lambda_atTop S).eventually_gt_atTop 0] with i hi hl
  show dist (y i) ((y i).truncate2 (a * S.lam i)).center2 / S.lam i ≤ _
  rw [div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
  linarith [dist_triangle (y i) (y i).center2 ((y i).truncate2 (a * S.lam i)).center2,
    Filtration2.dist_truncation_le (mass_eq_one S.A) (y i) ((y i).truncate2 (a * S.lam i))]
private theorem mapsTo_cone_of_continuous {f : S.ambientCone → S.ambientCone} (hf : Continuous f)
    (rep : ∀ y x, S.DegreeCompatible y x → ∃ y', S.DegreeCompatible y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.boundedStepSet a, ∃ a', f x ∈ S.boundedStepSet a') : ∀ x ∈ S.ShiftChainCondition, f x ∈ S.ShiftChainCondition := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, closure_mono ?_ (image_closure_subset_closure_image hf ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hw
  obtain ⟨a', h'⟩ := bdd a w ha
  exact Set.mem_iUnion.2 ⟨a', h'⟩
variable (S)
theorem zero_mem_cone : (0 : S.ambientCone) ∈ S.ShiftChainCondition := by
  exact boundedStepSet.pairModel_property (a := 0) ⟨fun _ => 0, zero_represents_zero, .of_forall fun i => by
    simpa using LocalModels.IsIntegerStep.topPath⟩
theorem smul_mem_cone (t : ℝ≥0) : ∀ x ∈ S.ShiftChainCondition, t • x ∈ S.ShiftChainCondition := by
  exact mapsTo_cone_of_continuous (LipschitzWith.of_dist_le_mul fun x y => (MetricCone.dist_smul_smul t x y).le).continuous
    (fun _ _ h => (DegreeCompatible.smul h t).imp fun _ h => h.1) fun a _ h => ⟨t * a, boundedStepSet.smul h t⟩
theorem box_mem_cone : ∀ x ∈ S.ShiftChainCondition, ∀ z ∈ S.ShiftChainCondition, x ⊞₂ z ∈ S.ShiftChainCondition := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (DegreeCompatible.box hy hy').1⟩,
    map_mem_closure₂ (f := fun a b => a ⊞₂ b) MetricCone.continuous_box hx hz ?_⟩
  intro a ha b hb
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
  obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 hb
  exact Set.mem_iUnion.2 ⟨_, boundedStepSet.box hc hc'⟩
theorem rename_mem_cone (g : ProjectiveVarieties2) : ∀ x ∈ S.ShiftChainCondition, S.renameCone g x ∈ S.ShiftChainCondition := by
  exact mapsTo_cone_of_continuous (S.lipschitz_renameCone g).continuous (fun _ _ h => ⟨_, (DegreeCompatible.modularAction h g).1⟩)
    fun a _ h => ⟨a, boundedStepSet.modularAction h g⟩
theorem truncate_mem_boundedStepSet (a : ℝ≥0) : ∀ x ∈ S.ShiftChainCondition, S.truncateCone a x ∈ S.boundedStepSet (2 * a) := by
  rintro x ⟨⟨y, hy⟩, -⟩
  exact DegreeCompatible.truncate_mem_boundedStepSet hy a
theorem renameCone_one (x : S.ambientCone) : S.renameCone 1 x = x := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  rw [S.renameCone_mk]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => one_smul _ (p.val i))
theorem renameCone_mul (g h : ProjectiveVarieties2) (x : S.ambientCone) : S.renameCone (g * h) x = S.renameCone g (S.renameCone h x) := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  rw [S.renameCone_mk, S.renameCone_mk, S.renameCone_mk]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem renameCone_box (g : ProjectiveVarieties2) (x z : S.ambientCone) : S.renameCone g (x ⊞₂ z) = S.renameCone g x ⊞₂ S.renameCone g z := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 z
  obtain ⟨w, hw, e⟩ := MetricUltralimit.exists_box_representative p q
  obtain ⟨w', hw', e'⟩ := MetricUltralimit.exists_box_representative (ScaledSequenceSpace.modularAction g p) (ScaledSequenceSpace.modularAction g q)
  rw [e, S.renameCone_mk, S.renameCone_mk, S.renameCone_mk, e']
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => (congrArg _ (hw i)).trans
    ((S.A.toEquivariantModel.actOn_add _ _ _).trans (hw' i).symm))
theorem renameCone_smul (g : ProjectiveVarieties2) (t : ℝ≥0) (x : S.ambientCone) : S.renameCone g (t • x) = t • S.renameCone g x := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  rw [MetricUltralimit.smul_mk2, S.renameCone_mk, S.renameCone_mk, MetricUltralimit.smul_mk2]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => S.A.toEquivariantModel.actOn_smul (g i) t (p.val i))
theorem gram_renameCone (g : ProjectiveVarieties2) (x z : S.ambientCone) : MetricCone.pairing2 (S.renameCone g x) (S.renameCone g z) = MetricCone.pairing2 x z := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 z
  rw [S.renameCone_mk, S.renameCone_mk]
  exact tendsto_nhds_unique (MetricUltralimit.tendsto_scaled_inner (ScaledSequenceSpace.modularAction g p) (ScaledSequenceSpace.modularAction g q)) ((MetricUltralimit.tendsto_scaled_inner p q).congr
    fun i => congrArg _ (EquivariantModel.inner_actOn _ (g i) (p.val i) (q.val i)).symm)
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
