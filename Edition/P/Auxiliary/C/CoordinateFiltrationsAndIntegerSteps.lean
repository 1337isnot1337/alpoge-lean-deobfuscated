/- Reading edition
Constructs coordinate filtrations, proves that their Gram pairings and squared distances
decompose into sums, and derives finite dimension formulas for bounded integer-step
filtrations.
-/

module
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
import P.Auxiliary.F.FirstMomentIntegralFormula
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.D.DimensionUnderSelectionComap
import P.Auxiliary.I.IntegerStepFiltrations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
theorem IsFiltration.of_left_const_of_bounded {L : Type*} [CompleteValuedLattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    IsFiltration f := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := And.intro low high
  have hlo : ∀ a ≤ -(|a₀| + |b₀|), f a = ⊤ := fun a ha =>
    top_le_iff.1 (ha₀ ▸ anti (by linarith [neg_abs_le a₀, abs_nonneg b₀]))
  have hhi : ∀ a > |a₀| + |b₀|, f a = ⊥ := fun a ha =>
    le_bot_iff.1 (hb₀ ▸ anti (by linarith [le_abs_self b₀, abs_nonneg a₀]))
  have symmetricIntRange := Filtration2.integrable_moments anti hlo hhi
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_,
    top_le_iff.1 (le_iSup_of_le _ (hlo _ le_rfl).ge),
    le_bot_iff.1 (iInf_le_of_le _ (hhi _ (lt_add_one _)).le), symmetricIntRange.1, symmetricIntRange.2⟩
  obtain ⟨ε, hε, hs⟩ := left a
  exact iInf₂_le_of_le (a - ε / 2) (by simpa)
    (hs _ ⟨by linarith, by linarith⟩).le

namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section
variable {J : Type} [Fintype J]
theorem mem_sigmaTensor_iff (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (productSub A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  unfold productSub
  rw [FiniteRankModel.mem_iInf_of_finite]
  refine forall_congr' fun j => Iff.of_eq ?_
  change (act2 M.W _ x ∈ (A j).1) = _
  congr 1
  funext u
  exact (arithmeticAction_apply _ x u).trans (by classical simp)
theorem rank_sigmaTensor (A : J → M.Sub Unit) : FiniteRankModel.size2 (productSub A) = ∑ j, FiniteRankModel.size2 (A j) := by
  have e : productSub A = (SubmoduleModel.Sub.stack A).comap2 (selectionMatrix K (Equiv.punitProd J)) := SubmoduleModel.Sub.ext fun x => by
    rw [mem_sigmaTensor_iff, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2]
    rfl
  rw [e, FiniteRankModel.dim_comap_selection_matrix, FiniteRankModel.dim_prod]
theorem sigmaTensor_inf (A B : J → M.Sub Unit) : productSub A ⊓ productSub B = productSub fun j => A j ⊓ B j :=
  SubmoduleModel.Sub.ext fun x => by simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, mem_sigmaTensor_iff, forall_and]
theorem sigmaTensor_mono {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : productSub A ≤ productSub B :=
  SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => (mem_sigmaTensor_iff B x).2 fun j => h j ((mem_sigmaTensor_iff A x).1 hx j)
theorem sigmaTensor_top : productSub (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  SubmoduleModel.Sub.ext fun x => by simp [mem_sigmaTensor_iff]
theorem sigmaTensor_bot : productSub (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  SubmoduleModel.Sub.ext fun x => by simp [mem_sigmaTensor_iff, funext_iff]
theorem isFiltration_sigmaTensor_steps (x : J → M.F) : IsFiltration fun a => productSub fun j => (x j).step a :=
  Filtration2.isFiltration_comp_of_short (f := productSub) (fun _ _ h => sigmaTensor_mono h) sigmaTensor_top sigmaTensor_bot
    (fun U V _ => by simp [FiniteRankModel.val_eq_dim, rank_sigmaTensor]) x
def coordinateFiltration (x : J → M.F) : Filtration2 (M.Sub J) := (isFiltration_sigmaTensor_steps x).toFiltration3
private theorem coordinateFiltration_step (x : J → M.F) (a : ℝ) :
    (coordinateFiltration x).step a = productSub fun j => (x j).step a := rfl
private theorem coordinate_pair_measure_eq_sum (x y : J → M.F) :
    Filtration2.jointMeasure (coordinateFiltration x) (coordinateFiltration y) = ∑ j, Filtration2.jointMeasure (x j) (y j) := by
  refine Filtration2.jointMeasure_unique _ _ fun a b => ?_
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, coordinateFiltration_step, coordinateFiltration_step, sigmaTensor_inf]
  exact (Finset.sum_congr rfl fun j _ => Filtration2.jointMeasure_Ici_prod_Ici _ _ a b).trans (rank_sigmaTensor _).symm
theorem inner_coordinateFiltration (x y : J → M.F) : pairing2 (coordinateFiltration x) (coordinateFiltration y) = ∑ j, pairing2 (x j) (y j) := by
  simp only [Filtration2.inner_eq_integral_mul]
  rw [coordinate_pair_measure_eq_sum, integral_finsetSum_measure (f := fun p : ℝ × ℝ => p.1 * p.2)
    fun j _ => (Filtration2.memLp_fst_jointMeasure _ _).integrable_mul (Filtration2.memLp_snd_jointMeasure _ _)]
private theorem dist_sq_eq_sum_dist_sq (x y : J → M.F) :
    dist (coordinateFiltration x) (coordinateFiltration y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq_norm_sq_sub_inner, ← inner_self, inner_coordinateFiltration]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
theorem smul_coordinateFiltration (c : ℝ≥0) (x : J → M.F) : c • coordinateFiltration x = coordinateFiltration fun j => c • x j := by
  refine Filtration2.ext (funext fun a => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [MetricCone.zero_smul2, coordinateFiltration_step, Filtration2.zero_step]
    split_ifs <;> simp [sigmaTensor_top, sigmaTensor_bot]
  · simp only [Filtration2.smul_step_of_ne_zero hc, coordinateFiltration_step]
theorem box_coordinateFiltration (x y : J → M.F) : coordinateFiltration x ⊞₂ coordinateFiltration y = coordinateFiltration fun j => x j ⊞₂ y j := by
  have hCoordDistScaling : ∀ {c : ℝ} (u v : J → M.F), 0 ≤ c → (∀ j, dist (u j) (v j) = c * dist (x j) (y j)) →
      dist (coordinateFiltration u) (coordinateFiltration v) = c * dist (coordinateFiltration x) (coordinateFiltration y) := fun u v hc h => by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg), mul_pow, dist_sq_eq_sum_dist_sq, dist_sq_eq_sum_dist_sq,
      Finset.mul_sum]
    simp only [h, mul_pow]
  have hHalfFiltrationEqMid : (1 / 2 : ℝ≥0) • (coordinateFiltration fun j => x j ⊞₂ y j) = coordinateFiltration fun j => mid (x j) (y j) := by
    simp only [smul_coordinateFiltration, mid_eq_half_smul_box]
  have e : (1 / 2 : ℝ≥0) • (coordinateFiltration fun j => x j ⊞₂ y j) = mid (coordinateFiltration x) (coordinateFiltration y) := by
    refine eq_geodesic_of_dist_le (t := 1 / 2) (by norm_num) ?_ ?_ <;> rw [hHalfFiltrationEqMid]
    · exact (hCoordDistScaling _ _ (by norm_num) fun j => dist_left_geodesic _ _ (by norm_num)).le
    · exact (hCoordDistScaling _ _ (by norm_num) fun j => dist_geodesic_right _ _ (by norm_num)).le
  change (2 : ℝ≥0) • mid (coordinateFiltration x) (coordinateFiltration y) = _
  rw [← e, ← mul_smul]
  norm_num
end

private theorem IsIntegerStep.range_bound {z : M.F} {R : ℕ} (h : IsIntegerStep z R) : z.SupportedIn R :=
  IntegralFiltration.HasIntegerSteps.bounded2 h.1 h.2.1 h.2.2
private theorem boundedBy_of_integral_range {z : M.F} {R : ℕ} (h : IntegralFiltration.HasIntegerSteps z) {r : ℝ}
    (hr : z.SupportedIn r) (le : r ≤ R) : IsIntegerStep z R :=
  ⟨h, (hr.mono le).low _ le_rfl, (hr.mono le).high _ (by linarith)⟩
private theorem rounded_truncation_step (R : ℕ) (z : M.F) (a : ℝ) :
    (normalizeTrunc R z).step a = (z.truncate2 R).step (⌈a⌉ : ℤ) := by
  simp [normalizeTrunc]
theorem boundedBy_rounded_truncation (R : ℕ) (z : M.F) : IsIntegerStep (normalizeTrunc R z) R := by
  refine ⟨fun a => by simp [rounded_truncation_step], ?_, ?_⟩
  · simp [rounded_truncation_step, Filtration2.step_truncate, Int.ceil_neg]
  · rw [rounded_truncation_step]
    exact (Filtration2.truncate_supportedIn z R).high _ (by simp)
theorem IsIntegerStep.normalizeTrunc {z : M.F} {R : ℕ} (h : IsIntegerStep z R) : normalizeTrunc R z = z := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [rounded_truncation_step, Filtration2.SupportedIn.truncate_eq_self (by simpa using h.range_bound)]
  exact (h.1 a).symm
theorem IsIntegerStep.mono {z : M.F} {R R' : ℕ} (h : IsIntegerStep z R) (hR : R ≤ R') : IsIntegerStep z R' :=
  boundedBy_of_integral_range h.1 h.range_bound (by exact_mod_cast hR)
theorem IsIntegerStep.topPath : IsIntegerStep (0 : M.F) 0 :=
  ⟨IntegralFiltration.HasIntegerSteps.topPath, by simp [Filtration2.zero_step], by simp [Filtration2.zero_step]⟩
theorem IsIntegerStep.box {z z' : M.F} {R R' : ℕ} (h : IsIntegerStep z R) (h' : IsIntegerStep z' R') : IsIntegerStep (z ⊞₂ z') (R + R') :=
  boundedBy_of_integral_range (IntegralFiltration.HasIntegerSteps.box h.1 h'.1) (IntegralFiltration.supported_in_box_add h.range_bound h'.range_bound)
    (by simp)
theorem IsIntegerStep.box_step_eq_iSup_int {z z' : M.F} {R R' : ℕ} (h : IsIntegerStep z R) (h' : IsIntegerStep z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [IntegralFiltration.HasIntegerSteps.box_step_eq_iSup_int h.1 h'.1, Int.ceil_intCast]
theorem IsIntegerStep.smul {z : M.F} {R : ℕ} (h : IsIntegerStep z R) (n : ℕ) : IsIntegerStep ((n : ℝ≥0) • z) (n * R) :=
  boundedBy_of_integral_range (IntegralFiltration.HasIntegerSteps.smul h.1 n) (h.range_bound.smul n) (by simp)
theorem IsIntegerStep.translate2 {z : M.F} {R : ℕ} (h : IsIntegerStep z R) (q : ℤ) : IsIntegerStep (z.translate2 q) (R + q.natAbs) := by
  have := abs_le.1 (le_refl |(q : ℝ)|)
  refine boundedBy_of_integral_range (IntegralFiltration.HasIntegerSteps.translate2 h.1 q) (r := R + |(q : ℝ)|)
    ⟨fun a ha => h.range_bound.low _ (by linarith), fun a ha => h.range_bound.high _ (by linarith)⟩
    (by simp)
theorem IsIntegerStep.state_comparison_of_same_subset {z : M.F} {R : ℕ} (h : IsIntegerStep z R) :
    z.mean2 + R * M.mass2 = ∑ i ∈ Finset.range (2 * R), FiniteRankModel.size2 (z.step (R - i)) :=
  IntegralFiltration.HasIntegerSteps.state_comparison_of_same_subset h.1 h.range_bound
theorem IsIntegerStep.norm_sq_eq_weighted_step_sum {z : M.F} {R : ℕ} (h : IsIntegerStep z R) :
    norm2 z ^ 2 = R ^ 2 * M.mass2 + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteRankModel.size2 (z.step (R - i)) :=
  IntegralFiltration.HasIntegerSteps.norm_sq_eq_weighted_step_sum h.1 h.range_bound
theorem IsIntegerStep.inner_indicator_add_eq_step_sum {z : M.F} {R : ℕ} (h : IsIntegerStep z R) (S : M.Sub Unit) :
    pairing2 (Filtration2.indicator2 S) z + R * FiniteRankModel.size2 S = ∑ i ∈ Finset.range (2 * R), FiniteRankModel.size2 (M := M) (S ⊓ z.step (R - i)) :=
  IntegralFiltration.HasIntegerSteps.inner_indicator_add_eq_step_sum h.1 h.range_bound S

end LocalModels
end AuxiliaryTheory
