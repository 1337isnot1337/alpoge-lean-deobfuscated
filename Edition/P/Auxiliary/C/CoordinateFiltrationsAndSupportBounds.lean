/- Reading edition
Constructs filtrations from coordinate submodules, proves formulas for degree and inner
product, and derives finite sums and closure properties for bounded integral filtrations.
-/

module

public import P.Auxiliary.P.PolynomialMatricesAndFrobeniusData
import P.Auxiliary.F.FiltrationFirstMomentIntegrals
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation
import P.Auxiliary.I.IntegerStepFiltrationMomentFormulas

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
theorem IsFiltration.of_abs_le {L : Type*} [CompleteValuedLattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    IsFiltration f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := Filtration2.integrable_moments anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section
variable {J : Type} [Fintype J]
theorem mem_sigmaTensor_iff (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (sigmaTensor A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  FiniteRankModel.mem_iInf_of_finite.trans (forall_congr' fun j => SubmoduleModel.Sub.mem_comap_reindex (f := fun _ : Unit => j))
theorem rank_sigmaTensor (A : J → M.Sub Unit) : FiniteRankModel.size2 (sigmaTensor A) = ∑ j, FiniteRankModel.size2 (A j) := by
  have e : sigmaTensor A = (SubmoduleModel.Sub.stack A).comap2 (selectionMatrix K (Equiv.uniqueProd J Unit)) := SubmoduleModel.Sub.ext fun x => by
    rw [mem_sigmaTensor_iff, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2]
    rfl
  rw [e, FiniteRankModel.val_comap_permutation, FiniteRankModel.dim_prod]
theorem sigmaTensor_inf (A B : J → M.Sub Unit) : sigmaTensor A ⊓ sigmaTensor B = sigmaTensor fun j => A j ⊓ B j := SubmoduleModel.Sub.ext fun x =>
  ((and_congr (mem_sigmaTensor_iff A x) (mem_sigmaTensor_iff B x)).trans forall_and.symm).trans (mem_sigmaTensor_iff (fun j => A j ⊓ B j) x).symm
theorem sigmaTensor_mono {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : sigmaTensor A ≤ sigmaTensor B :=
  fun x hx => (mem_sigmaTensor_iff B x).2 fun j => h j ((mem_sigmaTensor_iff A x).1 hx j)
theorem sigmaTensor_top : sigmaTensor (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (mem_sigmaTensor_iff _ x).2 fun _ => trivial
theorem sigmaTensor_bot : sigmaTensor (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((mem_sigmaTensor_iff _ x).1 hx j) ()
theorem isFiltration_sigmaTensor_steps (x : J → M.F) : IsFiltration fun a => sigmaTensor fun j => (x j).step a :=
  Filtration2.isFiltration_comp_of_short (f := sigmaTensor) (fun _ _ => sigmaTensor_mono) sigmaTensor_top sigmaTensor_bot
    (fun U V _ => by simp only [FiniteRankModel.val_eq_dim, rank_sigmaTensor, Finset.sum_sub_distrib, le_refl]) x
def coordinateFiltration (x : J → M.F) : Filtration2 (M.Sub J) := (isFiltration_sigmaTensor_steps x).toFiltration3
private theorem coordinateFiltration_step (x : J → M.F) (a : ℝ) : (coordinateFiltration x).step a = sigmaTensor fun j => (x j).step a := rfl
private theorem coordinate_pair_measure_eq_sum (x y : J → M.F) : Filtration2.jointMeasure (coordinateFiltration x) (coordinateFiltration y) = ∑ j, Filtration2.jointMeasure (x j) (y j) :=
  Filtration2.jointMeasure_unique _ _ fun a b => by
    rw [coordinateFiltration_step, coordinateFiltration_step, sigmaTensor_inf, FiniteRankModel.val_eq_dim, rank_sigmaTensor, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => Filtration2.jointMeasure_Ici_prod_Ici (x j) (y j) a b
private theorem degree_coordinateFiltration (x : J → M.F) : (coordinateFiltration x).mean2 = ∑ j, (x j).mean2 := by
  simp only [fun j => Filtration2.degree_eq_integral_fst (x j) (x j), Filtration2.degree_eq_integral_fst (coordinateFiltration x) (coordinateFiltration x), coordinate_pair_measure_eq_sum]
  exact integral_finsetSum_measure fun j _ => Filtration2.integrable_fst _ _
theorem inner_coordinateFiltration (x y : J → M.F) : pairing2 (coordinateFiltration x) (coordinateFiltration y) = ∑ j, pairing2 (x j) (y j) := by
  simp only [Filtration2.inner_eq_integral_mul, coordinate_pair_measure_eq_sum]
  exact integral_finsetSum_measure fun j _ => Filtration2.integrable_fst_mul_snd _ _
theorem box_coordinateFiltration (x y : J → M.F) : coordinateFiltration x ⊞₂ coordinateFiltration y = coordinateFiltration fun j => x j ⊞₂ y j := by
  refine Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) ?_
  · rw [coordinateFiltration_step, coordinateFiltration_step, sigmaTensor_inf]
    exact sigmaTensor_mono fun j => Filtration2.inf_step_le_box_step_add _ _ a b
  · simp only [degree_coordinateFiltration, Filtration2.degree_box, Finset.sum_add_distrib, le_refl]
theorem smul_coordinateFiltration (c : ℝ≥0) (x : J → M.F) : c • coordinateFiltration x = coordinateFiltration fun j => c • x j := by
  refine Filtration2.ext (funext fun a => ?_)
  simp only [coordinateFiltration_step, Filtration2.smul_eq_actOn, Filtration2.step_scale, Filtration2.step_const]
  split_ifs
  exacts [sigmaTensor_top.symm, sigmaTensor_bot.symm, rfl]
end

private theorem IsIntegerStep.range_bound {z : M.F} {R : ℕ} (h : IsIntegerStep z R) : z.SupportedIn R := Filtration6.HasIntegerSteps.bounded2 h.1 h.2.1 h.2.2
private theorem boundedBy_of_integral_range {z : M.F} {R : ℕ} (h : Filtration6.HasIntegerSteps z) {r : ℝ} (hr : z.SupportedIn r) (le : r ≤ R) :
    IsIntegerStep z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem rounded_truncation_step (R : ℕ) (z : M.F) (a : ℝ) : (normalizeTrunc R z).step a = (z.truncate2 R).step (⌈a⌉ : ℤ) := by
  simp only [normalizeTrunc, Filtration2.step_discretize, sub_zero, div_one, one_mul, zero_add]
theorem boundedBy_rounded_truncation (R : ℕ) (z : M.F) : IsIntegerStep (normalizeTrunc R z) R := by
  have range := Filtration2.truncate_supportedIn z R
  refine ⟨fun a => by rw [rounded_truncation_step, rounded_truncation_step, Int.ceil_intCast], ?_, ?_⟩ <;> rw [rounded_truncation_step]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem IsIntegerStep.normalizeTrunc {z : M.F} {R : ℕ} (h : IsIntegerStep z R) : normalizeTrunc R z = z :=
  Filtration2.ext (funext fun a => by rw [rounded_truncation_step, Filtration2.SupportedIn.truncate_eq_self (R := R) h.range_bound, ← h.1 a])
theorem IsIntegerStep.mono {z : M.F} {R R' : ℕ} (h : IsIntegerStep z R) (hR : R ≤ R') : IsIntegerStep z R' :=
  boundedBy_of_integral_range h.1 h.range_bound (Nat.cast_le.2 hR)
theorem IsIntegerStep.topPath : IsIntegerStep (0 : M.F) 0 :=
  ⟨Filtration6.HasIntegerSteps.topPath, Filtration2.step_const_of_le (by simp), Filtration2.step_const_of_lt (by simp)⟩
theorem IsIntegerStep.box {z z' : M.F} {R R' : ℕ} (h : IsIntegerStep z R) (h' : IsIntegerStep z' R') : IsIntegerStep (z ⊞₂ z') (R + R') :=
  boundedBy_of_integral_range (Filtration6.HasIntegerSteps.box h.1 h'.1) (Filtration6.bounded_box h.range_bound h'.range_bound) (Nat.cast_add R R').ge
theorem IsIntegerStep.box_step_eq_iSup_int {z z' : M.F} {R R' : ℕ} (h : IsIntegerStep z R) (h' : IsIntegerStep z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [Filtration6.HasIntegerSteps.box_step_eq_iSup_int h.1 h'.1, Int.ceil_intCast]
theorem IsIntegerStep.smul {z : M.F} {R : ℕ} (h : IsIntegerStep z R) (n : ℕ) : IsIntegerStep ((n : ℝ≥0) • z) (n * R) :=
  boundedBy_of_integral_range (Filtration6.HasIntegerSteps.smul h.1 n) (h.range_bound.smul n) (by simp)
theorem IsIntegerStep.translate2 {z : M.F} {R : ℕ} (h : IsIntegerStep z R) (q : ℤ) : IsIntegerStep (z.translate2 q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨Filtration6.HasIntegerSteps.translate2 h.1 q, h.range_bound.low _ ?_, h.range_bound.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem IsIntegerStep.state_comparison_of_same_subset {z : M.F} {R : ℕ} (h : IsIntegerStep z R) :
    z.mean2 + R * M.mass2 = ∑ i ∈ Finset.range (2 * R), FiniteRankModel.size2 (z.step (R - i)) :=
  Filtration6.HasIntegerSteps.state_comparison_of_same_subset h.1 h.range_bound
theorem IsIntegerStep.norm_sq_eq_weighted_step_sum {z : M.F} {R : ℕ} (h : IsIntegerStep z R) :
    norm2 z ^ 2 = R ^ 2 * M.mass2 + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteRankModel.size2 (z.step (R - i)) :=
  Filtration6.HasIntegerSteps.norm_sq_eq_weighted_step_sum h.1 h.range_bound
theorem IsIntegerStep.inner_indicator_add_eq_step_sum {z : M.F} {R : ℕ} (h : IsIntegerStep z R) (S : M.Sub Unit) :
    pairing2 (Filtration2.indicator2 S) z + R * FiniteRankModel.size2 S = ∑ i ∈ Finset.range (2 * R), FiniteRankModel.size2 (M := M) (S ⊓ z.step (R - i)) :=
  Filtration6.HasIntegerSteps.inner_indicator_add_eq_step_sum h.1 h.range_bound S

end LocalModels
end AuxiliaryTheory
