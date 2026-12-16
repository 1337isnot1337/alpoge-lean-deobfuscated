/- Reading edition
Given DegreeTheory, adapted (0, 1), (u, 1) (u ≠ 0), and finite integer-step z, bounds
the local pairing of E.eval2 (u, 1) below by truncated pairings minus defects.
-/

module

public import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
public import P.Auxiliary.P.PadicEvaluationAndTruncationBounds
import P.Auxiliary.S.SignedRelativeDistanceAndGrowth
import P.Auxiliary.F.FiltrationMomentsAndIndicators
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.EvaluationDefects
open SubmoduleModel SubmoduleModel.Sub Closed2 LocalModels ArithmeticModel MetricCone

section FiltrationPlace
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : FiltrationPlace 𝔏) {z : Filtration2 𝔏}

theorem step_le_smul_step (z : Filtration2 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [MetricCone.zero_smul', NNReal.coe_zero, zero_mul, Filtration2.zero_step, ite_eq_left le_rfl]
    exact le_top
  · rw [Filtration2.smul_step_of_ne_zero hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem scaled_step_lift_le_scaled_point (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.scale2 (i * q) (v.placeImage (z.step (R - i))) ≤ v.T.scale2 (R * q) (v.filtrationLift (q • z)).pt.1 := by
  have mem : ∀ S, v.placeImage S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.filtrationLift_isLUB _ (Filtration2.finite_range_smul hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, shift_add5 _ _ (mem _),
    scale_le_scale_iff _ (v.T.scale_mem _ _ (mem _)) (v.T.lattice_le_closed _ (v.filtrationLift (q • z)).pt.2)]
  exact ((scale_le_scale_iff _ (mem _) (mem _)).2 (v.placeImage.mono (step_le_smul_step z q _))).trans h

theorem first_moment_rel_le_height {S : v.T.Sub Unit} (hS : v.T.isIntegralSaturated S) (z : Filtration2 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.firstMoment) * q * v.T.growthRate S - (v.T.rel S (v.T.scale2 (R * q) (v.filtrationLift (q • z)).pt.1)).toReal ≤
      v.T.heightAt S (v.centeredLift (q • z)).pt.1 := by
  have hL := (v.filtrationLift (q • z)).pt.2
  have hScaledMem := shift_mem_lattice (R * q) hL
  have h := le_heightAt hS hScaledMem (φ := 0) (X := S ⊓ v.T.scale2 (R * q) (v.filtrationLift (q • z)).pt.1)
    (inf_le_right.trans_eq (Closed2.pow_unit _).symm) (by rw [neg_zero, shift_zero hS.1]; exact inf_le_left)
    (by rw [v.T.rel_inf_right]; exact LatticeMetric.rel_ne_top hS.1 hScaledMem)
  rw [LatticeMetric.stepIndex_of_le inf_le_left, v.T.rel_inf_right] at h
  rw [v.centeredLift_point, Filtration2.firstMoment_smul, show q * z.firstMoment = -((R - z.firstMoment) * q) + R * q by ring, shift_add5 _ _ (v.T.lattice_le_closed _ hL),
    heightAt_shift hS hScaledMem]
  linarith
end FiltrationPlace

variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem trunc_sections_le_jets (e n : ℕ) : integerMatrixImage (trunc ℤ n e) (E.sectionSpace e) ≤
    (E.generatedFamily e).jets 1 n := by
  refine le_iSup_of_le e ?_
  rw [symPowMatrix_one, comap_one, integerMatrixImage, cast_trunc]
  exact map_mono2 _ (E.sections_le_saturatedFamily le_rfl)

theorem dim_eval_eq_dimensionIncrement (h : E.IsAdapted (u, 1)) (e : ℕ) : FiniteRankModel.relativeDimension
    (integerMatrixImage (ev u e) (E.sectionSpace e)) = E.sectionLengthIncrement e := by
  rw [integerMatrixImage, cast_ev]
  exact E.dim_eval_eq_dimensionIncrement h e

include d in
theorem truncated_pairing_le_local_height (h₀ : E.IsAdapted (0, 1)) (hu : u ≠ 0) (hoff : E.IsAdapted (u,
    1)) (fin : A.isFiniteBasic z) (hz : IsIntegerStep z R)
    (e : ℕ) : padicValInt ℓ u * ((E.generatedFamily e).truncatedLocalPairing 1 z R - z.firstMoment * E.sectionLengthIncrement e) -
      2 * R * A.localDefect ℓ (ev 0 e) (E.sectionSpace e) ≤
      A.localHeight ℓ (integerMatrixImage (ev u e) (E.sectionSpace e)) ((A.pl ℓ).centeredLift ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := lifted_eval_rel_bound_of_trunc_le ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.scale2 (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).filtrationLift ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.embeddingEq]; exact scaled_step_lift_le_scaled_point (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.sectionSpace e) (by rw [dim_eval_eq_dimensionIncrement E hoff,
        dim_eval_eq_dimensionIncrement E (by exact_mod_cast h₀)]) (trunc_sections_le_jets E e _)
    (by rw [integerMatrixImage, cast_shift]; exact (E.generatedFamily e).map_poly_jets_le det _ _)
  have hDefectNeTop := extendedLocalDefect_ne_top ℓ (d.summable (ev 0 e) _ (generated_sections_of_finite_basic E.toData2 E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FiniteRankModel.relativeDimension S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg S)
  have hSumNeTop := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hDefectNeTop,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FiniteRankModel.relativeDimension ((E.generatedFamily e).jets 1 (2 * R)))⟩
  have hToRealLe := ENNReal.toReal_mono hSumNeTop key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hSumNeTop (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 hSumNeTop).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← localDefect_eq_toReal, SaturatedFamily.val_jet _ det,
    E.growthRate_generatedFamily] at hToRealLe
  have low := first_moment_rel_le_height (A.pl ℓ) (A.pure2 ℓ (integerMatrixImage (ev u e)
      (E.sectionSpace e))).1 z (padicValInt ℓ u) R
  rw [(A.pure2 ℓ _).2, dim_eval_eq_dimensionIncrement E hoff] at low
  rw [SaturatedFamily.truncatedLocalPairing, jetStepSpace, E.growthRate_generatedFamily, localHeight]
  push_cast at hToRealLe low
  linarith

theorem sum_step_index_eq_sum_range (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.totalRadius : ℤ)) E.totalRadius, f (E.stepIndex i) =
    ∑ e ∈ Finset.range (2 * E.totalRadius), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.totalRadius - i).toNat) (fun e => E.totalRadius - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data2.stepIndex, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_rho_eq_radius_add_first_moments : ∑ e ∈ Finset.range (2 * E.totalRadius), E.sectionLengthIncrement (e + 1) = E.totalRadius + ∑ v, (E.z v).firstMoment := by
  have hAtZero := E.dim_sections_shift 0
  have zero : FiniteRankModel.relativeDimension (E.sectionSpace 0) = 0 := by rw [eq_of_isEmpty (E.sectionSpace 0) ⊥,
      FiniteRankModel.dim_bot]
  rw [zero_add (2 * E.totalRadius)] at hAtZero
  refine (Finset.sum_range_sub (fun e => FiniteRankModel.relativeDimension (E.sectionSpace e)) _).trans ?_
  rw [zero, hAtZero, A.mass, Finset.sum_add_distrib]
  simp [Data2.totalRadius, add_comm]

theorem truncated_pairing_generated_zero (z : A.M.F) (R : ℕ) : (E.generatedFamily 0).truncatedLocalPairing 1 z R = 0 := by
  have e : E.generatedFamily 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext (funext fun e' =>
      (E.saturatedFamily_zero_eq_bot e').trans (SaturatedFamily.const_bot_apply e').symm)
  rw [e, SaturatedFamily.truncatedLocalPairing, SaturatedFamily.jet_const _ (by simp), SaturatedFamily.growthRate_const,
      productSub_bot, bot_inf_eq, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot,
    mul_zero, sub_zero]

theorem truncated_pairing_of_large_degree (hz : IsIntegerStep z R) {e : ℕ} (he : 2 * E.totalRadius < e) :
    (E.generatedFamily e).truncatedLocalPairing 1 z R = z.firstMoment := by
  have top : E.generatedFamily e = SaturatedFamily.const ⊤ := SaturatedFamily.ext (funext fun e' =>
      (E.saturatedFamily_eq_top_of_large he e').trans (SaturatedFamily.const_top_apply e').symm)
  rw [top, SaturatedFamily.truncatedLocalPairing, SaturatedFamily.jet_const _ (by simp), SaturatedFamily.growthRate_const,
      productSub_top, top_inf_eq, jetStepSpace, size_productSub,
    Fin.sum_univ_eq_sum_range fun i => FiniteRankModel.relativeDimension (z.step (R - i)), ← hz.firstMoment_add_eq_step_sum,
        FiniteRankModel.mass2, add_sub_cancel_right]

theorem truncated_pairing_eq_sum_sub_moment (hz : IsIntegerStep z R) : (E.h A.mass).truncatedLocalPairing 1 z R =
    ∑ e ∈ Finset.range (2 * E.totalRadius), (E.generatedFamily (e + 1)).truncatedLocalPairing 1 z R - E.totalRadius * z.firstMoment := by
  have ae : (fun a : ℝ => (E.generatedFamily (E.stepIndex a)).truncatedLocalPairing 1 z R - if a < 0 then z.firstMoment else 0) =ᵐ[volume]
      fun a => (E.generatedFamily (E.stepIndex a)).truncatedLocalPairing 1 z R - if a ≤ 0 then z.firstMoment else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.totalRadius : ℤ)) E.totalRadius, (if (i : ℝ) ≤ 0 then z.firstMoment else 0) = E.totalRadius * z.firstMoment := by
    have : (Finset.Ioc (-(E.totalRadius : ℤ)) E.totalRadius).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.totalRadius : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_eq_sum_ceil_grid one_pos (r := E.totalRadius) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_step_index_eq_sum_range E fun e => (E.generatedFamily e).truncatedLocalPairing 1 z R]
  · simp only [div_one, one_mul, Data2.stepIndex, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.totalRadius : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [truncated_pairing_of_large_degree E hz (by rw [Data2.stepIndex]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.totalRadius : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.stepIndex a = 0 by rw [Data2.stepIndex]; omega, truncated_pairing_generated_zero,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem local_eval_pairing_lower_bound (h₀ : E.IsAdapted (0, 1)) (hu : u ≠ 0) (hoff : E.IsAdapted (u,
    1)) (fin : A.isFiniteBasic z) (hz : IsIntegerStep z R) :
    padicValInt ℓ u * ((E.h A.mass).truncatedLocalPairing 1 z R - z.firstMoment * ∑ v, (E.z v).firstMoment) -
      2 * R * ∑ e ∈ Finset.range (2 * E.totalRadius), A.localDefect ℓ (ev 0 (e + 1)) (E.sectionSpace (e + 1)) ≤
      (A.pl ℓ).b (E.eval2 (u, 1)) ((A.pl ℓ).centeredLift ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hEvalBounded := E.supportFiltration_eval_boundedBy hoff.1
  rw [E.supportFiltration_eval_of_adapted hoff] at hEvalBounded
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.totalRadius)) =>
    truncated_pairing_le_local_height d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [local_b_eq_sum_height ℓ hEvalBounded _ ((A.pl ℓ).centeredLift_bounds _ 0).2.1]
  simp only [E.eval_step_eq_map hoff, ← cast_ev]
  rw [sum_step_index_eq_sum_range E fun e => A.localHeight ℓ (integerMatrixImage (ev u e)
      (E.sectionSpace e)) _, truncated_pairing_eq_sum_sub_moment E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_rho_eq_radius_add_first_moments]
  ring

end AuxiliaryTheory.EvaluationDefects
