/- Reading edition
Glues a filtration along a chain of subobjects with real offsets, computing ranks, degrees
and distances of the result, showing it is additive in offsets and can be made arbitrarily
small in norm.
-/

module

public import P.Auxiliary.G.GradedSubmoduleIndependence
public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
public import P.Auxiliary.S.ScaledProfileIntegralBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub MetricCone

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]
namespace DescendingFlag
variable (C : M.DescendingFlag)

theorem rank_glue_eq_sum (S : Fin C.n → M.Sub ι) :
    size2 (M := C.inducedMap) (C.gradedFamily S) = ∑ j, (size2 (S j ⊓ C.up ι j) - size2 (S j ⊓ C.low ι j)) := by
  simp only [measure_graded_family, measure_interval_projection_sub_low]

theorem rank_glue_sub_le {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    size2 (M := C.inducedMap) (C.gradedFamily S) - size2 (M := C.inducedMap) (C.gradedFamily S') ≤ ∑ j, (size2 (S j) - size2 (S' j)) := by
  rw [rank_glue_eq_sum, rank_glue_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := ValuedLattice.val_inf_sub_le_of_le (C.up ι j) (h j)
  have h₂ := dim_mono (inf_le_inf_right (C.low ι j) (h j))
  simp only [val_eq_dim, inf_comm (C.up ι j)] at h₁
  linarith

theorem glue_steps_antitone (c : Fin C.n → ℝ) (y : M.F) :
    IsFiltration (L := C.inducedMap.Sub Unit) fun a => C.gradedFamily fun j => y.step (a + c j) := by
  refine Filtration2.isFiltration_of_val_bounds (fun j => y.translate2 (-c j))
    (fun a b h => C.graded_family_le_of_projection_le fun j => C.cell_mono_ae j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [val_eq_dim] using C.rank_glue_sub_le fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [val_eq_dim, C.graded_family_eq_bot, dim_bot] using
      C.rank_glue_sub_le (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [val_eq_dim, C.graded_family_eq_top, AuxiliaryTheory.mass2] using
      C.rank_glue_sub_le (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def shift2 (c : Fin C.n → ℝ) (y : M.F) : C.inducedMap.F := Filtration2.of_dist_le2 _ (C.glue_steps_antitone c y)
theorem step_shiftedGlue (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.shift2 c y).step a = C.gradedFamily fun j => y.step (a + c j) := rfl
theorem step_embed (y : M.F) (a : ℝ) : (C.gradedFiltration y).step a = C.gradedMap Unit (y.step a) := rfl
theorem shift_zero_le (y : M.F) : C.shift2 0 y = C.gradedFiltration y := by
  ext1
  funext a
  simp [step_shiftedGlue, step_embed, graded_eq_constant_family]
theorem embed_smul (t : ℝ≥0) (y : M.F) : C.gradedFiltration (t • y) = t • C.gradedFiltration y := Filtration2.map_smul2 _ _ _ t y
theorem degree_embed (y : M.F) : (C.gradedFiltration y).mean2 = y.mean2 := Filtration2.degree_map2 _ _ _ y
theorem embed_extendedGroupLaw (y : M.F) : (C.gradedFiltration y).extendedGroupLaw = y.extendedGroupLaw := Filtration2.distribution_map _ _ _ y
theorem norm_embed (y : M.F) : norm2 (C.gradedFiltration y) = norm2 y := (Filtration2.inner_le_map_and_norm_map _ _ _ y y).2
theorem dist_embed_le (y y' : M.F) : dist (C.gradedFiltration y) (C.gradedFiltration y') ≤ dist y y' := by
  simpa [gradedFiltration] using (Filtration2.lipschitz_map _ _ _).dist_le_mul y y'

def importedProjectiveLevelBound (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (size2 (C.up Unit j) - size2 (C.low Unit j))

private theorem degree_shiftedGlue_aux (c : Fin C.n → ℝ) (y : M.F) : (C.shift2 c y).mean2 =
    ∑ j, (pairing2 (Filtration2.indicator2 (C.up Unit j)) y - pairing2 (Filtration2.indicator2 (C.low Unit j)) y) - C.importedProjectiveLevelBound c := by
  have hm : AuxiliaryTheory.mass2 (C.inducedMap.Sub Unit) = ∑ j, (size2 (C.up Unit j) - size2 (C.low Unit j)) := by
    rw [AuxiliaryTheory.mass2, ← C.graded_family_eq_top (S := fun _ => ⊤) fun _ => le_top, val_eq_dim, rank_glue_eq_sum]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => Filtration2.integrable_centered_val_inf_step S (y.translate2 (-c j))
  have e : ∀ a, val ((C.shift2 c y).step a) - (if a ≤ 0 then AuxiliaryTheory.mass2 (C.inducedMap.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.translate2 (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.translate2 (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [step_shiftedGlue, val_eq_dim, rank_glue_eq_sum, hm]
    simp only [val_eq_dim, Filtration2.step_translate, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [Filtration2.firstMoment_eq_integral_val_step]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), importedProjectiveLevelBound, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← Filtration2.inner_indicator_eq_integral, ← Filtration2.inner_indicator_eq_integral, Filtration2.inner_translate_right,
    Filtration2.inner_translate_right, Filtration2.degree_indicator, Filtration2.degree_indicator, val_eq_dim, val_eq_dim]
  ring

theorem degree_shiftedGlue (c : Fin C.n → ℝ) (y : M.F) : (C.shift2 c y).mean2 = y.mean2 - C.importedProjectiveLevelBound c := by
  have h := C.degree_shiftedGlue_aux 0 y
  rw [shift_zero_le, degree_embed] at h
  rw [degree_shiftedGlue_aux, h]
  simp [importedProjectiveLevelBound]

theorem shiftedGlue_add_of_inf_le (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.leadingCoefficientSpace j (y.step a) ⊓ C.leadingCoefficientSpace j (z.step b) ≤ C.leadingCoefficientSpace j (y.step a ⊓ z.step b)) :
    C.shift2 c y ⊞₂ C.shift2 c' z = C.shift2 (c + c') (y ⊞₂ z) := by
  refine Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) (le_of_eq ?_)
  · rw [step_shiftedGlue, step_shiftedGlue, step_shiftedGlue, graded_family_inf, ← C.graded_family_projection fun j => (y ⊞₂ z).step _]
    refine C.graded_family_le_of_projection_le fun j => C.cell_mono_ae j ((h j _ _).trans (C.cell_mono_ae j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact Filtration2.inf_step_le_box_step_add y z _ _
  · simp only [degree_shiftedGlue, Filtration2.degree_box, importedProjectiveLevelBound, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem shiftedGlue_zero_add (c c' : Fin C.n → ℝ) (y : M.F) : C.shift2 c 0 ⊞₂ C.shift2 c' y = C.shift2 (c + c') y := by
  rw [C.shiftedGlue_add_of_inf_le c c', zero_box]
  intro j a b
  rw [Filtration2.zero_step]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem dist_shiftedGlue_le (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.shift2 c y) (C.shift2 c y') ≤ dist y y' := by
  have e : ∀ y, C.shift2 c y = C.shift2 c 0 ⊞₂ C.gradedFiltration y := fun y => by rw [← shift_zero_le, shiftedGlue_zero_add, add_zero]
  rw [e y, e y']
  exact (dist_box_eq_of_compatible _ _ _ _).trans (by simpa using C.dist_embed_le y y')

theorem shiftedGlue_eq_zero_of_steps {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.shift2 c z = 0 := by
  ext1
  funext a
  rw [step_shiftedGlue, Filtration2.zero_step]
  split_ifs with ha
  · exact C.graded_family_eq_top fun j => (pow_unit _).trans_le (h j _ (by linarith))
  · exact C.graded_family_eq_bot fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (pow_unit _).symm

end DescendingFlag

theorem exists_chain_shiftedGlue_norm_le (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.DescendingFlag) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ norm2 (C.shift2 c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((Filtration2.tendsto_dist_truncate V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(AuxiliaryTheory.mass2 (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(AuxiliaryTheory.mass2 (M.Sub Unit)) + 1) with hDeltaPos
  have hδ : 0 < δ := by positivity
  set Z := (V.truncate2 n).discretize δ 0 hδ with hDataZ
  have controlled_approx_of_same_point : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.truncate2 n) Z
    have h₂ := Filtration2.dist_discretize_le (θ := 0) hδ (V.truncate2 n)
    have h₃ : δ * √(AuxiliaryTheory.mass2 (M.Sub Unit)) ≤ η / 2 := by
      rw [hDeltaPos, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.truncate2 n).step (δ * ⌈a / δ⌉) := fun a => by simp [hDataZ]
  have exists_bounded_coeffs_det_ne_zero : ∀ k : ℤ, Z.step (δ * k) = (V.truncate2 n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.DescendingFlag :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [exists_bounded_coeffs_det_ne_zero]
        exact (Filtration2.truncate_supportedIn V n).low _ (by simp; linarith)
      last := by
        rw [exists_bounded_coeffs_det_ne_zero]
        exact (Filtration2.truncate_supportedIn V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [exists_bounded_coeffs_det_ne_zero, Filtration2.step_truncate]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [norm2, ← C.shiftedGlue_eq_zero_of_steps (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.dist_shiftedGlue_le _ _ _).trans controlled_approx_of_same_point
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [exists_bounded_coeffs_det_ne_zero, step]
      refine (V.truncate2 n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end FiniteRankModel
end AuxiliaryTheory
