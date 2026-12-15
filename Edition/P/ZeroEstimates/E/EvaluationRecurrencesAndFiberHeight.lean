/- Reading edition
Combines evaluation kernel identities and relative size decompositions to bound fiber
height above and below by successive section size differences with slope error terms.
-/

module
public import P.ZeroEstimates.C.CutoutRelativeSizeAndHeight
public import P.ZeroEstimates.C.CutoutCompatibilityWithIntegerMatrices
public import P.ZeroEstimates.R.RelativeSizeImageKernelDecomposition
public import P.ZeroEstimates.P.ProgressionPolynomialDivisionMatrices
import P.Auxiliary.S.SaturatedShiftStepIndex
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

variable {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace TensorBounds

theorem realization_le_cutout {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.placeImage S ≤ cut2 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (SubmoduleModel.Sub.pow_mono hon)) ?_
  have h := Closed2.shift_antitone (show -E ≤ 0 by linarith) hB.1
  rwa [Closed2.shift_zero hB.1] at h

theorem base_le_neg_tensorPow {T : Closed2} {E : ℝ} (hE : 0 ≤ E) : T.o ≤ T.scale2 (-E) T.o := by
  have hOriginMem3 : T.o ∈ T.C Unit := T.closure3 Unit AuxiliaryTheory.BaseLattice.base_mem_unit
  have h := Closed2.shift_antitone (show -E ≤ 0 by linarith) hOriginMem3
  rwa [Closed2.shift_zero hOriginMem3] at h

theorem tensorPow_le_base_of_bound {T : Closed2} {n : T.Sub Unit} {E : ℝ} (hNMemCone : n ∈ T.C Unit) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) :
    T.scale2 E n ≤ T.o := by
  have hOriginMem3 : T.o ∈ T.C Unit := T.closure3 Unit AuxiliaryTheory.BaseLattice.base_mem_unit
  have h := (Closed2.shift_le_shift_iff E hNMemCone (T.tensorPow_mem _ _ hOriginMem3)).2 hNLeTensorPow
  rwa [← Closed2.shift_add5 _ _ hOriginMem3, add_neg_cancel, Closed2.shift_zero hOriginMem3] at h

theorem cut_out_in_weight_mono {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) (n : T.Sub Unit)
    (E : ℝ) {ι : Type} [Fintype ι] {S S' : M.Sub ι} (h : S ≤ S') : cut2 b n E S ≤ cut2 b n E S' :=
  inf_le_inf_left _ ((Closed2.shift_le_shift_iff (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.placeImage.monotone h))

theorem base_cutout_le_cutout {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} (E : ℝ) {ι : Type} [Fintype ι] (hon : T.o ≤ n) (S : M.Sub ι) :
    cut2 b T.o E S ≤ cut2 b n E S :=
  inf_le_inf_right _ (SubmoduleModel.Sub.pow_mono hon)

theorem tensorPow_cutout_le_base_cutout {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (S : M.Sub ι) : T.scale2 E (cut2 b n E S) ≤ cut2 b T.o E S := by
  have hNMemCone : n ∈ T.C Unit := T.closure3 Unit hn
  rw [← cutout_inf_tensorPow_eq b hE hn hon hNLeTensorPow S hE]
  refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans inf_le_right)
  rw [Closed2.shift_pow _ hNMemCone]
  exact SubmoduleModel.Sub.pow_mono (tensorPow_le_base_of_bound hNMemCone hNLeTensorPow)

theorem rel_cutout_tensorPow_self {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (cut2 b n E S) (T.scale2 t (cut2 b n E S)) = ENNReal.ofReal (t * FiniteRankModel.size2 S) := by
  rw [← rel_cutout_tensorPow_pow b hE hn hon hNLeTensorPow S ht]
  apply MeasuredSystem.rel_eq_of_inf_eq
  rw [cutout_inf_tensorPow_eq b hE hn hon hNLeTensorPow S ht, inf_eq_right.2 (T.pow_le_pow_of_le t ht _ (cut_out_in_weight_mem_class b hn S))]

theorem rel_cutout_base_ne_top {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (S : M.Sub ι) : T.rel (cut2 b n E S) (cut2 b T.o E S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [rel_cutout_tensorPow_self b hE hn hon hNLeTensorPow S hE]; exact ENNReal.ofReal_ne_top)
    (MeasuredSystem.rel_anti_right _ _ (tensorPow_cutout_le_base_cutout b hE hn hon hNLeTensorPow S))

theorem exists_left_inverse_shiftMatrix2 (u : ℤ) (N : ℕ) : ∃ s : Matrix (Fin N) (Fin (N + 1)) ℤ, s * shiftMatrix (1 : ℤ) (-u) N = 1 := by
  refine ⟨quotientMatrix (progressionRootPolynomial u 1 1) N (N + 1), ?_⟩
  have h := (division_matrix_identities u 1 1 N).2.2.1
  have hq : multMatrix (progressionRootPolynomial u 1 1) N (N + 1) = shiftMatrix (1 : ℤ) (-u) N := by
    have hp : progressionRootPolynomial u 1 1 = Polynomial.X - Polynomial.C u := by simp [progressionRootPolynomial]
    ext r i
    rw [hp]
    simp only [multMatrix, shiftMatrix, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← pow_succ',
      Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hq] at h
  exact h

theorem cutout_eval_kernel_eq_shift_map {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o)
    (G : GradedSectionData M) (N : ℕ) (u : ℤ) :
    cut2 b n E (G.S (N + 1)) ⊓ (⊥ : T.Sub Unit).comap2 (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) =
      (cut2 b n E (G.S N)).map (shiftMatrix (1 : ℤ) (-u) N) := by
  obtain ⟨s, hs⟩ := exists_left_inverse_shiftMatrix2 u N
  rw [cutout_inf_kernel_eq b hE hn, G.inf_step_eq N u, map_cutout_eq_of_left_inverse b hE hn hon hNLeTensorPow _ s hs]

theorem rel_cutout_succ_eq_eval_add {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o)
    (G : GradedSectionData M) (N : ℕ) (u : ℤ) :
    T.rel (cut2 b n E (G.S (N + 1))) (cut2 b T.o E (G.S (N + 1))) =
      T.rel ((cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)))
          ((cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1))) +
        T.rel (cut2 b n E (G.S N)) (cut2 b T.o E (G.S N)) := by
  obtain ⟨s, hs⟩ := exists_left_inverse_shiftMatrix2 u N
  rw [rel_eq_rel_map_add_rel_kernel (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) (base_cutout_le_cutout b E hon _),
    cutout_eval_kernel_eq_shift_map b hE hn hon hNLeTensorPow G N u,
    cutout_eval_kernel_eq_shift_map b hE AuxiliaryTheory.BaseLattice.base_mem_unit le_rfl (base_le_neg_tensorPow hE) G N u, rel_map_eq _ s hs]

theorem rel_eval_tensorPow_add_dim {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o)
    (G : GradedSectionData M) (N : ℕ) (u : ℤ) :
    T.rel ((cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)))
        ((T.scale2 E (cut2 b n E (G.S (N + 1)))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1))) +
      ENNReal.ofReal (E * FiniteRankModel.size2 (G.S N)) = ENNReal.ofReal (E * FiniteRankModel.size2 (G.S (N + 1))) := by
  obtain ⟨s, hs⟩ := exists_left_inverse_shiftMatrix2 u N
  have hXC : cut2 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := cut_out_in_weight_mem_class b hn _
  have hCutMem : cut2 b n E (G.S N) ∈ T.C (Fin N) := cut_out_in_weight_mem_class b hn _
  have h1 := rel_eq_rel_map_add_rel_kernel (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) (T.pow_le_pow_of_le E hE _ hXC)
  have hk : T.scale2 E (cut2 b n E (G.S (N + 1))) ⊓ (⊥ : T.Sub Unit).comap2 (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) =
      (T.scale2 E (cut2 b n E (G.S N))).map (shiftMatrix (1 : ℤ) (-u) N) := by
    rw [← Closed2.shift_map E _ hCutMem, ← cutout_eval_kernel_eq_shift_map b hE hn hon hNLeTensorPow G N u]
    have e := Closed2.shift_inf_comap E (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) hXC (T.bot_mem' Unit)
    rw [Closed2.shift_bot] at e
    exact e.symm
  rw [hk, cutout_eval_kernel_eq_shift_map b hE hn hon hNLeTensorPow G N u, rel_map_eq _ s hs, rel_cutout_tensorPow_self b hE hn hon hNLeTensorPow _ hE,
    rel_cutout_tensorPow_self b hE hn hon hNLeTensorPow _ hE] at h1
  exact h1.symm

theorem rel_fiber_join_add_eval_eq_rank_mul {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o)
    (G : GradedSectionData M) (N : ℕ) (u : ℤ) :
    T.rel (cut2 b n E (G.fib u))
        ((cut2 b n E (G.S N)).map (evalRow ((u, 1) : ℤ × ℤ) N) ⊔ T.scale2 E (cut2 b n E (G.fib u))) +
      T.rel ((cut2 b n E (G.S N)).map (evalRow ((u, 1) : ℤ × ℤ) N)) (T.scale2 E n) = ENNReal.ofReal (E * G.rk) := by
  have hMapLe : (cut2 b n E (G.S N)).map (evalRow ((u, 1) : ℤ × ℤ) N) ≤ cut2 b n E (G.fib u) :=
    (map_cutout_le b hE hn _ _).trans (cut_out_in_weight_mono b n E (G.mapLeFiber N u))
  have hXC : cut2 b n E (G.fib u) ∈ T.C Unit := cut_out_in_weight_mem_class b hn _
  have hpX := T.pow_le_pow_of_le E hE _ hXC
  have e := T.rel_add (le_sup_right : T.scale2 E (cut2 b n E (G.fib u)) ≤
    (cut2 b n E (G.S N)).map (evalRow ((u, 1) : ℤ × ℤ) N) ⊔ T.scale2 E (cut2 b n E (G.fib u))) (sup_le hMapLe hpX)
  rw [rel_cutout_tensorPow_self b hE hn hon hNLeTensorPow _ hE, G.dim_eval_eq_growthRate, MeasuredSystem.rel_sup_left] at e
  rw [e]
  congr 1
  apply MeasuredSystem.rel_eq_of_inf_eq
  rw [← cutout_inf_tensorPow_eq b hE hn hon hNLeTensorPow _ hE, Closed2.pow_unit, ← inf_assoc, inf_eq_left.2 hMapLe]

end TensorBounds

open TensorBounds in
theorem fiber_height_bounds_of_section_difference (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (G : GradedSectionData M) (N : ℕ) (u : ℤ) :
    relativeSectionSize b n E (G.S (N + 1)) - relativeSectionSize b n E (G.S N) - tau2 b T.o E G (N + 1) u E ≤
        T.heightAt (b.placeImage (G.fib u)) n ∧
      T.heightAt (b.placeImage (G.fib u)) n ≤
        relativeSectionSize b n E (G.S (N + 1)) - relativeSectionSize b n E (G.S N) + tau2 b n E G (N + 1) u E := by
  classical
  have hOMem : T.o ∈ T.L Unit := AuxiliaryTheory.BaseLattice.base_mem_unit
  have hOLeTensor : T.o ≤ T.scale2 (-E) T.o := base_le_neg_tensorPow hE
  have hrk : 0 ≤ G.rk := by rw [← G.dim_eval_eq_growthRate u]; unfold FiniteRankModel.size2; exact ENNReal.toReal_nonneg
  have hERkNonneg : 0 ≤ E * G.rk := mul_nonneg hE hrk
  have hHeightEq : T.heightAt (b.placeImage (G.fib u)) n =
      (T.rel (cut2 b n E (G.fib u)) (cut2 b T.o E (G.fib u))).toReal := by
    have h0 := heightAt_eq_rel_cutout b hE hOMem le_rfl hOLeTensor (G.fib u)
    rw [Closed2.heightAt_origin (b.pure _).1] at h0
    have hz : T.rel (cut2 b T.o E (G.fib u)) (b.placeImage (G.fib u)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0.2.symm with h | h
      · exact h
      · exact absurd h h0.1
    have hY : cut2 b T.o E (G.fib u) = b.placeImage (G.fib u) := le_antisymm (T.strict hz) (realization_le_cutout b hE le_rfl _)
    rw [(heightAt_eq_rel_cutout b hE hn hon hNLeTensorPow (G.fib u)).2, hY]
  have hXC : cut2 b n E (G.fib u) ∈ T.C Unit := cut_out_in_weight_mem_class b hn _
  have hCutMem2 : cut2 b T.o E (G.fib u) ∈ T.C Unit := cut_out_in_weight_mem_class b hOMem _
  have hCutSuccMem : cut2 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := cut_out_in_weight_mem_class b hn _
  have hMapMem : (cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ∈ T.C Unit :=
    T.mapMem _ _ hCutSuccMem
  have hTensorFiberLeCut : T.scale2 E (cut2 b n E (G.fib u)) ≤ cut2 b T.o E (G.fib u) := tensorPow_cutout_le_base_cutout b hE hn hon hNLeTensorPow _
  have hYX : cut2 b T.o E (G.fib u) ≤ cut2 b n E (G.fib u) := base_cutout_le_cutout b E hon _
  have hEvalCutLeFiber : (cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤ cut2 b n E (G.fib u) :=
    (map_cutout_le b hE hn _ _).trans (cut_out_in_weight_mono b n E (G.mapLeFiber (N + 1) u))
  have hEvalOrderCutLeFiber : (cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤ cut2 b T.o E (G.fib u) :=
    (map_cutout_le b hE hOMem _ _).trans (cut_out_in_weight_mono b T.o E (G.mapLeFiber (N + 1) u))
  have hEvalOrderCutBound : (cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) :=
    SubmoduleModel.Sub.map_mono2 _ (base_cutout_le_cutout b E hon _)
  have hTensorMapLe2 : (T.scale2 E (cut2 b n E (G.S (N + 1)))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) :=
    SubmoduleModel.Sub.map_mono2 _ (tensorPow_cutout_le_base_cutout b hE hn hon hNLeTensorPow _)
  have hTensorMapLe : (T.scale2 E (cut2 b n E (G.S (N + 1)))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      T.scale2 E (cut2 b n E (G.fib u)) := by
    rw [← Closed2.shift_map E _ hCutSuccMem]
    exact (Closed2.shift_le_shift_iff E hMapMem hXC).2 hEvalCutLeFiber
  have hTensorFiberMono : T.scale2 E (cut2 b T.o E (G.fib u)) ≤ T.scale2 E (cut2 b n E (G.fib u)) :=
    (Closed2.shift_le_shift_iff E hCutMem2 hXC).2 hYX
  have hStepRel := rel_cutout_succ_eq_eval_add b hE hn hon hNLeTensorPow G N u
  have hNormSqNext := rel_cutout_base_ne_top b hE hn hon hNLeTensorPow (G.S (N + 1))
  have hNormSqCur := rel_cutout_base_ne_top b hE hn hon hNLeTensorPow (G.S N)
  rw [hStepRel] at hNormSqNext
  have hg := (ENNReal.add_ne_top.1 hNormSqNext).1
  have hDiffEq : relativeSectionSize b n E (G.S (N + 1)) - relativeSectionSize b n E (G.S N) =
      (T.rel ((cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)))
        ((cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)))).toReal := by
    unfold relativeSectionSize
    rw [hStepRel, ENNReal.toReal_add hg hNormSqCur]
    ring
  have hDegNext := rel_fiber_join_add_eval_eq_rank_mul b hE hn hon hNLeTensorPow G (N + 1) u
  have hDegCutoff := rel_fiber_join_add_eval_eq_rank_mul b hE hOMem le_rfl hOLeTensor G (N + 1) u
  have h3 := ENNReal.add_ne_top.1 (hDegNext ▸ ENNReal.ofReal_ne_top)
  have h4 := ENNReal.add_ne_top.1 (hDegCutoff ▸ ENNReal.ofReal_ne_top)
  have hRealNext := congrArg ENNReal.toReal hDegNext
  rw [ENNReal.toReal_add h3.1 h3.2, ENNReal.toReal_ofReal hERkNonneg] at hRealNext
  have hRealCutoff := congrArg ENNReal.toReal hDegCutoff
  rw [ENNReal.toReal_add h4.1 h4.2, ENNReal.toReal_ofReal hERkNonneg] at hRealCutoff
  have hTauNEq : tau2 b n E G (N + 1) u E = E * G.rk -
      (T.rel ((cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1))) (T.scale2 E n)).toReal := rfl
  have hTauOrderEq : tau2 b T.o E G (N + 1) u E = E * G.rk -
      (T.rel ((cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1))) (T.scale2 E T.o)).toReal := rfl
  have hRelLe : T.rel (cut2 b n E (G.fib u)) (cut2 b T.o E (G.fib u)) ≤
      T.rel (cut2 b n E (G.fib u))
          ((cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.scale2 E (cut2 b n E (G.fib u))) +
        T.rel ((cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)))
          ((cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (MeasuredSystem.rel_triangle _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((cut2 b n E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            cut2 b T.o E (G.fib u)) (cut2 b T.o E (G.fib u)) :=
          MeasuredSystem.rel_mono_left _ (sup_le_sup_left hTensorFiberLeCut _) _
      _ = _ := MeasuredSystem.rel_sup_left _ _ _
      _ ≤ _ := MeasuredSystem.rel_anti_right _ _ hEvalOrderCutLeFiber
  have hToRealMono := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3.1, hg⟩) hRelLe
  rw [ENNReal.toReal_add h3.1 hg] at hToRealMono
  have hRelAdd2 := T.rel_add hTensorFiberLeCut hYX
  rw [rel_cutout_tensorPow_self b hE hn hon hNLeTensorPow _ hE, G.dim_eval_eq_growthRate] at hRelAdd2
  have hFinite := ENNReal.add_ne_top.1 (hRelAdd2 ▸ ENNReal.ofReal_ne_top)
  have hDiagReal := congrArg ENNReal.toReal hRelAdd2
  rw [ENNReal.toReal_add hFinite.1 hFinite.2, ENNReal.toReal_ofReal hERkNonneg] at hDiagReal
  have RationalCertificateDefinability := rel_eval_tensorPow_add_dim b hE hn hon hNLeTensorPow G N u
  have hGrowthFinite := ENNReal.add_ne_top.1 (RationalCertificateDefinability ▸ ENNReal.ofReal_ne_top)
  have hGrowthReal := congrArg ENNReal.toReal RationalCertificateDefinability
  rw [ENNReal.toReal_add hGrowthFinite.1 hGrowthFinite.2, ENNReal.toReal_ofReal (mul_nonneg hE (by unfold FiniteRankModel.size2; exact ENNReal.toReal_nonneg)),
    ENNReal.toReal_ofReal (mul_nonneg hE (by unfold FiniteRankModel.size2; exact ENNReal.toReal_nonneg))] at hGrowthReal
  have hRelAdd := T.rel_add hTensorMapLe2 hEvalOrderCutBound
  have hAddFinite := ENNReal.add_ne_top.1 (hRelAdd ▸ hGrowthFinite.1)
  have hRelAddReal := congrArg ENNReal.toReal hRelAdd
  rw [ENNReal.toReal_add hAddFinite.1 hAddFinite.2] at hRelAddReal
  have hRelTensorLe : T.rel (cut2 b T.o E (G.fib u)) (T.scale2 E (cut2 b n E (G.fib u))) ≤
      T.rel (cut2 b T.o E (G.fib u))
          ((cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.scale2 E (cut2 b T.o E (G.fib u))) +
        T.rel ((cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)))
          ((T.scale2 E (cut2 b n E (G.S (N + 1)))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (MeasuredSystem.rel_triangle _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((cut2 b T.o E (G.S (N + 1))).map (evalRow ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            T.scale2 E (cut2 b n E (G.fib u))) (T.scale2 E (cut2 b n E (G.fib u))) :=
          MeasuredSystem.rel_mono_left _ (sup_le_sup_left hTensorFiberMono _) _
      _ = _ := MeasuredSystem.rel_sup_left _ _ _
      _ ≤ _ := MeasuredSystem.rel_anti_right _ _ hTensorMapLe
  have hToRealMonoTensor := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4.1, hAddFinite.2⟩) hRelTensorLe
  rw [ENNReal.toReal_add h4.1 hAddFinite.2] at hToRealMonoTensor
  have hsucc := mul_le_mul_of_nonneg_left (G.hDimStep N) hE
  rw [hHeightEq, hDiffEq, hTauNEq, hTauOrderEq]
  constructor <;> linarith [hsucc, hRealNext, hRealCutoff, hToRealMono, hDiagReal, hToRealMonoTensor, hRelAddReal, hGrowthReal]

end ZeroEstimates.Field.SlopeEstimates
