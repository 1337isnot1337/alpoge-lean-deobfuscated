/- Reading edition
For an adapted point, identify the evaluation kernel and image. For integer steps of radius
R at unit mass, the absolute first moment and the norm after centering are at most R.
-/

module

public import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
import P.AdditionalResults.P.PairedImportBundleE
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace IntegralEvaluation
open ArithmeticModel LocalModels SubmoduleModel.Sub

theorem exists_left_inverse_shiftMatrix {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * shiftMatrix α β e = 1 := by
  have low : ((shiftMatrix α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [shiftMatrix]
    · have : (i : ℕ) < j := hij
      simp [shiftMatrix, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((shiftMatrix α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [shiftMatrix]
    · have : (j : ℕ) < i := hij
      simp [shiftMatrix, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have hMatrixExists : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * shiftMatrix α β e = ((shiftMatrix α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (coordinateMatrix ℤ f) _).trans (by rw [coordinateMatrix_mul, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := hMatrixExists Fin.succ
  obtain ⟨s', hs'⟩ := hMatrixExists Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem symPowMatrix_adjugate_mul {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    symPowMatrix g.adjugate e * symPowMatrix g e = 1 := by
  rw [← symPowMatrix_mul, Matrix.mul_adjugate, hg, one_smul, symPowMatrix_one]

theorem cast_evalRow_rat (p : ℤ × ℤ) (e : ℕ) : intMatrixCast ℚ (evalRow p e) = evalRow (intPairToRat p) e :=
  map_evalRow (Int.castRingHom ℚ) p e

theorem cast_shiftMatrix_rat (α β : ℤ) (e : ℕ) : intMatrixCast ℚ (shiftMatrix α β e) = shiftMatrix (α : ℚ) β e :=
  map_shiftMatrix (Int.castRingHom ℚ) α β e

theorem cast_symPowMatrix_rat (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : intMatrixCast ℚ (symPowMatrix g e) =
    symPowMatrix (intMatrixCast ℚ g) e :=
  map_symPowMatrix (Int.castRingHom ℚ) g e

theorem matrixAction_mem_of_terms {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ : Type} [Fintype ι]
    {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => matrixAction M.W t x i) ∈ N.1 := by
  have sum : (fun _ : Unit => matrixAction M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [matrixAction_apply]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem mul_smul_mem_of_smul_mem {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem smul_mem_map_smul_one {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [matrixAction_smul_apply, matrixAction_one_apply]⟩

variable {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

theorem cast_u_eq_eval (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.formValue v (intPairToRat p) := by
  simp [IntegralSupportData.u, Data2.formValue, E.cast, intMatrixCast, intPairToRat]

theorem u_ne_zero_of_adapted (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← cast_u_eq_eval, h, Int.cast_zero])

theorem eval_kernel_eq_shift_image (hp : E.IsAdapted (intPairToRat p)) (j : ℕ) :
    kernelOnSubspace (evalRow p (j + 1)) (E.sectionSpace (j + 1)) =
        integerMatrixImage (shiftMatrix p.2 (-p.1) j) (E.sectionSpace j) := by
  have off : E.IsAdapted (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [intPairToRat, Prod.ext_iff] using h
    · simp only [Data2.formValue, intPairToRat, Int.cast_neg] at h ⊢
      linarith
  rw [kernelOnSubspace, integerMatrixImage, cast_evalRow_rat,
      comap_evalRow_bot_eq_map_shiftMatrix hp.1, cast_shiftMatrix_rat, ← E.sections_comap_linear off j,
      map_comap_eq2, inf_comm,
    Int.cast_neg]
  rfl

theorem eval_image_eq_step (hp : E.IsAdapted (intPairToRat p)) (j : ℕ) :
    integerMatrixImage (evalRow p (j + 1)) (E.sectionSpace (j + 1)) = (E.eval2 (intPairToRat p)).step (E.totalRadius - j) := by
  have idx : E.stepIndex (E.totalRadius - j) = j + 1 := by
    rw [Data2.stepIndex, show (E.totalRadius - j : ℝ) = ((E.totalRadius - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.eval_step_eq_map hp, integerMatrixImage, cast_evalRow_rat]
  exact congrArg (fun e => (E.sectionSpace e).map (evalRow (intPairToRat p) e)) idx.symm

theorem supportFiltration_eval_boundedBy (hp : E.IsAdapted (intPairToRat p)) : IsIntegerStep (E.eval2
    (intPairToRat p)) E.totalRadius := E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_eval_boundedBy hp.1

theorem eval_firstMoment_eq_sum (hp : E.IsAdapted (intPairToRat p)) : (E.eval2 (intPairToRat p)).firstMoment = ∑ v, (E.z v).firstMoment :=
  E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_degree_eq_sum hp.1

theorem sum_Ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_rank_steps_eq {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) :
    ∑ j ∈ Finset.range (2 * R), FiniteRankModel.relativeDimension (y.step (R - j)) = R + y.firstMoment := by
  rw [← hy.firstMoment_add_eq_step_sum, A.mass, mul_one, add_comm]

theorem sum_range_partial_sums (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_section_dim_sub_eq_norm_sq_sub (hp : E.IsAdapted (intPairToRat p)) :
    ∑ j ∈ Finset.range (2 * E.totalRadius), (FiniteRankModel.relativeDimension (E.sectionSpace j) - j *
        FiniteRankModel.relativeDimension ((E.eval2 (intPairToRat p)).step (E.totalRadius - j))) =
      norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.totalRadius ^ 2 := by
  simp only [E.dim_sections_eq_sum_steps hp.1, E.supportFiltration_eval_of_adapted hp]
  rw [(supportFiltration_eval_boundedBy E hp).norm_sq_eq_weighted_step_sum, A.mass, mul_one, add_sub_cancel_left,
      Finset.sum_sub_distrib, sum_range_partial_sums,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem abs_firstMoment_le {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) : |y.firstMoment| ≤ R := by
  have sum := sum_rank_steps_eq hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), FiniteRankModel.relativeDimension (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => FiniteRankModel.dim_nonneg _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => FiniteRankModel.relativeDimension (y.step (R - j))) 1
    fun _ _ => (FiniteRankModel.dim_mono le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem norm_centerByFirstMoment_le_radius {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) : norm2 y.centerByFirstMoment ≤ R := by
  have hy' := grid_bounded_one_iff_integer_step.2 hy
  have hYSupported : y.SupportedIn R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : mass2 (A.M.Sub Unit) = 1 := A.mass
  exact (Filtration2.norm_centerByFirstMoment_le one y).trans (hYSupported.norm_le_of_boundedBy R.cast_nonneg one.le)

end IntegralEvaluation
end AuxiliaryTheory
