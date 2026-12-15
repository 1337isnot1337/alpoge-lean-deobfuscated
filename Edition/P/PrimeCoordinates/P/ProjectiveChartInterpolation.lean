/- Reading edition
Builds interpolation data from chart matrices at distinct projective points, proving row
independence, monotonicity, distance and pairing bounds, translation rules, small cases
and invariance under GL2 and Frobenius twists.
-/

module
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.Auxiliary.F.FiltrationStepLimitsAndTranslation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLimits
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k k' : ℕ}

private theorem point_to_model_ne_zero (s : OnePoint K) : point2 s ≠ 0 := by
  cases s <;> simp [point2, Prod.ext_iff]

private theorem chartMatrix_row_kills_point (s : OnePoint K) : chartMatrix s 0 0 * (point2 s).1 + chartMatrix s 0 1 * (point2 s).2 = 0 := by
  cases s <;> simp [chartMatrix, point2]

theorem chart_first_row_cross_products_ne {v w : OnePoint K} (h : v ≠ w) :
    chartMatrix v 0 0 * chartMatrix w 0 1 ≠ chartMatrix v 0 1 * chartMatrix w 0 0 := by
  cases v <;> cases w <;> simp_all [chartMatrix, eq_comm]

def chartInterpolationData (nd : Fin k ↪ OnePoint K) (y : Fin k → TriBits M) (R : ℕ) : Data2 M k where
  g v := chartMatrix (nd v)
  det v := by cases nd v <;> simp [chartMatrix, Matrix.det_fin_two]
  pairwise_first_rows_independent _ _ h := chart_first_row_cross_products_ne (nd.injective.ne h)
  z v := normalizeTrunc R (y v)
  R _ := R
  int _ := boundedBy_rounded_truncation _ _

theorem chartData_ratio_vanishes (nd : Fin k ↪ OnePoint K) (y : Fin k → TriBits M) (R : ℕ) (v : Fin k) :
    (chartInterpolationData nd y R).ratio_scalar_descends v (point2 (nd v)) = 0 := chartMatrix_row_kills_point (nd v)

theorem exists_row_scalar_of_common_kernel {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  obtain ⟨p₁, p₂⟩ := p
  simp only at h h'
  rw [Matrix.det_fin_two] at hg
  have hx : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 = 0 := by
    by_contra hx
    refine hp (Prod.mk_eq_zero.2 ⟨mul_left_cancel₀ hx ?_, mul_left_cancel₀ hx ?_⟩)
    · linear_combination g' 0 1 * h - g 0 1 * h'
    · linear_combination g 0 0 * h' - g' 0 0 * h
  refine ⟨(g' 0 0 * g 1 1 - g' 0 1 * g 1 0) / (g 0 0 * g 1 1 - g 0 1 * g 1 0), funext fun j => ?_⟩
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination g 1 0 * hx
  · linear_combination g 1 1 * hx

theorem injective_nodes_of_vanishing (D : Data2 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0) :
    Function.Injective nd := by
  refine fun v w hvw => by_contra fun hContra => ?_
  obtain ⟨c, hc⟩ := exists_row_scalar_of_common_kernel (D.det v) (point_to_model_ne_zero (nd w)) (hvw ▸ hg v) (hg w)
  apply D.pairwise_first_rows_independent hContra
  simp [congrFun hc 0, congrFun hc 1]
  ring

theorem normalizeTrunc_zero (R : ℕ) : normalizeTrunc R (0 : M.F) = 0 := (IsIntegerStep.topPath.mono (Nat.zero_le R)).normalizeTrunc

theorem normalizeTrunc_mono (R : ℕ) {x y : M.F} (h : x ≤ y) : normalizeTrunc R x ≤ normalizeTrunc R y := fun a => by
  simp only [normalizeTrunc, Filtration2.step_discretize]
  exact Filtration2.truncate_mono _ h _

theorem normalizeTrunc_hom_map {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) (R : ℕ) (x : M.F) :
    FiniteRankModel.mapFiltration φ hφ (normalizeTrunc R x) = normalizeTrunc R (FiniteRankModel.mapFiltration φ hφ x) := by
  rw [normalizeTrunc, normalizeTrunc, ← FiniteRankModel.isoTransfer_truncate]
  exact Filtration2.ext (funext fun a => rfl)

variable [Infinite K]

theorem genericFiber_eq_of_extension (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0) (hg' : ∀ v, D'.ratio_scalar_descends (e v) (point2 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.supportFiltration.eval2 (c • p) = D.supportFiltration.eval2 p := by
  simpa using support_genericFiber_reindex_translate D D' e (fun _ => 0)
    (fun v => exists_row_scalar_of_common_kernel (D.det v) (point_to_model_ne_zero (nd v)) (hg v) (hg' v)) (fun v => by simp [hz v]) h0 p c hc

def chartInterp (nd : Fin k ↪ OnePoint K) (y : Fin k → TriBits M) (R : ℕ) (s : OnePoint K) : TriBits M := (chartInterpolationData nd y R).supportFiltration.eval2 (point2 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → TriBits M) (R R' : ℕ) (s : OnePoint K)

theorem genericFiber_eq_chartInterp (D : Data2 M k) (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0) (hz : ∀ v, D.z v = normalizeTrunc R (y v)) :
    D.supportFiltration.eval2 (point2 s) = chartInterp nd y R s := by
  simpa [chartInterp] using genericFiber_eq_of_extension (chartInterpolationData nd y R) D (.refl _) (chartData_ratio_vanishes nd y R) hg hz
    (fun w hw => absurd ⟨w, rfl⟩ hw) (point2 s) one_ne_zero

theorem chartInterp_extend_zero {nodeEmbedding : Fin k' ↪ OnePoint K} {y' : Fin k' → TriBits M} (e : Fin k ↪ Fin k') (hn : ∀ v, nodeEmbedding (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : chartInterp nodeEmbedding y' R s = chartInterp nd y R s := by
  simpa [chartInterp] using genericFiber_eq_of_extension (chartInterpolationData nd y R) (chartInterpolationData nodeEmbedding y' R) e (chartData_ratio_vanishes nd y R)
    (fun v => hn v ▸ chartData_ratio_vanishes nodeEmbedding y' R (e v)) (fun v => congrArg (normalizeTrunc R) (hy v))
    (fun w hw => (congrArg (normalizeTrunc R) (h0 w hw)).trans (normalizeTrunc_zero R)) (point2 s) one_ne_zero

theorem dist_chartInterp_le : dist (chartInterp nd y R s) (chartInterp nd y' R' s) ≤ ∑ v, dist (normalizeTrunc R (y v)) (normalizeTrunc R' (y' v)) :=
  dist_supportFiltration_eval_le (chartInterpolationData nd y R) (chartInterpolationData nd y' R') rfl (point2 s) (point_to_model_ne_zero s)

theorem sum_gram_le_chartInterp (u : TriBits M) : ∑ v, pairing2 (normalizeTrunc R (y v)) u ≤ pairing2 (chartInterp nd y R s) u := LocalModels.scaled_adjoint_product_nonneg (chartInterpolationData nd y R) (point2 s) (point_to_model_ne_zero s) u

theorem firstMoment_chartInterp : (chartInterp nd y R s).mean2 = ∑ v, (normalizeTrunc R (y v)).mean2 := (chartInterpolationData nd y R).supportFiltration_degree_eq_sum (point_to_model_ne_zero s)

theorem chartInterp_step_val_indep (s' : OnePoint K) (a : ℝ) : val ((chartInterp nd y R s).step a) = val ((chartInterp nd y R s').step a) := by
  simp only [chartInterp, Data2.supportFiltration_eval_step]
  exact (SaturatedFamily.dim_eval_eq_growthRate _ (point_to_model_ne_zero s)).trans (SaturatedFamily.dim_eval_eq_growthRate _ (point_to_model_ne_zero s')).symm

theorem chartInterp_mono (h : ∀ v, y v ≤ y' v) : chartInterp nd y R s ≤ chartInterp nd y' R s := fun a => by
  simp only [chartInterp, SaturatedFiltration.eval2, IsFiltration.toFiltration_step]
  exact SaturatedFamily.eval_mono (support_step_mono (chartInterpolationData nd y R) (chartInterpolationData nd y' R) rfl (fun v => normalizeTrunc_mono R (h v)) a) _

theorem chartInterp_translate (q : Fin k → ℤ) (h : ∀ v, normalizeTrunc R' (y' v) = (normalizeTrunc R (y v)).translate2 (q v)) :
    chartInterp nd y' R' s = (chartInterp nd y R s).translate2 (∑ v, q v : ℤ) := by
  simpa [chartInterp] using support_genericFiber_reindex_translate (chartInterpolationData nd y R) (chartInterpolationData nd y' R') (.refl _) q (fun v => ⟨1, (one_smul K _).symm⟩) h
    (fun w hw => absurd ⟨w, rfl⟩ hw) (point2 s) 1 one_ne_zero

theorem chartInterp_hom_map {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) :
    chartInterp nd (fun v => FiniteRankModel.mapFiltration φ hφ (y v)) R s = FiniteRankModel.mapFiltration φ hφ (chartInterp nd y R s) :=
  support_genericFiber_map_le φ hφ (chartInterpolationData nd y R) (chartInterpolationData nd (fun v => FiniteRankModel.mapFiltration φ hφ (y v)) R) rfl
    (fun v => (normalizeTrunc_hom_map φ hφ R (y v)).symm) (point2 s)

theorem chartInterp_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → TriBits M) :
    chartInterp nd y R s = normalizeTrunc R (y 0) ⊞₂ normalizeTrunc R (y 1) :=
  supportFiltration_eval_two (chartInterpolationData nd y R) (point2 s) (point_to_model_ne_zero s)

theorem chartInterp_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → TriBits M) : chartInterp nd y R s = normalizeTrunc R (y 0) := supportFiltration_eval_one (chartInterpolationData nd y R) (point2 s) (point_to_model_ne_zero s)

theorem chartInterp_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → TriBits M) : chartInterp nd y R s = 0 := supportFiltration_eval_zero (chartInterpolationData nd y R) (point2 s) (point_to_model_ne_zero s)

omit [Infinite K] in
def move (D : Data2 M k) (γ : GL (Fin 2) K) : Data2 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  pairwise_first_rows_independent v w h e := D.pairwise_first_rows_independent h <| by
    have hd := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hd)
    linear_combination e
  z := D.z
  R := D.R
  int := D.int

omit [Infinite K] in
private theorem exists_ne_zero_smul_point_to_model [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (point2 s).1 + γ 0 1 * (point2 s).2,
      γ 1 0 * (point2 s).1 + γ 1 1 * (point2 s).2) =
      c • point2 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h₀ => hd (by simp [h₀, h]), by simp [h, point2]⟩
    · refine ⟨γ 1 0, h, ?_⟩
      simp [h, point2, mul_div_cancel₀]
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h₀ => hd ?_, by simp [h, point2]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h₀
    · refine ⟨γ 1 0 * a + γ 1 1, h, ?_⟩
      simp [h, point2, mul_div_cancel₀]

theorem chartInterp_gl_smul [DecidableEq K] (γ : GL (Fin 2) K) {nodeEmbedding : Fin k ↪ OnePoint K} (h : ∀ v, nodeEmbedding v = γ • nd v) :
    chartInterp nodeEmbedding y R (γ • s) = chartInterp nd y R s := by
  have hE : ∀ v, (move (chartInterpolationData nodeEmbedding y R) γ).ratio_scalar_descends v (point2 (nd v)) = 0 := by
    intro v
    obtain ⟨c, -, hc⟩ := exists_ne_zero_smul_point_to_model γ (nd v)
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have hNodeEq := chartMatrix_row_kills_point (nodeEmbedding v)
    simp only [Data2.ratio_scalar_descends, move, chartInterpolationData, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h v] at hNodeEq ⊢
    linear_combination chartMatrix (γ • nd v) 0 0 * hc.1 + chartMatrix (γ • nd v) 0 1 * hc.2 + c * hNodeEq
  obtain ⟨c, hc₀, hc⟩ := exists_ne_zero_smul_point_to_model γ s
  have h₁ := support_genericFiber_changeCoordinates (chartInterpolationData nodeEmbedding y R) (move (chartInterpolationData nodeEmbedding y R) γ) (↑γ) γ.det_ne_zero (fun _ => rfl) rfl (point2 s)
  rw [hc] at h₁
  have h₂ := genericFiber_eq_of_extension (chartInterpolationData nodeEmbedding y R) (chartInterpolationData nodeEmbedding y R) (.refl _) (chartData_ratio_vanishes nodeEmbedding y R)
    (chartData_ratio_vanishes nodeEmbedding y R) (fun _ => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) (point2 (γ • s)) hc₀
  rw [← genericFiber_eq_chartInterp nd y R s _ hE (fun _ => rfl), h₁, h₂]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem iterate_up_coe_eq_pow (e : ℕ) (a : K) : (FrobeniusData.iterateFrobenius2 K p).up e (a : OnePoint K) = (a ^ p ^ e : K) := by
  simp [FrobeniusData.up, FrobeniusData.iterateFrobenius2, coe_frobeniusEquiv, iterate_frobenius]

omit [Infinite K] in
private theorem point_to_model_frobenius (e : ℕ) (s : OnePoint K) :
    ((point2 s).1 ^ p ^ e, (point2 s).2 ^ p ^ e) = point2 ((FrobeniusData.iterateFrobenius2 K p).up e s) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => simp [point2, FrobeniusData.up, hp]
  | coe a => rw [iterate_up_coe_eq_pow]; simp [point2]

omit [Infinite K] in
private theorem chart_matrix_frobenius_first_row (e : ℕ) (s : OnePoint K) (i : Fin 2) :
    chartMatrix ((FrobeniusData.iterateFrobenius2 K p).up e s) 0 i = chartMatrix s 0 i ^ p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => fin_cases i <;> simp [chartMatrix, FrobeniusData.up, zero_pow hq]
  | coe a =>
    rw [iterate_up_coe_eq_pow]
    fin_cases i
    · simp [chartMatrix]
    · show -a ^ p ^ e = (-a) ^ p ^ e
      rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]

theorem chartInterp_frobenius_scale (e : ℕ) {nodeEmbedding : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (FrobeniusData.iterateFrobenius2 K p).up e (nodeEmbedding v))
    (hz : ∀ v, normalizeTrunc R' (y' v) = (p : ℝ≥0) ^ e • normalizeTrunc R (y v)) :
    chartInterp nodeEmbedding y' R' s = (p : ℝ≥0) ^ e • chartInterp nd y R ((FrobeniusData.iterateFrobenius2 K p).up e s) := by
  unfold chartInterp
  rw [← point_to_model_frobenius]
  exact LocalModels.iterateFrobenius2 p e (chartInterpolationData nd y R) (chartInterpolationData nodeEmbedding y' R') (point2 s) (point_to_model_ne_zero s)
    (fun v i => (congrArg (fun t => chartMatrix t 0 i) (h v)).trans (chart_matrix_frobenius_first_row p e (nodeEmbedding v) i)) hz

end AuxiliaryTheory.PrimeCoordinates.FibreLimits
