/- Reading edition
Defines chartData2 from OnePoint K embeddings and R-truncated filtrations, and
chartInterp via supportFiltration for Infinite K. Proves k ≤ 2 formulas, distance and
Gram bounds, GL2 invariance, and p^e Frobenius scaling over perfect char-p fields.
-/

module

public import P.PrimeCoordinates.F.FrobeniusScaledSupportFibers
public import P.Auxiliary.F.FiltrationLimitsAndScaling

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLimits
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k k' : ℕ}

theorem chart_first_row_cross_products_ne {v w : OnePoint K} (h : v ≠ w) :
    chartMatrix v 0 0 * chartMatrix w 0 1 ≠ chartMatrix v 0 1 * chartMatrix w 0 0 := by
  cases v <;> cases w <;> simp_all [chartMatrix, eq_comm]

def chartData2 (nd : Fin k ↪ OnePoint K) (y : Fin k → UnitFiltration M) (R : ℕ) : Data2 M k where
  g v := chartMatrix (nd v)
  det v := by rw [det_chartMatrix]; exact one_ne_zero
  pairwise_first_rows_independent _ _ h := chart_first_row_cross_products_ne (nd.injective.ne h)
  z v := normalizeTrunc R (y v)
  R _ := R
  int _ := boundedBy_rounded_truncation R _

theorem chartData_firstCoord_eq_zero (nd : Fin k ↪ OnePoint K) (y : Fin k → UnitFiltration M) (R : ℕ) (v : Fin k) :
    (chartData2 nd y R).formValue v (point2 (nd v)) = 0 := (chart_first_coord_eq_zero_iff _ _).2 rfl

theorem exists_row_scalar_of_common_kernel {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem injective_nodes_of_vanishing (D : Data2 M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.formValue v (point2 (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra hne
  obtain ⟨c, hc⟩ := exists_row_scalar_of_common_kernel (g' := D.g w) (D.det v) (pointToModel_ne_zero (nd v)) (hg v) (e ▸ hg w)
  refine D.pairwise_first_rows_independent hne ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem normalizeTrunc_zero (R : ℕ) : normalizeTrunc R (0 : M.F) = 0 := (IsIntegerStep.zero_filtration.mono R.zero_le).normalizeTrunc

theorem normalizeTrunc_mono (R : ℕ) {x y : M.F} (h : x ≤ y) : normalizeTrunc R x ≤ normalizeTrunc R y :=
  fun _ => Filtration2.truncate_mono _ h _

theorem normalizeTrunc_hom_map {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := M') (φ.app Unit A) = FiniteRankModel.relativeDimension A) (R : ℕ) (x : M.F) :
    FiniteRankModel.mapFiltration φ hφ (normalizeTrunc R x) = normalizeTrunc R (FiniteRankModel.mapFiltration φ hφ x) := by
  rw [normalizeTrunc, normalizeTrunc, ← FiniteRankModel.mapFiltration_truncate]
  rfl

variable [Infinite K]

theorem genericFiber_eq_of_extension (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.formValue v (point2 (nd v)) = 0) (hg' : ∀ v, D'.formValue (e v) (point2 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.supportFiltration.eval2 (c • p) = D.supportFiltration.eval2 p := by
  simpa using support_genericFiber_reindex_translate D D' e 0 (fun v => exists_row_scalar_of_common_kernel (D.det v) (pointToModel_ne_zero _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def chartInterp (nd : Fin k ↪ OnePoint K) (y : Fin k → UnitFiltration M) (R : ℕ) (s : OnePoint K) : UnitFiltration M := (chartData2 nd y R).supportFiltration.eval2 (point2 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → UnitFiltration M) (R R' : ℕ) (s : OnePoint K)

theorem genericFiber_eq_chartInterp (D : Data2 M k) (hg : ∀ v, D.formValue v (point2 (nd v)) = 0) (hz : ∀ v, D.z v = normalizeTrunc R (y v)) :
    D.supportFiltration.eval2 (point2 s) = chartInterp nd y R s := by
  simpa [chartInterp] using genericFiber_eq_of_extension (chartData2 nd y R) D (.refl _) (chartData_firstCoord_eq_zero nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (point2 s) one_ne_zero

theorem chartInterp_extend_zero {targetNodes : Fin k' ↪ OnePoint K} {y' : Fin k' → UnitFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, targetNodes (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : chartInterp targetNodes y' R s = chartInterp nd y R s := by
  simpa [chartInterp] using genericFiber_eq_of_extension (chartData2 nd y R) (chartData2 targetNodes y' R) e (chartData_firstCoord_eq_zero nd y R)
    (fun v => hn v ▸ chartData_firstCoord_eq_zero targetNodes y' R (e v))
    (fun v => congrArg (normalizeTrunc R) (hy v)) (fun w hw => (congrArg (normalizeTrunc R) (h0 w hw)).trans (normalizeTrunc_zero R))
    (point2 s) one_ne_zero

theorem dist_chartInterp_le : dist (chartInterp nd y R s) (chartInterp nd y' R' s) ≤ ∑ v, dist (normalizeTrunc R (y v)) (normalizeTrunc R' (y' v)) :=
  dist_supportFiltration_eval_le (chartData2 nd y R) (chartData2 nd y' R') rfl _ (pointToModel_ne_zero s)

theorem sum_gram_le_chartInterp (u : UnitFiltration M) : ∑ v, pairing2 (normalizeTrunc R (y v)) u ≤ pairing2 (chartInterp nd y R s) u :=
  sum_pairing_le_supportFiltration_eval (chartData2 nd y R) _ (pointToModel_ne_zero s) u

theorem firstMoment_chartInterp : (chartInterp nd y R s).firstMoment = ∑ v, (normalizeTrunc R (y v)).firstMoment := (chartData2 nd y R).supportFiltration_degree_eq_sum (pointToModel_ne_zero s)

theorem chartInterp_step_val_indep (s' : OnePoint K) (a : ℝ) : val ((chartInterp nd y R s).step a) = val ((chartInterp nd y R s').step a) :=
  (SaturatedFamily.dim_eval_eq_growthRate _ (pointToModel_ne_zero s)).trans (SaturatedFamily.dim_eval_eq_growthRate _ (pointToModel_ne_zero s')).symm

theorem chartInterp_mono (h : ∀ v, y v ≤ y' v) : chartInterp nd y R s ≤ chartInterp nd y' R s := fun a =>
  SaturatedFamily.eval_mono (support_step_mono (chartData2 nd y R) (chartData2 nd y' R) rfl (fun v => normalizeTrunc_mono R (h v)) a) _

theorem chartInterp_translate (q : Fin k → ℤ) (h : ∀ v, normalizeTrunc R' (y' v) = (normalizeTrunc R (y v)).translate2 (q v)) :
    chartInterp nd y' R' s = (chartInterp nd y R s).translate2 (∑ v, q v : ℤ) := by
  simpa [chartInterp] using support_genericFiber_reindex_translate (chartData2 nd y R) (chartData2 nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (point2 s) 1 one_ne_zero

theorem chartInterp_hom_map {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := M') (φ.app Unit A) = FiniteRankModel.relativeDimension A) :
    chartInterp nd (fun v => FiniteRankModel.mapFiltration φ hφ (y v)) R s = FiniteRankModel.mapFiltration φ hφ (chartInterp nd y R s) :=
  support_genericFiber_hom φ hφ (chartData2 nd y R) (chartData2 nd _ R) rfl (fun v => (normalizeTrunc_hom_map φ hφ R (y v)).symm) _

theorem chartInterp_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → UnitFiltration M) :
    chartInterp nd y R s = normalizeTrunc R (y 0) ⊞₂ normalizeTrunc R (y 1) := supportFiltration_eval_two (chartData2 nd y R) _ (pointToModel_ne_zero s)

theorem chartInterp_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → UnitFiltration M) : chartInterp nd y R s = normalizeTrunc R (y 0) :=
  supportFiltration_eval_one (chartData2 nd y R) _ (pointToModel_ne_zero s)

theorem chartInterp_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → UnitFiltration M) : chartInterp nd y R s = 0 :=
  supportFiltration_eval_zero (chartData2 nd y R) _ (pointToModel_ne_zero s)

omit [Infinite K] in
def move (D : Data2 M k) (γ : GL (Fin 2) K) : Data2 M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  pairwise_first_rows_independent v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.pairwise_first_rows_independent h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem chartInterp_gl_smul [DecidableEq K] (γ : GL (Fin 2) K) {targetNodes : Fin k ↪ OnePoint K} (h : ∀ v, targetNodes v = γ • nd v) :
    chartInterp targetNodes y R (γ • s) = chartInterp nd y R s := by
  rw [← genericFiber_eq_chartInterp nd y R s (move (chartData2 targetNodes y R) γ) (fun v => ?_) fun _ => rfl,
    support_genericFiber_changeCoordinates (chartData2 targetNodes y R) (move (chartData2 targetNodes y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := exists_smul_pointToModel_action γ s
    rw [e]
    exact (genericFiber_eq_of_extension _ _ (.refl _) (chartData_firstCoord_eq_zero targetNodes y R) (chartData_firstCoord_eq_zero targetNodes y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := exists_smul_pointToModel_action γ (nd v)
    have h₀ := chartData_firstCoord_eq_zero targetNodes y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [Data2.formValue, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (chartData2 targetNodes y R).g v 0 0 * h₁ + (chartData2 targetNodes y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem up_frobenius_coe (e : ℕ) (a : K) : (FrobeniusData.ofCharP K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem chartInterp_frobenius_scale (e : ℕ) {targetNodes : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (FrobeniusData.ofCharP K p).up e (targetNodes v))
    (hz : ∀ v, normalizeTrunc R' (y' v) = (p : ℝ≥0) ^ e • normalizeTrunc R (y v)) :
    chartInterp targetNodes y' R' s = (p : ℝ≥0) ^ e • chartInterp nd y R ((FrobeniusData.ofCharP K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hPointFrobenius : point2 ((FrobeniusData.ofCharP K p).up e s) = ((point2 s).1 ^ p ^ e, (point2 s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [point2, FrobeniusData.up, ne]
    | coe a => simp [up_frobenius_coe, point2]
  rw [chartInterp, chartInterp, hPointFrobenius]
  refine eval_frobeniusPow p e (chartData2 nd y R) (chartData2 targetNodes y' R') _ (pointToModel_ne_zero s) (fun v a => ?_) hz
  simp only [chartData2, h]
  cases targetNodes v with
  | infty => fin_cases a <;> simp [chartMatrix, FrobeniusData.up, ne]
  | coe b => fin_cases a <;> simp [up_frobenius_coe, chartMatrix, ← iterateFrobenius_def]

end AuxiliaryTheory.PrimeCoordinates.FibreLimits
