/- Reading edition
Establishes existence, uniqueness and Lipschitz bounds for generic fibre interpolation at
distinct projective nodes, its agreement with perfect-field filtrations, equivariance, and
Gaussian norm formulas for shifted steps.
-/

module

public import P.AuxiliaryBounds.H.HeightStatementInterpolationDefinitions
import P.Auxiliary.F.FourPointTripleNormInequality
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.G.GaussianTruncationDistanceBound
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.Auxiliary.S.SupportFiltrationTransformationsPart2
import P.Auxiliary.F.FlatRepresentationsOfFiltrations

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.Rounding
export _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm.Rounding (dist_truncate_le_two_mul2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.Rounding
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
export _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm (three_point_norm_sq_le_gram_sum)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (entropy_nonneg dist_partition_element_le generic_fiber_projective_limit norm_supportFiberLimit_indep gram_partitionElement_of_coarser projective_limit_condition)
export _root_.AuxiliaryTheory.PrimeCoordinates (partitionElement_law_gaussian)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ} (hM : M.mass2 = 1)

private theorem chartMatrix_cross_ne {a b : OnePoint K} (h : a ≠ b) :
    LocalModels.chartMatrix a 0 0 * LocalModels.chartMatrix b 0 1 ≠ LocalModels.chartMatrix a 0 1 * LocalModels.chartMatrix b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  all_goals first
    | exact absurd rfl h
    | (simp [LocalModels.chartMatrix]; done)
    | (intro e; apply h; simp_all [LocalModels.chartMatrix])

private def chartData {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, LocalModels.IsIntegerStep (z v) (ρ v)) : LocalModels.Data2 M k where
  g v := LocalModels.chartMatrix (N v)
  det v := by rw [LocalModels.det_chartMatrix]; exact one_ne_zero
  pairwise_first_rows_independent _ _ h := chartMatrix_cross_ne (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem injective_of_parallel_charts (D : LocalModels.Data2 M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • LocalModels.chartMatrix (N v) 0) : Function.Injective N := by
  intro v w hvw
  by_contra hNonzero
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨d, hd⟩ := hg w
  have ev : ∀ j, D.g v 0 j = c * LocalModels.chartMatrix (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc j
  have hgRow : ∀ j, D.g w 0 j = d * LocalModels.chartMatrix (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul, hvw] using congrFun hd j
  apply D.pairwise_first_rows_independent hNonzero
  rw [ev, ev, hgRow, hgRow]
  ring

theorem genericFiberInterp_eq_of_parallel (D : LocalModels.Data2 M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • LocalModels.chartMatrix (N v) 0)
    {s : K × K} (hs : s ≠ 0) : genericFiberInterp hM N D.z s = (D.h hM).eval2 s := by
  have ex : ∃ E : LocalModels.Data2 M k, (∀ v, E.g v = LocalModels.chartMatrix (N v)) ∧ E.z = D.z :=
    ⟨chartData (injective_of_parallel_charts D hg) D.int, fun _ => rfl, rfl⟩
  unfold genericFiberInterp
  rw [dite_cond_eq_true (eq_true ex)]
  obtain ⟨hChoiceSpec, hChoiceProp⟩ := ex.choose_spec
  have key := LocalModels.support_genericFiber_reindex_translate ex.choose D (Function.Embedding.refl _) 0
    (fun v => by obtain ⟨c, hc⟩ := hg v; exact ⟨c, by rw [hChoiceSpec v]; exact hc⟩)
    (fun v => by rw [hChoiceProp]; simp [Filtration2.translate_zero])
    (fun w hw => (hw ⟨w, rfl⟩).elim) s 1 one_ne_zero
  simpa [Filtration2.translate_zero] using key.symm

theorem exists_data {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, LocalModels.IsIntegerStep (z v) (ρ v)) : ∃ D : LocalModels.Data2 M k, (∀ v, D.g v = LocalModels.chartMatrix (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨chartData hN hz, fun _ => rfl, rfl, rfl⟩
private theorem genericFiberInterp_eq_chartData {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, LocalModels.IsIntegerStep (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : genericFiberInterp hM N z s = (chartData hN hz).supportFiltration.eval2 s := by
  exact genericFiberInterp_eq_of_parallel hM (chartData hN hz) N (fun _ => ⟨1, (one_smul K _).symm⟩) hs

private theorem supportFiltration_genericFiber_zero (D : LocalModels.Data2 M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.supportFiltration.eval2 s = 0 := by
  let D₀ : LocalModels.Data2 M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := LocalModels.support_genericFiber_reindex_translate D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [LocalModels.supportFiltration_eval_zero D₀ s hs, Filtration2.translate_zero] using drop
theorem genericFiberInterp_lipschitz {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, LocalModels.IsIntegerStep (z v) ρ) (hz' : ∀ v, ∃ ρ, LocalModels.IsIntegerStep (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (genericFiberInterp hM N z s) (genericFiberInterp hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ MetricCone.norm2 (genericFiberInterp hM N z s) ≤ ∑ v, MetricCone.norm2 (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [genericFiberInterp_eq_chartData hM hN hz hs, genericFiberInterp_eq_chartData hM hN hz' hs]
  constructor
  · exact LocalModels.dist_supportFiltration_eval_le (chartData hN hz) (chartData hN hz') rfl s hs
  · have key := LocalModels.dist_supportFiltration_eval_le (chartData hN hz) (chartData (M := M) hN fun _ => LocalModels.IsIntegerStep.topPath) rfl s hs
    rwa [supportFiltration_genericFiber_zero (M := M) (chartData hN fun _ => LocalModels.IsIntegerStep.topPath) (fun _ => rfl) hs] at key
theorem norm_genericFiberInterp_const {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, LocalModels.IsIntegerStep (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    MetricCone.norm2 (genericFiberInterp hM N z s) = MetricCone.norm2 (genericFiberInterp hM N z s') := by
  choose ρ hz using hz
  rw [genericFiberInterp_eq_chartData hM hN hz hs, genericFiberInterp_eq_chartData hM hN hz hs', ← sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _),
    Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, LocalModels.SaturatedFiltration.genericFiber_measure_eq _ hs hs']
theorem zeroOneInfinity_injective : Function.Injective (zeroOneInfinity K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [zeroOneInfinity]
theorem isIntegerStep_localRules (ρ : ℕ) (x : M.F) : LocalModels.IsIntegerStep (normalizedFiltration ρ x) ρ := by
  refine .of_bounded (fun a => ?_) (Filtration2.truncate_supportedIn _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [normalizedFiltration, Filtration2.step_truncate, NNReal.coe_natCast, low, high, Filtration2.step_discretize, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem image_fin_three (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem sum_image_injective {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := by
  exact Finset.sum_image fun _ _ _ _ h => hN h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem projectiveInterp_eq_genericFiber {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, LocalModels.IsIntegerStep (z v) ρ) (s : OnePoint K) : projectiveInterp p N z s = genericFiberInterp hM N z (LocalModels.point2 s) := by
  classical
  choose ρ hz using hz
  have hModelNe : LocalModels.point2 s ≠ 0 := by induction s using OnePoint.rec <;> simp [LocalModels.point2]
  have hEvalZero : ∀ v, (chartData hN hz).ratio_scalar_descends v (LocalModels.point2 (N v)) = 0 := fun v => by
    show LocalModels.chartMatrix (N v) 0 0 * (LocalModels.point2 (N v)).1 + LocalModels.chartMatrix (N v) 0 1 * (LocalModels.point2 (N v)).2 = 0
    generalize N v = t
    induction t using OnePoint.rec <;> simp [LocalModels.chartMatrix, LocalModels.point2]
  have H := LocalModels.Data2.supportFiltration_supports_score (chartData hN hz) (LocalModels.FrobeniusData.iterateFrobenius2 K p) (Finset.univ.image N)
    (Function.extend N z 0) N (fun v => by simp) hEvalZero fun v => (hN.extend_apply z 0 v).symm
  have e := (PrimeCoordinates.projective_limit_condition p (Finset.univ.image N) (Function.extend N z 0)).dist_le2 H
  simp only [dist_self, Finset.sum_const_zero] at e
  rw [genericFiberInterp_eq_chartData hM hN hz hModelNe, projectiveInterp, ← PrimeCoordinates.generic_fiber_projective_limit, dist_le_zero.1 e]
  simp only [LocalModels.SaturatedFiltration.genericFiber_generatedFiltration, LocalModels.FrobeniusData.frobenius_zero_apply]

theorem projectiveInterp_lipschitz {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (projectiveInterp p N z s) (projectiveInterp p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ MetricCone.norm2 (projectiveInterp p N z s) ≤ ∑ v, MetricCone.norm2 (z v) := by
  have dist_le : ∀ z z' : Fin k → M.F,
      dist (projectiveInterp p N z s) (projectiveInterp p N z' s) ≤ ∑ v, dist (z v) (z' v) := fun z z' => by
    classical
    have hEvalApp := Filtration2.lipschitz_map (LocalModels.ApproximableFamily.ev (Λ := LocalModels.FrobeniusData.iterateFrobenius2 K p) (M := M) s) (LocalModels.ApproximableFamily.val_apply2 s)
      (LocalModels.ApproximableFamily.top_apply2 s)
    have d := hEvalApp.dist_le_mul (PrimeCoordinates.projectiveLimit p (Finset.univ.image N) (Function.extend N z 0))
      (PrimeCoordinates.projectiveLimit p (Finset.univ.image N) (Function.extend N z' 0))
    have H := (PrimeCoordinates.projective_limit_condition p (Finset.univ.image N) (Function.extend N z 0)).dist_le2
      (PrimeCoordinates.projective_limit_condition p (Finset.univ.image N) (Function.extend N z' 0))
    rw [sum_image_injective hN] at H
    simp only [hN.extend_apply] at H
    rw [NNReal.coe_one, one_mul] at d
    rw [projectiveInterp, projectiveInterp, ← PrimeCoordinates.generic_fiber_projective_limit, ← PrimeCoordinates.generic_fiber_projective_limit]
    exact d.trans H
  refine ⟨dist_le z z', ?_⟩
  have zero : projectiveInterp p N (fun _ => (0 : M.F)) s = 0 := by
    have hModelNe : LocalModels.point2 s ≠ 0 := by induction s using OnePoint.rec <;> simp [LocalModels.point2]
    rw [projectiveInterp_eq_genericFiber hM p hN (fun _ => ⟨0, LocalModels.IsIntegerStep.topPath⟩) s,
      genericFiberInterp_eq_chartData hM hN (ρ := fun _ => 0) (fun _ => LocalModels.IsIntegerStep.topPath) hModelNe]
    exact supportFiltration_genericFiber_zero _ (fun _ => rfl) hModelNe
  have := dist_le z fun _ => 0
  rwa [zero] at this

theorem norm_projectiveInterp_const {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    MetricCone.norm2 (projectiveInterp p N z s) = MetricCone.norm2 (projectiveInterp p N z s') := PrimeCoordinates.norm_supportFiberLimit_indep p _ _ s s'
theorem norm_sq_interp_le_gram_sum (x y z : M.F) : let h := projectiveInterp p (zeroOneInfinity K) ![x, y, z] (0 : K)
    MetricCone.norm2 h ^ 2 ≤ MetricCone.pairing2 x h + MetricCone.pairing2 (y ⊞₂ z) h := by
  rw [projectiveInterp, image_fin_three]
  have inj := zeroOneInfinity_injective (K := K)
  have main := three_point_norm_sq_le_gram_sum p hM (zeroOneInfinity K 0) (zeroOneInfinity K 1) (zeroOneInfinity K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (zeroOneInfinity K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  exact main
omit hM in
theorem smul_projectiveInterp (W : EquivariantModel K) (g : finiteRenamingGroup) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • projectiveInterp p N z s = projectiveInterp p N (fun v => g • z v) s := by
  classical
  refine (PrimeCoordinates.supportFiberLimit_map p _ _ s (W.act.hom g) (W.hActDim g Unit)).symm.trans (PrimeCoordinates.supportFiberLimit_congr p _ _ _ s fun v hvMem => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hvMem
  simp only [hN.extend_apply]; rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : EquivariantModel K) {Γ Δ : Type}
theorem norm_sq_shiftedStep (l : ℝ≥0) {Z : SampleDomain → Γ} (h : Loc Z) : MetricCone.norm2 (component2 W l Z) ^ 2 = l ^ 2 * PrimeCoordinates.H Z := by
  rw [← PrimeCoordinates.normFromZero_partitionElement_sq (W := W) h, ← mul_pow, ← normOf_smul]
  rfl
theorem gram_shiftedStep_of_determinedBy (l l' : ℝ≥0) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : PrimeCoordinates.determinedBy Z' Z) :
    MetricCone.pairing2 (component2 W l Z) (component2 W l' Z') = l * l' * PrimeCoordinates.H Z' := by
  rw [← PrimeCoordinates.gram_partitionElement_of_coarser (W := W) h h', ← inner_smul_smul]
  rfl
theorem dist_shiftedStep_le2 (l : ℝ≥0) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') : dist (component2 W l Z) (component2 W l Z') ≤
    l * (√(PrimeCoordinates.H (PrimeCoordinates.pair2 Z Z') - PrimeCoordinates.H Z') + √(PrimeCoordinates.H (PrimeCoordinates.pair2 Z Z') - PrimeCoordinates.H Z)) :=
  (MetricCone.dist_smul_smul l _ _).trans_le (mul_le_mul_of_nonneg_left (PrimeCoordinates.dist_partition_element_le h h') l.coe_nonneg)
theorem smul_rvFiltration (g : finiteRenamingGroup) (l : ℝ≥0) {Z : SampleDomain → Γ} (h : Loc Z) : g • component2 W l Z = component2 W l (rename2 g Z) :=
  (W.actOn_smul g l _).trans (congrArg (l • ·) (PrimeCoordinates.smul_partitionElement g h))
private theorem law_shiftedStep_gaussian (l : ℝ≥0) {Z : SampleDomain → Γ} (h : Loc Z) :
    (component2 W l Z).extendedGroupLaw = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(PrimeCoordinates.H Z) * z := by
  have law : (W.F (PartitionPath.F (Setoid.ker Z))).extendedGroupLaw = _ := PrimeCoordinates.partitionElement_law_gaussian h
  rw [component2, Filtration2.law_smul, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (PrimeCoordinates.entropy_nonneg Z), PrimeCoordinates.entropy_nonneg Z]
theorem dist_shiftedStep_localRules_le (l : ℝ≥0) {Z : SampleDomain → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (component2 W l Z) (normalizedFiltration ρ (component2 W l Z)) ≤ 2 + 2 * (l ^ 2 * PrimeCoordinates.H Z) / ρ := by
  have tail := Rounding.dist_truncate_le_two_mul2 (law_shiftedStep_gaussian W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := Filtration2.dist_discretize_le (θ := 0) one_pos (component2 W l Z)
  have clip := (Filtration2.lipschitz_truncate (ρ : ℝ≥0)).dist_le_mul (component2 W l Z) ((component2 W l Z).discretize 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (PrimeCoordinates.entropy_nonneg Z), NNReal.coe_natCast] at tail
  rw [show AuxiliaryTheory.mass2 (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  refine (dist_triangle _ ((component2 W l Z).truncate2 ρ) _).trans ?_
  unfold normalizedFiltration; linarith [clip.trans round]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
