/- Reading edition
Identifies the chart matrices for the points zero, one and infinity with fixed unimodular
integer matrices. Shows that discretize-then-truncate local rules commute with prime
reduction and keep finiteness and degree bounds.
-/

module
public import P.AuxiliaryBounds.G.GenericFiberInterpolationProperties
public import P.Analytic.N.NineModuleAggregateImport
import P.Auxiliary.G.GeneratedSubobjectsAndReduction
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (partitionPath_isAdapted)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

theorem genericFiberInterp_eq_of_chart {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (hM : M.mass2 = 1) {k : ℕ} (D : LocalModels.Data2 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = LocalModels.chartMatrix (N v)) {s : K × K} (hs : s ≠ 0) :
    genericFiberInterp hM N D.z s = (D.h hM).eval2 s :=
  genericFiberInterp_eq_of_parallel hM D N (fun v => ⟨1, by rw [hg v, one_smul]⟩) hs

def tripleMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem chartMatrix_zeroOneInfinity (K : Type) [Field K] (v : Fin 3) : LocalModels.chartMatrix (zeroOneInfinity K v) = intMatrixCast K (tripleMatrices v) := by
  ext a b
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [tripleMatrices, zeroOneInfinity, LocalModels.chartMatrix, intMatrixCast]
theorem det_tripleMatrices (v : Fin 3) : (tripleMatrices v).det = 1 := by
  fin_cases v <;> simp [tripleMatrices, Matrix.det_fin_two]
theorem tripleMatrices_norm_le_one (v : Fin 3) : matrixHeight (tripleMatrices v) ≤ 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [tripleMatrices]
theorem zero_one_ne_zero (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]

variable {A : ArithmeticModel} {Γ : Type} {Z : SampleDomain → Γ} {I : Finset CoordSlot} {l : ℝ≥0} {ρ : ℕ}
theorem reduceFiltration_shiftedStep (P : Nat.Primes) (h : Loc Z) : A.restrictValue P (component2 A.toEquivariantModel l Z) = component2 (A.res P) l Z := by
  rw [component2, component2, A.reduce_smul, A.reduce_F_of_admissible P (PrimeCoordinates.partitionPath_isAdapted h)]
theorem reduceFiltration_localRules (P : Nat.Primes) (y : A.M.F) : A.restrictValue P (normalizedFiltration ρ y) = normalizedFiltration ρ (A.restrictValue P y) := by
  rw [normalizedFiltration, normalizedFiltration, A.reduce_truncate, A.reduce_discretize]

private theorem discretize_smul {c : ℝ≥0} (hc : c ≠ 0) (y : A.M.F) :
    (c • y).discretize 1 0 one_pos = c • y.discretize (1 / c) 0 (by positivity) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine Filtration2.ext (funext fun a => ?_)
  have e : a / c / (1 / c) = a := by field_simp
  rw [Filtration2.step_discretize, Filtration2.smul_step_of_ne_zero hc, Filtration2.smul_step_of_ne_zero hc, Filtration2.step_discretize]
  simp only [zero_add, sub_zero, div_one, one_mul, e]
  ring_nf

private theorem truncate_smul2 {c : ℝ≥0} (hc : c ≠ 0) (B : ℝ≥0) (y : A.M.F) : (c • y).truncate2 (c * B) = c • y.truncate2 B := by
  have hc' : (0 : ℝ) < c := by positivity
  refine Filtration2.ext (funext fun a => ?_)
  rw [Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero hc, Filtration2.smul_step_of_ne_zero hc, Filtration2.step_truncate, NNReal.coe_mul]
  simp only [div_le_iff₀ hc', neg_mul, mul_comm (B : ℝ)]

theorem localRules_shiftedStep_props {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) (hl : l ≠ 0) (h : DependsOn Z (I : Set CoordSlot)) :
    A.isFiniteBasic (normalizedFiltration ρ (component2 A.toEquivariantModel l Z)) ∧
    d.D (normalizedFiltration ρ (component2 A.toEquivariantModel l Z)) ≤ C * (MetricCone.norm2 (component2 A.toEquivariantModel l Z) + 1) ∧
    ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 A.F I) Unit ((normalizedFiltration ρ (component2 A.toEquivariantModel l Z)).step a) := by
  have on : (PartitionPath.F (Setoid.ker Z)).Adapted2 I := PartitionPath.supported_F (PrimeCoordinates.dependsOn_iff_kerOn.1 h)
  have hl' : (0 : ℝ) < 1 / (l : ℝ) := by positivity
  obtain ⟨fin, hD⟩ := hA.scaledPartitionFamily _ (1 / l) 0 hl' (ρ / l) ⟨I, on⟩
  have e : normalizedFiltration ρ (component2 A.toEquivariantModel l Z) =
      l • ((A.F (PartitionPath.F (Setoid.ker Z))).discretize (1 / l) 0 hl').truncate2 (ρ / l) := by
    rw [normalizedFiltration, component2, discretize_smul hl, ← truncate_smul2 hl, mul_div_cancel₀ _ hl]
  rw [e]
  refine ⟨fin.smul l, ?_, fun a => ?_⟩
  · have sc := d.D_smul_translate l 0 (((A.F (PartitionPath.F (Setoid.ker Z))).discretize (1 / l) 0 hl').truncate2 (ρ / l))
    rw [Filtration2.translate_zero] at sc
    rw [sc, component2, MetricCone.normOf_smul]
    have hLPos : (0 : ℝ) < l := by positivity
    calc (l : ℝ) * d.D _ ≤ l * (C * (MetricCone.norm2 (A.F (PartitionPath.F (Setoid.ker Z))) + 1 / l)) :=
          mul_le_mul_of_nonneg_left hD hLPos.le
      _ = C * (l * MetricCone.norm2 (A.F (PartitionPath.F (Setoid.ker Z))) + 1) := by field_simp
  · rw [Filtration2.smul_step_of_ne_zero hl, Filtration2.step_truncate]
    split_ifs
    · exact .top _
    · exact .gen ⟨_, _, ⟨I, on⟩, on, rfl⟩
    · exact .bot _

theorem isFiniteBasic_localRules_shiftedStep {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) (h : Loc Z) : A.isFiniteBasic (normalizedFiltration ρ (component2 A.toEquivariantModel l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [component2, MetricCone.zero_smul']
    exact (ArithmeticModel.isFiniteBasic.topPath.discretize 0 one_pos).truncate2 ρ
  · obtain ⟨I, hI⟩ := h
    exact (localRules_shiftedStep_props hA hl hI).1

theorem norm_genericFiber_le_projectiveInterp {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.isFiniteBasic (y v))
    (hρ : ∀ v, LocalModels.IsIntegerStep (y v) ρ) (P : Nat.Primes) : MetricCone.norm2 (genericFiberInterp A.mass (zeroOneInfinity ℚ) y (0, 1)) ≤
      MetricCone.norm2 (projectiveInterp (K := AlgebraicClosure (ZMod P)) P (zeroOneInfinity _) (fun v => A.restrictValue P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, hz, hR⟩ := exists_data zeroOneInfinity_injective hρ
  let E : ArithmeticModel.IntegralSupportData A 3 :=
    { D with mappedLift := tripleMatrices, cast v := (hg v).trans (chartMatrix_zeroOneInfinity ℚ v), one := det_tripleMatrices, fin v := hz ▸ hf v, H := 1,
             bound := tripleMatrices_norm_le_one }
  obtain ⟨D', hg', hz', hR'⟩ := exists_data (K := AlgebraicClosure (ZMod P)) zeroOneInfinity_injective
    fun v => A.bounded_by_reduce P (hρ v)
  have red : E.IsReduction P D' :=
    ⟨fun v => (hg' v).trans (chartMatrix_zeroOneInfinity _ v),
      fun v => by rw [hz']; exact congrArg _ (congrFun hz v).symm, hR'.trans hR.symm⟩
  obtain ⟨reductionWitness, reductionData, -, law⟩ := hA.goodReduction E
  have e := (law P D' red).1 (0, 1) (LocalModels.point2 ((0 : AlgebraicClosure (ZMod P)) : OnePoint _))
    (zero_one_ne_zero ℚ) (LocalModels.pointToModel_ne_zero _)
  rw [projectiveInterp_eq_genericFiber (A.res P).mass P zeroOneInfinity_injective (fun v => ⟨ρ, A.bounded_by_reduce P (hρ v)⟩), ← hz',
    genericFiberInterp_eq_of_chart _ D' hg' (LocalModels.pointToModel_ne_zero _), ← hz, genericFiberInterp_eq_of_chart _ D hg (zero_one_ne_zero ℚ)]
  exact (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) two_ne_zero).1
    (by rw [e]; linarith [reductionData P])

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
