/- Reading edition
Constructs integral charts at consecutive positive integers and combines shifted
filtration step estimates with generic fiber bounds to control degrees and reduction
errors.
-/

module

public import P.PrimeCoordinates.S.ScaleBudgetsAndTowerPredicatesPart2
public import P.PrimeCoordinates.S.SampledGenericFiberScoreBoundsPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ForwardStep
open MetricCone GenericFiberSampling

section Field
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k m : ℕ}

def successorChartMatrix (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem chartMatrix_castSucc_eq_cast (i : Fin (m + 1)) :
    LocalModels.chartMatrix (castSuccIndex K i : OnePoint K) = intMatrixCast K (successorChartMatrix i) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [chartMatrix_coe, castSuccIndex, successorChartMatrix]

theorem successorChartMatrix_bound (i : Fin (m + 1)) : matrixHeight (successorChartMatrix i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.isLt
  fin_cases a <;> fin_cases b <;> simp [successorChartMatrix]; omega

theorem indicator_data_adapted_off_nodes {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (chartData3 c h U).IsAdapted (x, 1) :=
  ⟨fun e => one_ne_zero (congrArg Prod.snd e), fun v e => hx v <| by
    simpa [LocalModels.Data2.ratio_scalar_descends, chartData3, chartMatrix_coe, ← sub_eq_add_neg, sub_eq_zero] using e⟩

theorem interpolation_eq_genericFiber [Infinite K] (hM : M.mass2 = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ}
    {z : ι → M.F} {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K}
    (hx : ∀ v, x ≠ ν (σ v)) :
    genericFiberPoint hM ν ϑ r z σ x = (ϑ • (chartData3 _ h (component2 ϑ r z σ)).eval2 (x, 1)).translate2 (-(r * ϑ)) := by
  rw [genericFiberPoint_of_injective hM h]
  congr 2
  exact LocalModels.Data2.supportFiltration_eval_of_adapted _ (indicator_data_adapted_off_nodes h _ hx)

theorem indicator_step_smul {W : EquivariantModel K} (g : RenamingGroup) (z : W.M.F) (a : ℝ) :
    Filtration2.indicator2 ((g • z).step a) = g • (Filtration2.indicator2 (z.step a) : W.M.F) :=
  Filtration2.ext <| funext fun b => by
    simp only [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step, Filtration2.step_indicator]
    split_ifs <;> simp

end Field

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {k m : ℕ}

theorem exists_integral_successor_data {σ : Fin k → Fin (m + 1)} (h : Function.Injective (castSuccIndex ℚ ∘ σ))
    {U : Fin k → A.M.Sub Unit} (hU : ∀ v, A.isFiniteBasic (Filtration2.indicator2 (U v))) :
    ∃ E : ArithmeticModel.IntegralSupportData A k, E.toData2 = chartData3 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.mappedLift v = successorChartMatrix (σ v) :=
  ⟨⟨chartData3 _ h U, fun v => successorChartMatrix (σ v), fun v => chartMatrix_castSucc_eq_cast (σ v),
    fun _ => by simp [successorChartMatrix], hU, m + 1, fun v => successorChartMatrix_bound (σ v)⟩,
    rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → RenamingGroup) {σ : Fin (2 * r) → Fin (m + 1)}

theorem shifted_steps_finite_and_degree (hA : DegreeEstimates d C) (hTheta13 : 0 < ϑ) (fin : A.isFiniteBasic z₀)
    (clippedFloor : IsDiscreteBounded z₀ ϑ (r * ϑ)) :
    (∀ v, A.isFiniteBasic (Filtration2.indicator2 (component2 ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (Filtration2.indicator2 (component2 ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨hfin, hsum⟩ := degree_eq_sum_step_indicators hA fin (NNReal.coe_pos.2 hTheta13) clippedFloor
  refine ⟨fun v => ?_, hsum ▸ congrArg _ (Finset.sum_congr rfl fun v _ => ?_)⟩ <;> erw [indicator_step_smul]
  exacts [(hfin _).modularAction _, d.D_modularAction _ (hfin _)]

theorem interpolation_zero_finite_degree (hA : DegreeEstimates d C) (hTheta13 : 0 < ϑ) (fin : A.isFiniteBasic z₀)
    (clippedFloor : IsDiscreteBounded z₀ ϑ (r * ϑ)) (h : Function.Injective (castSuccIndex ℚ ∘ σ)) :
    A.isFiniteBasic (genericFiberPoint A.mass (castSuccIndex ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (genericFiberPoint A.mass (castSuccIndex ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  have hTrimSpec := shifted_steps_finite_and_degree (σ := σ) g hA hTheta13 fin clippedFloor
  obtain ⟨E, hE, hH, -⟩ := exists_integral_successor_data h hTrimSpec.1
  have h0 : ∀ v, (0 : ℚ) ≠ castSuccIndex ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have hMassEq : genericFiberPoint A.mass (castSuccIndex ℚ) ϑ r (fun i => g i • z₀) σ 0 =
      (ϑ • E.eval2 (intPairToRat (0, 1))).translate2 (-(r * ϑ)) := by simp [interpolation_eq_genericFiber A.mass h h0, hE, intPairToRat]
  have hZeroOne := hA.evaluationDegree E (0, 1) (isCoprime_zero_left.2 isUnit_one)
    (by simpa [intPairToRat, hE] using indicator_data_adapted_off_nodes h _ h0)
  simp [LocalModels.Data2.degree2, hE, chartData3, hH, ht] at hZeroOne
  refine ⟨hMassEq ▸ ((ArithmeticModel.finite_basic_data_fiber _ E.fin _).smul _).translate2 _, ?_⟩
  rw [hMassEq, d.D_smul_translate, ← hTrimSpec.2, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa [hE, chartData3] using hZeroOne) ϑ.2

theorem dist_reduce_interpolation_le (P : Nat.Primes) (h : Function.Injective (castSuccIndex ℚ ∘ σ))
    (h' : Function.Injective (castSuccIndex (algClosureZMod P) ∘ σ)) {E : ArithmeticModel.IntegralSupportData A (2 * r)}
    (hE : E.toData2 = chartData3 _ h (component2 ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.mappedLift v = successorChartMatrix (σ v))
    {δ : ℝ} (hδ : ∀ E' : LocalModels.Data2 (A.res P).M (2 * r), E.IsReduction P E' → ∀ x : ℤ × ℤ,
      E'.IsAdapted (x.1, x.2) → dist (A.restrictValue P (E.eval2 (intPairToRat x))) (E'.eval2 (x.1, x.2)) ≤ δ) (x : ℕ)
    (hx : ∀ v, (x : algClosureZMod P) ≠ castSuccIndex _ (σ v)) :
    dist (A.restrictValue P (genericFiberPoint A.mass (castSuccIndex ℚ) ϑ r (fun i => g i • z₀) σ x))
      (genericFiberPoint (A.res P).mass (castSuccIndex _) ϑ r (fun i => g i • A.restrictValue P z₀) σ x) ≤ ϑ * δ := by
  have red : E.IsReduction P (chartData3 _ h' (component2 ϑ r (fun i => g i • A.restrictValue P z₀) σ)) :=
    ⟨fun v => hg v ▸ chartMatrix_castSucc_eq_cast (σ v), fun v => by
      show Filtration2.indicator2 (stepWindow ϑ r (g (σ v) • A.restrictValue P z₀) v) = A.restrictValue P (E.toData2.z v)
      rw [hE, ← reduce_smul_action]; exact (ArithmeticModel.reduce_indicator P _).symm, (congrArg LocalModels.Data2.R hE).symm⟩
  have hxQ : ∀ v, (x : ℚ) ≠ castSuccIndex ℚ (σ v) := fun v e => hx v (by rw [Nat.cast_inj.1 e]; rfl)
  have key := hδ _ red (x, 1) (by simpa using indicator_data_adapted_off_nodes h' _ hx)
  simp only [hE, intPairToRat, Int.cast_natCast, Int.cast_one] at key
  rw [interpolation_eq_genericFiber A.mass h hxQ, interpolation_eq_genericFiber (A.res P).mass h' hx, ArithmeticModel.reduce_translate,
    ArithmeticModel.reduce_smul, Filtration2.dist_translate_translate, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left key ϑ.2

end AuxiliaryTheory.PrimeCoordinates.ForwardStep
