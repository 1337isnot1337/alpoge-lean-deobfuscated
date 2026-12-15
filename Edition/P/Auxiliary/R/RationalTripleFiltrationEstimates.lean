/- Reading edition
Defines the rational triple filtration from three points on the projective line and bounds
its integrality, height, and reduction errors modulo primes, plus additivity and Gram
superadditivity properties.
-/

module
public import P.Auxiliary.C.CoordinatePairTestTriplesPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

variable {A : ArithmeticModel}
abbrev rationalTripleFiltration (A : ArithmeticModel) (y : Fin 3 → A.M.F) : A.M.F := genericFiberOrZero A.mass (zeroOneInfinity ℚ) y (0, 1)
abbrev residueTripleFiltration (A : ArithmeticModel) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  perfectFieldFiltration (K := AlgebraicClosure (ZMod P)) P (zeroOneInfinity _) w (0 : AlgebraicClosure (ZMod P))
def tripleDegreeCost (d : DegreeTheory A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

private theorem exists_chart_data_for_triple {y : Fin 3 → A.M.F} {ρ : ℕ} (hρ : ∀ v, LocalModels.IsIntegerStep (y v) ρ) :
    ∃ D : LocalModels.Data2 A.M 3, (∀ v, D.g v = LocalModels.chartMatrix (zeroOneInfinity ℚ v)) ∧ D.z = y ∧ D.R = (fun _ => ρ) ∧
      rationalTripleFiltration A y = (D.h A.mass).eval2 (0, 1) := by
  obtain ⟨D, hg, hz, hR⟩ := exists_data (M := A.M) (standardThreePoints_injective (K := ℚ)) (ρ := fun _ => ρ) hρ
  exact ⟨D, hg, hz, hR, hz ▸ gluedFiber_eq_genericFiber_of_eq A.mass D hg (zero_one_ne_zero ℚ)⟩

theorem triple_degree_and_reduction_bounds {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.isFiniteBasic (y v))
    (hρ : ∀ v, LocalModels.IsIntegerStep (y v) ρ) :
    A.isFiniteBasic (rationalTripleFiltration A y) ∧ LocalModels.IsIntegerStep (rationalTripleFiltration A y) (3 * ρ) ∧ d.D (rationalTripleFiltration A y) ≤ tripleDegreeCost d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ tripleDegreeCost d C y ρ) ∧
      ∀ P, dist (A.restrictValue P (rationalTripleFiltration A y)) (residueTripleFiltration A P fun v => A.restrictValue P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, hz, hR, fib⟩ := exists_chart_data_for_triple hρ
  obtain ⟨E, rfl, hEField, hH⟩ : ∃ E : ArithmeticModel.IntegralSupportData A 3, E.toData2 = D ∧ E.mappedLift = standardThreeMatrices ∧ E.H = 1 :=
    ⟨⟨D, standardThreeMatrices, fun v => (hg v).trans (chartMatrix_standardThreePoints ℚ v), det_standardThreeMatrices, hz ▸ hf, 1,
      fun v => by simpa using entryNorm_standardThreeMatrices_le v⟩, rfl, rfl, rfl⟩
  have degree2 : E.degree2 = 3 * ρ := by simp [LocalModels.Data2.degree2, hR]
  have bound : d.nodeErrorBound C E (0, 1) = tripleDegreeCost d C y ρ := by
    simp only [DegreeTheory.nodeErrorBound, tripleDegreeCost, ht, degree2, hH, hz]
    norm_num
  obtain ⟨fin, hD, err, hErrBound8, errs, red⟩ := hA.node E (0, 1) isCoprime_one_right
  refine ⟨fib ▸ fin, ?_, fib ▸ bound ▸ hD, err, hErrBound8, fun s => bound ▸ errs s, fun P => ?_⟩
  · rw [fib, ← degree2]
    exact E.supportFiltration_eval_boundedBy (by simp)
  obtain ⟨E', hg', hz', hR'⟩ := exists_data (K := AlgebraicClosure (ZMod P)) (M := (A.res P).M)
    (standardThreePoints_injective) (ρ := fun _ => ρ) fun v => ArithmeticModel.bounded_by_reduce P (hρ v)
  have isRed : E.IsReduction P E' :=
    ⟨fun v => by rw [hg', hEField, chartMatrix_standardThreePoints], fun v => by rw [hz', hz], hR'.trans hR.symm⟩
  have hResEval : residueTripleFiltration A P (fun v => A.restrictValue P (y v)) = (E'.h (A.res P).mass).eval2 (0, 1) := by
    rw [residueTripleFiltration, charPGlued_eq_gluedFiber (A.res P).mass P standardThreePoints_injective (fun v => ⟨ρ, ArithmeticModel.bounded_by_reduce P (hρ v)⟩),
      ← hz']
    exact gluedFiber_eq_genericFiber_of_eq (A.res P).mass E' hg' (LocalModels.pointToModel_ne_zero _) |>.trans (by simp [LocalModels.point2])
  have := red P E' isRed
  simp only [degree2, intPairToRat, Int.cast_zero, Int.cast_one] at this
  rw [fib, hResEval]
  exact this.trans_eq (by push_cast; ring)

theorem triple_box_of_disjoint_support {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, LocalModels.IsIntegerStep (y v) ρ) (hf : ∀ v, LocalModels.IsIntegerStep (f v) ρ)
    {I I' : Finset CoordSlot} (hI' : Disjoint I I')
    (copyTailWeight : ∀ v a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 A.F I') Unit ((f v).step a)) :
    rationalTripleFiltration A (fun v => y v ⊞₂ f v) = rationalTripleFiltration A y ⊞₂ rationalTripleFiltration A f := by
  obtain ⟨E, hg, hz, -, e⟩ := exists_chart_data_for_triple hy
  obtain ⟨E', hg', hz', -, e'⟩ := exists_chart_data_for_triple hf
  obtain ⟨E'', hBoxExt, hBoxMem, -, e''⟩ := exists_chart_data_for_triple fun v => (hy v).box (hf v)
  rw [e, e', e'']
  exact A.genericFiber_add_of_disjoint E E' E'' I I' hI' (hz ▸ copyTailWeight) (hz' ▸ wf)
    ⟨funext fun v => (hg' v).trans (hg v).symm, funext fun v => (hBoxExt v).trans (hg v).symm⟩
    (fun v => by rw [hz, hz', hBoxMem]) _ (zero_one_ne_zero ℚ)

theorem sum_gram_le_triple_gram {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, LocalModels.IsIntegerStep (f v) ρ) (u : A.M.F) :
    ∑ v, MetricCone.pairing2 (f v) u ≤ MetricCone.pairing2 (rationalTripleFiltration A f) u := by
  obtain ⟨D, -, hz, -, e⟩ := exists_chart_data_for_triple hf
  rw [e, ← hz]
  exact LocalModels.scaled_adjoint_product_nonneg D _ (zero_one_ne_zero ℚ) u

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
