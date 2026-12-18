/- Reading edition
Defines unimodular matrices for 0, 1, infinity and commutes mod-P reduction with
discretization. Under DegreeEstimates, proves finite-basic and degree bounds and
bounds the glued fiber norm of finite-basic integer-step triples by char-P reduction.
-/

module

public import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
public import P.AdditionalResults.N.NineModuleAggregateImport
import P.Auxiliary.C.ConeGenerationAndReduction
import P.PrimeCoordinates.P.PartitionElementsAndEntropy

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

theorem gluedFiber_eq_genericFiber_of_eq {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (hM :
    M.mass2 = 1) {k : ℕ} (D : LocalModels.Data2 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = LocalModels.chartMatrix (N v)) {s : K × K} (hs : s ≠ 0) :
    genericFiberOrZero hM N D.z s = (D.h hM).eval2 s :=
  gluedFiber_eq_genericFiber hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def standardThreeMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem chartMatrix_standardThreePoints (K : Type) [Field K] (v : Fin 3) : LocalModels.chartMatrix (zeroOneInfinity K v) =
    intMatrixCast K (standardThreeMatrices v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [zeroOneInfinity, LocalModels.chartMatrix, standardThreeMatrices, intMatrixCast]
theorem det_standardThreeMatrices (v : Fin 3) : (standardThreeMatrices v).det = 1 := by
  fin_cases v <;> simp [standardThreeMatrices]
theorem entryNorm_standardThreeMatrices_le (v : Fin 3) : matrixHeight (standardThreeMatrices v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [standardThreeMatrices]
theorem zero_one_ne_zero (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : ArithmeticModel} {Γ : Type} {Z : SampleDomain → Γ} {I : Finset CoordSlot} {l : ℝ≥0} {ρ : ℕ}
theorem reduceFiltration_rvFiltration (P : Nat.Primes) (h : Loc Z) : A.reduceFiltration P (scaledRvFiltration A.toEquivariantModel l Z) =
    scaledRvFiltration (A.res P) l Z := by
  rw [scaledRvFiltration, ArithmeticModel.reduce_smul, ArithmeticModel.reduce_F_of_admissible P
      (PrimeCoordinates.partitionPath_isAdapted h), scaledRvFiltration]
theorem reduceFiltration_discretize (P : Nat.Primes) (y : A.M.F) : A.reduceFiltration P (adjustFiltration ρ y) =
    adjustFiltration ρ (A.reduceFiltration P y) := by
  rw [adjustFiltration, adjustFiltration, ArithmeticModel.reduce_truncate, ArithmeticModel.reduce_discretize]

theorem discretize_rvFiltration_basic_and_deg {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) (hl :
    l ≠ 0) (h : DependsOn Z (I : Set CoordSlot)) :
    A.isFiniteBasic (adjustFiltration ρ (scaledRvFiltration A.toEquivariantModel l Z)) ∧
    d.D (adjustFiltration ρ (scaledRvFiltration A.toEquivariantModel l Z)) ≤ C * (MetricCone.norm2 (scaledRvFiltration A.toEquivariantModel l Z) + 1) ∧
    ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I) Unit ((adjustFiltration ρ
        (scaledRvFiltration A.toEquivariantModel l Z)).step a) := by
  have on := PartitionPath.supported_F (PrimeCoordinates.dependsOn_iff_kerOn.1 h)
  have hScale := on.rescaleTime (ξ := l) (by positivity)
  rw [scaledRvFiltration, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.discretization _ 1 0 one_pos ρ ⟨I, hScale⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [adjustFiltration, Filtration2.step_truncate]
  split_ifs
  exacts [SubmoduleModel.Generated.top _, .gen ⟨_, _, ⟨I, hScale⟩, hScale, rfl⟩, .bot _]

theorem isFiniteBasic_discretize_rvFiltration {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) (h :
    Loc Z) : A.isFiniteBasic (adjustFiltration ρ (scaledRvFiltration A.toEquivariantModel l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [scaledRvFiltration, MetricCone.zero_smul2]
    exact (ArithmeticModel.isFiniteBasic.zero_filtration.discretize 0 one_pos).truncate2 ρ
  · exact (discretize_rvFiltration_basic_and_deg hA hl h.choose_spec).1

theorem norm_gluedFiber_le_charP {d : DegreeTheory A} {C : ℝ} (hA : d.DegreeEstimates C) {y : Fin 3 →
    A.M.F} (hf : ∀ v, A.isFiniteBasic (y v))
    (hρ : ∀ v, LocalModels.IsIntegerStep (y v) ρ) (P : Nat.Primes) : MetricCone.norm2 (genericFiberOrZero A.mass
        (zeroOneInfinity ℚ) y (0, 1)) ≤
      MetricCone.norm2 (perfectFieldFiltration (K := AlgebraicClosure (ZMod P)) P (zeroOneInfinity _) (fun v => A.reduceFiltration P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := setup_exists (M := A.M) standardThreePoints_injective (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := setup_exists (M := (A.res P).M) standardThreePoints_injective (ρ := fun _ => ρ)
    fun v => ArithmeticModel.bounded_by_reduce P (hρ v)
  let E : ArithmeticModel.IntegralSupportData A 3 := ⟨D, standardThreeMatrices, fun v =>
      (hg v).trans (chartMatrix_standardThreePoints ℚ v), det_standardThreeMatrices, hf, 1,
      entryNorm_standardThreeMatrices_le⟩
  obtain ⟨redData, h0, -, hP⟩ := hA.goodReduction E
  have hPred := (hP P D' ⟨fun v => (hg' v).trans (chartMatrix_standardThreePoints _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (zero_one_ne_zero ℚ) (zero_one_ne_zero _)
  rw [← gluedFiber_eq_genericFiber_of_eq _ D' hg' (zero_one_ne_zero _), ← gluedFiber_eq_genericFiber_of_eq _ D hg
      (zero_one_ne_zero ℚ), hz'] at hPred
  rw [charPGlued_eq_gluedFiber (A.res P).mass P standardThreePoints_injective fun v => ⟨ρ, ArithmeticModel.bounded_by_reduce P (hρ v)⟩]
  exact le_of_sq_le_sq (hPred.ge.trans' (by linarith [h0 P])) (normOf_nonneg _)

end AuxiliaryTheory.GrowthScaleModels
