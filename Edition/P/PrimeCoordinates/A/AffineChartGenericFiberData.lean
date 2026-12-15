/- Reading edition
Uses unipotent chart matrices at distinct affine points to package step indicators into
graded data, then defines a translated generic fibre point and its scaled degree for
injective point selections.
-/

module

public import P.PrimeCoordinates.E.EnergyMinimizersForLiftedFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} [Fintype ι]

theorem chartMatrix_coe (a : K) : LocalModels.chartMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem chartMatrix_det_ne_zero2 (a : K) : (LocalModels.chartMatrix (a : OnePoint K)).det ≠ 0 := by simp [chartMatrix_coe]
theorem chartMatrix_pairwise_cross {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    LocalModels.chartMatrix (c v : OnePoint K) 0 0 * LocalModels.chartMatrix (c w : OnePoint K) 0 1 ≠
      LocalModels.chartMatrix (c v : OnePoint K) 0 1 * LocalModels.chartMatrix (c w : OnePoint K) 0 0 := fun v w hvw => by
  simpa [chartMatrix_coe] using (h.ne hvw).symm
theorem isIntegerStep_indicator (U : M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U : M.F) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by norm_num), Filtration2.step_indicator_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Filtration2.step_indicator, h₀, h₁]
def chartData3 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : LocalModels.Data2 M k where
  g v := LocalModels.chartMatrix (c v : OnePoint K)
  det v := chartMatrix_det_ne_zero2 (c v)
  pairwise_first_rows_independent := chartMatrix_pairwise_cross h
  z v := Filtration2.indicator2 (U v)
  R _ := 1
  int v := isIntegerStep_indicator (U v)
def stepWindow (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def genericFiberPoint (hM : M.mass2 = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((chartData3 (ν ∘ σ) h fun v => stepWindow ϑ r (z (σ v)) v).h hM).eval2 (s, 1)).translate2 (-(r * ϑ))
  else 0
open Classical in
def chartDegreeWeight (hM : M.mass2 = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((chartData3 (ν ∘ σ) h fun v => stepWindow ϑ r (z (σ v)) v).h hM).degree4
  else 0

end AuxiliaryTheory.PrimeCoordinates
