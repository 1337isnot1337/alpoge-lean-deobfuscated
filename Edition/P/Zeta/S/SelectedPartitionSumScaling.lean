/- Reading edition
Distributes scalar multiplication over finite box sums and rewrites a scaled partition sum
using zero contributions outside the selected coordinates.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.G.GradedFamilyConstructions
public import P.Zeta.C.CRTSplittingAndIndependence
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.MixedCoordinateComparison.BoxSumScaling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

variable {w : Setup2}

theorem smul_box_sum {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • coneSum s x = coneSum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact MetricCone.smul_zero2 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [MetricCone.smul_box, ih]

end ZetaTheory.MixedCoordinateComparison.BoxSumScaling

namespace ZetaTheory.MixedCoordinateComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

variable {w : Setup2} {sc : InfiniteDepthScaling} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' degreeVec : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

theorem smul_selected_partition_eq_box_sum (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
    (hU : Uniform2 (fun ω k => (X₁ k ω, E k ω))) (ρ : ℝ≥0) :
    ρ • w.errorOutput ch X₁ E = coneSum Finset.univ fun k : σ × Fin N =>
      if k.1 ∈ ch then ρ • partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k)) else (0 : w.A.M.F) := by
  have hPairIndep : mutuallyIndep (fun k : σ × Fin N => pair2 (X₁ k) (E k)) :=
    (nondegenerate_family_iff (E := fun k ω => (X₁ k ω, E k ω)).1 hU).2
  have hL : ∀ k, Loc (pair2 (X₁ k) (E k)) := hPairIndep.1
  obtain ⟨𝒦, hFamilySpec, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hPairIndep
    (x := fun k => partitionValue w.A.toEquivariantModel (pair2 (X₁ k) (E k))) fun k => ⟨polar_partitionElement (hL k), partitionElement_fixedByStabilizer (hL k)⟩
  unfold Setup2.errorOutput
  rw [BoxSumScaling.smul_box_sum,
    IndependentCoordinates.finsetBoxSum_filter_eq_ite hFamilySpec (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => hFamilySpec.smul ρ _ (hmem k)]

end ZetaTheory.MixedCoordinateComparison
