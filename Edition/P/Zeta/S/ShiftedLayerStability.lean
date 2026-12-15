/- Reading edition
Bounds by 2√budget the change in the interpolated layer, boxed with a dominating weight
vector, when the variable is shifted by an independent Z1.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.S.SimultaneousDecompositionBound
public import P.Zeta.T.ThreePartShiftAbsorption
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem shifted_interpolated_dist_le (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {Z₁ : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hZAux5 : Uniform2 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : isIndicatorOn L B) {SquareMatrix : ProfileFamily r}
    (hTableValid : IsDecreasingTable n SquareMatrix) (hMUpper2 : ∀ i j μ, μ ∈ highRange L.a → highWeightTable r L.a L.b L.c i j μ ≤ SquareMatrix i j μ)
    (hEqFirstOutsideSupport : ∀ i j μ, μ ∉ highRange L.a → SquareMatrix i j μ = SquareMatrix 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (hMLower2 : ∀ j μ, μ ∉ highRange L.a → j < L.weightDepth → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ SquareMatrix 0 j μ) (s : IntegralProjectivePoint) :
    dist (interpolatedLayer S L r N ℓ (fun _ => 0) Z s ⊞₂ nodeShellPoint S n SquareMatrix Z₁ s)
        (interpolatedLayer S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ nodeShellPoint S n SquareMatrix Z₁ s) ≤ 2 * √(logPrimeErrorBound p r n) := by
  obtain ⟨u, h₁, h₂⟩ := exists_decomposition_pair (S := S) hW hn hp hrp L hN ℓ hℓ hZAux5 hB s
  have e := threePart_shift_absorb (S := S) (N := N) hW hn hp hrp L hZAux5 hB hTableValid hMUpper2 hEqFirstOutsideSupport hc₀ hMLower2 s u
  have k₁ : dist (interpolatedLayer S L r N ℓ (fun _ => 0) Z s)
      (threePartDecomposition S L B Z s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ≤ √(logPrimeErrorBound p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₁)
  have k₂ : dist (interpolatedLayer S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
      (threePartDecomposition S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ≤ √(logPrimeErrorBound p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₂)
  have hAddRightNonexpansive : ∀ x x' y : W.M.F, dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := fun x x' y => by
    simpa using dist_box_eq_of_compatible x y x' y
  calc _ ≤ dist (interpolatedLayer S L r N ℓ (fun _ => 0) Z s ⊞₂ nodeShellPoint S n SquareMatrix Z₁ s)
          ((threePartDecomposition S L B Z s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ⊞₂ nodeShellPoint S n SquareMatrix Z₁ s) +
        dist ((threePartDecomposition S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ⊞₂
            nodeShellPoint S n SquareMatrix Z₁ s)
          (interpolatedLayer S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ nodeShellPoint S n SquareMatrix Z₁ s) := by
        rw [← e]; exact dist_triangle _ _ _
    _ ≤ √(logPrimeErrorBound p r n) + √(logPrimeErrorBound p r n) := by
        gcongr
        · exact (hAddRightNonexpansive _ _ _).trans k₁
        · exact (hAddRightNonexpansive _ _ _).trans (by rw [dist_comm]; exact k₂)
    _ = 2 * √(logPrimeErrorBound p r n) := by ring

end ZetaTheory.LayerDecomposition
