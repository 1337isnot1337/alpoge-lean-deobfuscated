/- Reading edition
Finds one choice of resonance indices for which the decomposition error bound holds both
at Z and at the shifted variable Z + Z1.
-/

module
public import P.Zeta.T.ThreePartDecompositionBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem exists_decomposition_pair (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {Z₁ : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hZAux5 : Uniform2 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : isIndicatorOn L B) (s : IntegralProjectivePoint) :
    ∃ u : ℕ → IntegralProjectivePoint,
      dist (interpolatedLayer S L r N ℓ (fun _ => 0) Z s)
          (threePartDecomposition S L B Z s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ^ 2 ≤ logPrimeErrorBound p r n ∧
      dist (interpolatedLayer S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
          (threePartDecomposition S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ^ 2 ≤ logPrimeErrorBound p r n := by
  obtain ⟨u, hu⟩ := exists_decomposition_dist_sq_le S hW hn hp hrp L hN ℓ hℓ hB s
  have hZNondeg : Uniform2 Z := Uniform2.toPaired (E := Z) (E' := Z₁) hZAux5
  have hZSumNondeg : Uniform2 (fun ω => Z ω + Z₁ ω) := Uniform2.toPaired (Uniform2.pair_add_function_of_snd (E := Z) (E' := Z₁) hZAux5 id)
  exact ⟨u, hu Z hZNondeg, hu _ hZSumNondeg⟩

end ZetaTheory.LayerDecomposition
