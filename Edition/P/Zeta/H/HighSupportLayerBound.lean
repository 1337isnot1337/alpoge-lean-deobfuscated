/- Reading edition
Rewrites the scaled linear table componentwise. Under `1 ≤ n`, `7 ≤ p`, `r < p`, a
three-point set `N`, uniformity of `Z`, and independence of `Z` and `Z'`, it bounds the
squared distance between the interpolated layer and the box sum of the high-weight table
point and the fibre interpolation by `logPrimeErrorBound p r n`, when both tables vanish
outside the high range. Warning: `hDataZ` states `Uniform2 Z`.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.D.DigitwiseInterpolationEnergy
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.H.HighWeightTableBounds
public import P.Zeta.H.HighLayerEnergyComparison
public import P.Zeta.H.HighLayerInterpolatedGramBound
public import P.CoordinateModels.P.PairedLevelFunctionOrder

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem smul_linearTable_eq (L : LayerData p n) :
    L.a • linearStageWeights r L.b L.c = linearRowTable r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem interpolated_dist_sq_le_of_high (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {Δ : Type} {Z' : SampleDomain → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (hDataZ : Uniform2 Z) (hZZPrime : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ highRange L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : IntegralProjectivePoint) :
    dist (interpolatedLayer S L r N ℓ y Z s) (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s ⊞₂ fibreInterp p N y (s.weightLevelSet p)) ^ 2 ≤
      logPrimeErrorBound p r n := by
  have hK := HighWeightBounds.highWeightTable_bounded (r := r) L
  have hnorm : norm2 (interpolatedLayer S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, nodeEnergyBound p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        norm2 (fibreInterp p N y (s.weightLevelSet p)) ^ 2 := by
    have h := norm_sq_fibreInterp_le_energy S hW hn hDataZ hZZPrime N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => HighWeightBounds.isDecreasingProfile_smul3 L.bBounded L.rankLeN L.a)
      (fun _ => HighWeightBounds.isDecreasingProfile_smul3 L.cBounded L.rankLeN L.a) ℓ hℓ hy (s.weightLevelSet p)
    rw [interpolatedLayer, smul_linearTable_eq]
    exact h
  have hfix : Invariant2 Z' (fibreInterp p N y (s.weightLevelSet p)) := AuxiliaryTheory.CoordinateModels.LevelFunctionOrder.fixedByStabilizer_fibreInterp hy _
  have h0 : pairing2 (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s) (fibreInterp p N y (s.weightLevelSet p)) = 0 :=
    gram_eq_zero_of_indep hZZPrime (nodeShellPoint_inFixedPolar S hK hDataZ s) (nodeShellPoint_fixedByStabilizer S hK hDataZ s) hfix
  have hT : norm2 (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s) ^ 2 =
      tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) := by
    rw [← inner_self]
    exact gram_nodeShellPoint_same S hK hK hDataZ s
  have hNormSqEq : norm2 (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s ⊞₂ fibreInterp p N y (s.weightLevelSet p)) ^ 2 =
      tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) + norm2 (fibreInterp p N y (s.weightLevelSet p)) ^ 2 := by
    rw [normOf_box_sq, h0, hT]
    ring
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = norm2 x ^ 2 + norm2 x' ^ 2 - 2 * pairing2 x x' := by
    intro x x'
    unfold pairing2
    ring
  have hsum := HighWeightBounds.integrated_energy_le_high_gram (r := r) hp L hN hhi
  have hEstimate := HighWeightBounds.gram_interp_ge_high_plus_fibre S hW hn hp hrp L hN ℓ hℓ hy hDataZ hZZPrime hhi s
  rw [hd]
  linarith

end ZetaTheory.LayerDecomposition
