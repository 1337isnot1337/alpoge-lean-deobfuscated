/- Reading edition
Proves the high-table gram plus the squared fibre interpolation norm is bounded by the
gram pairing of the interpolated layer against the combined high layer and fibre term,
under independence hypotheses. The name hDataZ states data. It holds Uniform2 Z, the
uniformity hypothesis.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.H.HighWeightTableBounds
public import P.Zeta.L.LinearTableSplitGram
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.D.DecreasingTablesAndConeTransport
public import P.ZeroEstimates.F.FibreInterpolationGramEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.HighWeightBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem gram_interp_ge_high_plus_fibre (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {Δ : Type} {Z' : SampleDomain → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (hDataZ : Uniform2 Z) (hZZPrime : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ highRange L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : IntegralProjectivePoint) :
    tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) + norm2 (fibreInterp p N y (s.weightLevelSet p)) ^ 2 ≤
      pairing2 (interpolatedLayer S L r N ℓ y Z s) (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s ⊞₂ fibreInterp p N y (s.weightLevelSet p)) := by
  have hK : IsDecreasingTable n (highWeightTable r L.a L.b L.c) := highWeightTable_bounded L
  have hb : ZeroEstimates.IsDecreasingProfile n L.b := by
    obtain ⟨hm, hB, ha, hz⟩ := L.bBounded
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.rankLeN.trans hm')⟩
  have hc : ZeroEstimates.IsDecreasingProfile n L.c := by
    obtain ⟨hm, hB, ha, hz⟩ := L.cBounded
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.rankLeN.trans hm')⟩
  have hX : IsDecreasingTable n (L.a • linearStageWeights r L.b L.c) := ZetaTheory.GridApproximation.TableConeTransport.scaled_linear_table_decreasing L.a hb hc
  have h1 := HighLayerGram.high_norm_sq_le_gram_interp S hW hn hp hrp L hN ℓ hℓ hy hDataZ hZZPrime s
  have hT : norm2 (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s) ^ 2 =
      tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) := by
    rw [← inner_self]
    exact gram_nodeShellPoint_same S hK hK hDataZ s
  have h2 := ZeroEstimates.Cone.fibre_interp_norm_sq_add_le_gram N y (fun v => nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v)) (s.weightLevelSet p)
  have h0 : ∑ v ∈ N, ∑ w ∈ N, pairing2 (y w) (nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v)) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
      rw [inner_comm]
      exact gram_eq_zero_of_indep hZZPrime (nodeShellPoint_inFixedPolar S hX hDataZ (ℓ v)) (nodeShellPoint_fixedByStabilizer S hX hDataZ (ℓ v)) (hy w hw)
  have hFunEq : (fun v => y v ⊞₂ nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v)) =
      fun v => nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v) ⊞₂ y v := funext fun v => box_comm _ _
  rw [h0, add_zero, hFunEq] at h2
  have h3 : pairing2 (interpolatedLayer S L r N ℓ y Z s) (fibreInterp p N y (s.weightLevelSet p)) = pairing2 (fibreInterp p N y (s.weightLevelSet p)) (interpolatedLayer S L r N ℓ y Z s) :=
    inner_comm _ _
  have h4 := inner_box_left_of_compatible (interpolatedLayer S L r N ℓ y Z s) (nodeShellPoint S n (highWeightTable r L.a L.b L.c) Z s) (fibreInterp p N y (s.weightLevelSet p))
  unfold interpolatedLayer at h1 h3 h4 ⊢
  linarith

end ZetaTheory.LayerDecomposition.HighWeightBounds
