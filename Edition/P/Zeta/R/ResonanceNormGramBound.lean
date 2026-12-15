/- Reading edition
Shows there is an index for which the squared norm of the odd-resonance vector is at most
its Gram pairing with the interpolated layer, for every nondegenerate variable and
independent fixed data.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.B.BandTableMeasurability
public import P.Zeta.C.CoprimePairExistence
public import P.Zeta.R.ResonanceCoordinateSplit
public import P.Zeta.O.OddResonanceEnergyBound
public import P.Zeta.I.InterlacedPullbackAssembly
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem exists_resonance_norm_sq_le_gram (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {B : Set ℝ} (hB : isIndicatorOn L B)
    {e : ℕ} (he : Odd e) (s : IntegralProjectivePoint) :
    ∃ u : IntegralProjectivePoint, ∀ (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) {Δ : Type} {Z' : SampleDomain → Δ}
      {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, Invariant2 Z' (y v)) → Uniform2 Z → Indep Z Z' →
      norm2 (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z u) ^ 2 ≤
        pairing2 (interpolatedLayer S L r N ℓ y Z s) (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z u) := by
  classical
  obtain ⟨f, g, hfg, hδ, c, hcd, hfix, hSpec⟩ := exists_coprime_pair_low_degree N hN he
  obtain ⟨t, ht⟩ := hSpec s
  refine ⟨t, fun Z Δ Z' y hy hInterp hBound => ?_⟩
  have hK : IsDecreasingTable n (oddResonanceTable r L.a L.c L.weightDepth B e) := HighLayerGram.oddResonanceTable_bounded L hB.1 e
  have hKI : isInterlaced p (oddResonanceTable r L.a L.c L.weightDepth B e) := (resonance_split_properties L hB hrp he 0).2.2.2.2.2.2.2
  have hP := fun v : OnePoint (ZMod p) => resonance_split_properties L hB hrp he (e - c v)
  set u : OnePoint (ZMod p) → W.M.F := fun v => if v ∈ N then y v else 0 with hu
  have hU : ∀ v, FixedByFiniteCoordStabilizer (u v) := by
    intro v
    by_cases hWitness : v ∈ N
    · simp only [hu, if_pos hWitness]
      exact (hy v hWitness).fixed_by_finite_coord_stabilizer hBound.2.1
    · simp only [hu, if_neg hWitness]
      exact (AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero (X := W.M.F) Z').fixed_by_finite_coord_stabilizer hBound.2.1
  have key := WeightedSupport2.interlaced_pullback_pairing_bound S hW hn hInterp hK hKI f g hfg hδ N (fun v => e - c v) hfix
    (fun v => cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b) (fun v => complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c)
    (fun v => (hP v).1) (fun v h0 => (hP v).2.2.2.2.2.1 h0) (fun v => (hP v).2.1) (fun v => (hP v).2.2.2.1)
    (fun v i l μ hμ _ => (hP v).2.2.2.2.2.2.1 i l μ hμ) ℓ ℓ hℓ hℓ (fun v _ => (hP v).2.2.1) u hU s t ht
  have hsum := oddResonance_energy_le L hB hrp he N hN c (pairDegree f g) hcd
  have hT : norm2 (nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z t) ^ 2 =
      tableGram p n (oddResonanceTable r L.a L.c L.weightDepth B e) (oddResonanceTable r L.a L.c L.weightDepth B e) := by
    rw [← inner_self]
    exact gram_nodeShellPoint_same S hK hK hInterp t
  have hEval : interpolatedLayer S L r N ℓ y Z s = fibreInterp p N (fun v =>
      nodeShellPoint S n (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b) Z (ℓ v) ⊞₂
        nodeShellPoint S n (complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c) Z (ℓ v) ⊞₂ u v) (s.weightLevelSet p) := by
    unfold interpolatedLayer
    refine projective_op_congr (fun v hWitness => ?_) _
    rw [← nodeShellPoint_add S (hP v).1 (hP v).2.1 hInterp, (hP v).2.2.2.2.1]
    simp only [hu, if_pos hWitness]
  rw [hT, hEval]
  exact le_trans hsum key

end ZetaTheory.LayerDecomposition
