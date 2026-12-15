/- Reading edition
Pairs the scaled linear table with the remainder table symmetrically under index reversal
to get a two-thirds gram identity, then bounds the remainder layer norm by its pairing
with the interpolated layer.
-/

module
public import P.Zeta.B.BandTableMeasurability
public import P.Zeta.S.ShellPackageLowerBounds
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.D.DecreasingTablesAndConeTransport
public import P.ZeroEstimates.P.ProjectiveProfileGramEstimates
public import P.ZeroEstimates.F.FibreInterpolationGramEstimates
import P.CoordinateModels.C.CATZeroMidpointLimitBounds
import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.HighLayerGram

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

private theorem sum_gram_le_fibreInterp (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F)
    (s : OnePoint (ZMod p)) (u : W.M.F) : ∑ v ∈ N, pairing2 (z v) u ≤ pairing2 (fibreInterp p N z s) u := by
  have h := sum_gram_le_supportFiberLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
    (embed2 (K := PrimeFieldClosure p) p s) u
  rw [Finset.sum_map] at h
  simpa only [ImportedGap.invFun_projective_embedding, fibreInterp] using h

private theorem is_decreasing_profile_of_le {weightDepth : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile weightDepth b) (hDomLeN : weightDepth ≤ n) :
    ZeroEstimates.IsDecreasingProfile n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (hDomLeN.trans hm)⟩

private theorem remainder_pair_product_eq (a : ℝ≥0) (lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (((a • linearStageWeights r b c) i j μ + (a • linearStageWeights r b c) (Fin.rev i) j μ : ℝ≥0) : ℝ) *
        (remainderTable r (a : ℝ) lo b c B i j μ : ℝ) =
      2 / 3 * ((remainderTable r (a : ℝ) lo b c B i j μ : ℝ) * (remainderTable r (a : ℝ) lo b c B i j μ : ℝ)) := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  have hWitness : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
  simp only [remainderTable, linearStageWeights, Pi.smul_apply, smul_eq_mul, hWitness]
  by_cases h : μ ∈ remainderRange (a : ℝ) lo B
  · rw [Set.indicator_of_mem h, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hi]
    ring
  · simp [Set.indicator_of_notMem h]

private theorem blockMinGram_pair_eq_two_thirds {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : IsDecreasingTable n (a • linearStageWeights r b c)) (hK : IsDecreasingTable n (remainderTable r (a : ℝ) lo b c B)) (i : Fin (r + 1)) :
    ZeroEstimates.Cone.blockMinGram p n ((a • linearStageWeights r b c) i) (remainderTable r (a : ℝ) lo b c B i) +
        ZeroEstimates.Cone.blockMinGram p n ((a • linearStageWeights r b c) (Fin.rev i)) (remainderTable r (a : ℝ) lo b c B i) =
      2 / 3 * ZeroEstimates.Cone.blockMinGram p n (remainderTable r (a : ℝ) lo b c B i) (remainderTable r (a : ℝ) lo b c B i) := by
  rw [← ZeroEstimates.block_min_gram_add_left (hA i) (hA (Fin.rev i)) (hK i)]
  unfold ZeroEstimates.Cone.blockMinGram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold logInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  unfold ZeroEstimates.cut2
  by_cases hμ : μ ∈ admissibleWindow p
  · simp only [Set.indicator_of_mem hμ]
    exact remainder_pair_product_eq a lo b c B i j μ
  · simp [Set.indicator_of_notMem hμ]

private theorem three_gram_linear_remainder_eq {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : IsDecreasingTable n (a • linearStageWeights r b c)) (hK : IsDecreasingTable n (remainderTable r (a : ℝ) lo b c B)) :
    3 * tableGram p n (a • linearStageWeights r b c) (remainderTable r (a : ℝ) lo b c B) =
      tableGram p n (remainderTable r (a : ℝ) lo b c B) (remainderTable r (a : ℝ) lo b c B) := by
  unfold tableGram
  have hRevSumEq : ∑ i, ZeroEstimates.Cone.blockMinGram p n ((a • linearStageWeights r b c) (Fin.rev i)) (remainderTable r (a : ℝ) lo b c B i) =
      ∑ i, ZeroEstimates.Cone.blockMinGram p n ((a • linearStageWeights r b c) i) (remainderTable r (a : ℝ) lo b c B i) :=
    Equiv.sum_comp Fin.revPerm fun i => ZeroEstimates.Cone.blockMinGram p n ((a • linearStageWeights r b c) i) (remainderTable r (a : ℝ) lo b c B i)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => blockMinGram_pair_eq_two_thirds (p := p) hA hK i
  rw [Finset.sum_add_distrib, hRevSumEq, ← Finset.mul_sum] at hsum
  linarith

theorem remainder_norm_sq_le_gram_interp (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {Δ : Type} {Z' : SampleDomain → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (hDataZ : Uniform2 Z) (hZZPrime : Indep Z Z') {B : Set ℝ} (hB : isIndicatorOn L B) (s : IntegralProjectivePoint) :
    norm2 (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s) ^ 2 ≤
      pairing2 (interpolatedLayer S L r N ℓ y Z s) (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s) := by
  have hK : IsDecreasingTable n (remainderTable r L.a L.lo L.b L.c B) := remainderTable_bounded L hB.1
  have hA : IsDecreasingTable n (L.a • linearStageWeights r L.b L.c) :=
    TableConeTransport.scaled_linear_table_decreasing L.a (is_decreasing_profile_of_le L.bBounded L.rankLeN) (is_decreasing_profile_of_le L.cBounded L.rankLeN)
  have hu : ∀ v, nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s = nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z (ℓ v) :=
    fun v => (nodeShellPoint_of_constant_rows S hK (fun _ => rfl) hDataZ s).trans (nodeShellPoint_of_constant_rows S hK (fun _ => rfl) hDataZ (ℓ v)).symm
  have hConeBound : ∀ v ∈ N, tableGram p n (L.a • linearStageWeights r L.b L.c) (remainderTable r L.a L.lo L.b L.c B) ≤
      pairing2 (nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v) ⊞₂ y v) (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s) := by
    intro v hWitness
    have h0 : pairing2 (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s) (y v) = 0 :=
      gram_eq_zero_of_indep hZZPrime (nodeShellPoint_inFixedPolar S hK hDataZ s) (nodeShellPoint_fixedByStabilizer S hK hDataZ s) (hy v hWitness)
    have hg : pairing2 (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s) (nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v)) =
        tableGram p n (L.a • linearStageWeights r L.b L.c) (remainderTable r L.a L.lo L.b L.c B) := by
      rw [inner_comm, hu v]
      exact gram_nodeShellPoint_same S hA hK hDataZ (ℓ v)
    have hb := inner_box_left_of_compatible (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s) (nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v)) (y v)
    rw [inner_comm]
    linarith
  have hsum := sum_gram_le_fibreInterp N (fun v => nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.weightLevelSet p)
    (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s)
  have hle := Finset.sum_le_sum hConeBound
  rw [Finset.sum_const, hN, nsmul_eq_mul] at hle
  have hNormSqEq : norm2 (nodeShellPoint S n (remainderTable r L.a L.lo L.b L.c B) Z s) ^ 2 =
      tableGram p n (remainderTable r L.a L.lo L.b L.c B) (remainderTable r L.a L.lo L.b L.c B) := by
    rw [← inner_self]
    exact gram_nodeShellPoint_same S hK hK hDataZ s
  have h3 := three_gram_linear_remainder_eq (p := p) hA hK
  have hL : interpolatedLayer S L r N ℓ y Z s =
      fibreInterp p N (fun v => nodeShellPoint S n (L.a • linearStageWeights r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.weightLevelSet p) := rfl
  rw [hL, hNormSqEq]
  push_cast at hle
  linarith

end ZetaTheory.LayerDecomposition.HighLayerGram
