/- Reading edition
Bounds the squared distance between a fibre-interpolated window sum and its cone model by
(r+1)r²n·log p, and extends this to κ-fold sums using a diagonal double-sum identity.
-/

module
public import P.Zeta.P.ProjectiveNodeLevels
public import P.Zeta.D.DigitwiseInterpolationEnergy
public import P.Zeta.T.ThreeNodeGramAndInterpolationBounds
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.M.MaximizingPairScoreBounds
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.ThreeNodeInterpolation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

theorem fibreInterp_dist_sq_le (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {level2 : ℝ≥0} {J : Set ℝ}
    (hIndexJ : MeasurableSet J) (hJSubset2 : J ⊆ Set.Ici (2 * (level2 : ℝ)) ∩ admissibleWindow p) :
    dist (fibreInterp p (nodeLevels p) (fun x => nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) •
        descendingProfileFamily r n (J.indicator fun _ => (1 : ℝ≥0))) Z (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0)))
      (ZeroEstimates.Cone.coneSum2 S n (fun _ : Fin (r + 1) =>
        (level2 * r) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) Z) ^ 2 ≤
      (r + 1) * r ^ 2 * n * Real.log p := by
  classical
  set I : ℝ := logInner p (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0)))
    (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set z : OnePoint (ZMod p) → W.M.F := fun x => nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) •
    descendingProfileFamily r n (J.indicator fun _ => (1 : ℝ≥0))) Z (nodeOfIndex2 (nodeIndex p x)) with hz
  set X := ZeroEstimates.Cone.coneSum2 S n (fun _ : Fin (r + 1) =>
    (level2 * r) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) Z with hX
  set s := IntegralProjectivePoint.weightLevelSet p (some 0)
  have h1 := fibreInterp_norm_sq_le S hW hn hp hDataZ hIndexJ hJSubset2 (Z' := fun _ : SampleDomain => ()) (FiniteProbability.indep_const_unit hDataZ.1)
    (y := fun _ => 0) (fun _ _ => ImportedChain.fixedByStabilizer_zero _) s
  simp only [MetricCone.box_zero, ImportedGap.forty_sigma_le_two_hundred_sq, MetricCone.normOf_zero] at h1
  have h3 : n * level2 ^ 2 * r * I * 2 * (r * (r + 1) / 2) ≤ pairing2 (fibreInterp p (nodeLevels p) z s) X := by
    refine le_trans (le_of_eq ?_) (sum_gram_le_projective_op_gram (nodeLevels p) z s X)
    rw [Finset.sum_congr rfl fun x _ => gram_node_constant_profile S hIndexJ hDataZ _ level2 _,
      sum_aux_points_eq_sum_fin (fun k => (n : ℝ) * ((level2 * (complementWeight k).toNNReal : ℝ≥0) : ℝ) * level2 * r * I * (r * (r + 1) / 2))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (unitA_bounds_and_sum.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, unitA_bounds_and_sum.2]
    ring
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, ← MetricCone.inner_self X, hX, gram_constant_profile_self S hIndexJ hDataZ level2]
  push_cast at h1 h3 ⊢
  nlinarith

private theorem sum_sum_eq_diag_of_offdiag_zero {κ : ℕ} (f : Fin κ → Fin κ → ℝ) (hf : ∀ k l, k ≠ l → f k l = 0) :
    ∑ k, ∑ l, f k l = ∑ k, f k k :=
  Finset.sum_congr rfl fun k _ =>
    Finset.sum_eq_single k (fun l _ hl => hf k l (Ne.symm hl)) (by simp)

theorem fibreInterp_sum_dist_sq_le (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {level2 : ℝ≥0} {J : Set ℝ}
    (hIndexJ : MeasurableSet J) (hJSubset2 : J ⊆ Set.Ici (2 * (level2 : ℝ)) ∩ admissibleWindow p) :
    dist (fibreInterp p (nodeLevels p) (fun x => coneSum Finset.univ fun k : Fin κ =>
        nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) • descendingProfileFamily r n (J.indicator fun _ => (1 : ℝ≥0)))
          (fun ω => Z ω k) (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0)))
      (coneSum Finset.univ fun k : Fin κ => ZeroEstimates.Cone.coneSum2 S n (fun _ : Fin (r + 1) =>
        (level2 * r) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0))) fun ω => Z ω k) ^ 2 ≤
      κ * ((r + 1) * r ^ 2 * n * Real.log p) := by
  classical
  set I : ℝ := logInner p (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0)))
    (ZeroEstimates.cut2 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set c : ProfileFamily r := fun _ => (level2 * r) • ZeroEstimates.Cone.prefixProfile n (J.indicator fun _ => (1 : ℝ≥0)) with hc
  have hNCBound : IsDecreasingTable n c := fun _ => is_decreasing_profile_smul_indicator hIndexJ _
  have hNondegZ : ∀ k, Uniform2 fun ω => Z ω k := fun k => ((nondegenerate_family_iff (E := fun k ω => Z ω k)).1 hDataZ).1 k
  set L : Fin κ → OnePoint (ZMod p) → W.M.F := fun k x =>
    nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) • descendingProfileFamily r n (J.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (nodeOfIndex2 (nodeIndex p x)) with hL
  set pairMap : Fin κ → W.M.F := fun k => ZeroEstimates.Cone.coneSum2 S n c fun ω => Z ω k with hXsAux
  set s0 := IntegralProjectivePoint.weightLevelSet p (some 0)
  choose ℒ hFlatSubcone hmem hUniformExists using fun w => exists_flat_subcone_node_copies S hDataZ w
  have hPairMapEq : ∀ k w, pairMap k = nodeShellPoint S n c (fun ω => Z ω k) w := fun k w =>
    (nodeShellPoint_of_constant_rows S hNCBound (fun _ => rfl) (hNondegZ k) w).symm
  have hLMem : ∀ k x, L k x ∈ ℒ (nodeOfIndex2 (nodeIndex p x)) := fun k x => hmem _ _ (decreasing_scaled_indicator_table hIndexJ _) k
  have hPairMapMem : ∀ k w, pairMap k ∈ ℒ w := fun k w => by rw [hPairMapEq k w]; exact hmem w c hNCBound k
  set B : ℝ := n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * level2) ^ 2 * I) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ I := by
      rw [hI, ← integral_sq_eq_logInner_cutOut]
      exact setIntegral_nonneg ZeroEstimates.Cone.measurableSet_admissibleWindow fun μ _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    positivity
  have hnorm : ∀ t : Finset (Fin κ),
      norm2 (fibreInterp p (nodeLevels p) (fun x => coneSum t fun k => L k x) s0) ^ 2 ≤ t.card * B := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simp only [finsetBoxSum_empty, ImportedGap.forty_sigma_le_two_hundred_sq, MetricCone.normOf_zero, Finset.card_empty]
      simp
    · intro a t ha ih
      have hsplit : (fun x => coneSum (insert a t) fun k => L k x) =
          fun x => L a x ⊞₂ coneSum t fun k => L k x := by
        funext x
        exact finset_box_sum_insert_of_flat (hFlatSubcone (nodeOfIndex2 (nodeIndex p x))) ha fun k _ => hLMem k x
      have hind : Indep (fun ω => Z ω a) fun ω (k : t) => Z ω k :=
        Uniform2.indep_of_avoiding_coordinate (E := fun k ω => Z ω k) hDataZ (i := Subtype.val) fun k h => ha (h ▸ k.2)
      have hfix : ∀ v ∈ nodeLevels p, Invariant2 (fun ω (k : t) => Z ω k) (coneSum t fun k => L k v) := by
        intro v _ g hg
        rw [smul_finset_box_sum]
        refine finsetBoxSum_congr fun k hk => ?_
        refine Invariant2.mono (nodeShellPoint_fixedByStabilizer S (decreasing_scaled_indicator_table hIndexJ _) (hNondegZ k) _) (fun ω ω' h => ?_) g hg
        exact congrFun h ⟨k, hk⟩
      have h := fibreInterp_norm_sq_le S hW hn hp (hNondegZ a) hIndexJ hJSubset2 hind hfix s0
      rw [hsplit, Finset.card_insert_of_notMem ha]
      calc norm2 (fibreInterp p (nodeLevels p) (fun x => L a x ⊞₂ coneSum t fun k => L k x) s0) ^ 2
          ≤ B + norm2 (fibreInterp p (nodeLevels p) (fun x => coneSum t fun k => L k x) s0) ^ 2 := h
        _ ≤ ((t.card + 1 : ℕ) : ℝ) * B := by push_cast; nlinarith [ih]
  have hX2 : pairing2 (coneSum Finset.univ pairMap) (coneSum Finset.univ pairMap) =
      κ * ((r + 1) * (n * (((r : ℝ) * level2) ^ 2 * I))) := by
    rw [(hFlatSubcone (nodeOfIndex2 0)).inner_cone_sum_cone_sum (fun k _ => hPairMapMem k _) (fun k _ => hPairMapMem k _),
      sum_sum_eq_diag_of_offdiag_zero _ fun k l hkLeLam => by rw [hPairMapEq k (nodeOfIndex2 0), hPairMapEq l (nodeOfIndex2 0)]; exact hUniformExists _ c c hNCBound hNCBound k l hkLeLam]
    simp only [hXsAux, hc, gram_constant_profile_self S hIndexJ (hNondegZ _) level2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have hGramSumEq : ∀ x, pairing2 (coneSum Finset.univ fun k => L k x) (coneSum Finset.univ pairMap) =
      κ * (n * (level2 * (complementWeight (nodeIndex p x)).toNNReal : ℝ≥0) * level2 * r * I * (r * (r + 1) / 2)) := fun x => by
    rw [(hFlatSubcone (nodeOfIndex2 (nodeIndex p x))).inner_cone_sum_cone_sum (fun k _ => hLMem k x) (fun k _ => hPairMapMem k _),
      sum_sum_eq_diag_of_offdiag_zero _ fun k l hkLeLam => by
        rw [hPairMapEq l (nodeOfIndex2 (nodeIndex p x))]; exact hUniformExists _ _ c (decreasing_scaled_indicator_table hIndexJ _) hNCBound k l hkLeLam]
    simp only [hL, hXsAux, hc, gram_node_constant_profile S hIndexJ (hNondegZ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h3 : κ * (n * level2 ^ 2 * r * I * 2 * (r * (r + 1) / 2)) ≤
      pairing2 (fibreInterp p (nodeLevels p) (fun x => coneSum Finset.univ fun k => L k x) s0) (coneSum Finset.univ pairMap) := by
    refine le_trans (le_of_eq ?_) (sum_gram_le_projective_op_gram (nodeLevels p) _ s0 _)
    rw [Finset.sum_congr rfl fun x _ => hGramSumEq x, sum_aux_points_eq_sum_fin (fun k => (κ : ℝ) *
      (n * ((level2 * (complementWeight k).toNNReal : ℝ≥0) : ℝ) * level2 * r * I * (r * (r + 1) / 2)))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (unitA_bounds_and_sum.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, unitA_bounds_and_sum.2]
    ring
  have h1 := hnorm Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, ← MetricCone.inner_self (coneSum Finset.univ pairMap), hX2]
  push_cast at h1 h3 ⊢
  nlinarith

end ZetaTheory.Filter
