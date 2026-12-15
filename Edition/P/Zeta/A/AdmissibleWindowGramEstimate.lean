/- Reading edition
Shows admissible weight families are closed under addition, that window sums split off a
single index and stay fixed by coordinate stabilizers, and bounds a weighted window mass
by an inner product.
-/

module
public import P.Zeta.V.ValuationCompatibleWeights
public import P.Zeta.T.ThreeNodeGramAndInterpolationBounds
public import P.Zeta.N.NondegenerateFamilyProjection
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ValuationCompatibleWeights.WindowGramEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.WeightedSupport2 ZetaTheory.Filter ZetaTheory.Filter.TransportedFamily

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

theorem isAdmissible_add {a b : ProfileFamily r} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) : IsDecreasingTable n (a + b) := by
  intro i
  obtain ⟨hAFamily, ⟨A, hA⟩, hADistBound, hAApprox⟩ := ha i
  obtain ⟨hBFamily, ⟨B, hB⟩, hBDistBound, hBApprox⟩ := hb i
  refine ⟨fun m => (hAFamily m).add (hBFamily m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hADistBound m μ) (hBDistBound m μ), fun m hm => ?_⟩
  funext μ
  simp [Pi.add_apply, hAApprox m hm, hBApprox m hm]

theorem fixedByStabilizer_of_component {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (k : Fin κ) {y : W.M.F}
    (h : Invariant2 (fun ω => Z ω k) y) : Invariant2 Z y :=
  h.mono fun _ _ hω => congrFun hω k

theorem fixedByFiniteCoordStabilizer_boxSum {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z)
    {a : ProfileFamily r} (ha : IsDecreasingTable n a) (s : Finset (Fin κ)) (w : IntegralProjectivePoint) :
    FixedByFiniteCoordStabilizer (coneSum s fun k => nodeShellPoint S n a (fun ω => Z ω k) w) := by
  refine Invariant2.fixed_by_finite_coord_stabilizer ?_ hDataZ.1
  have key : ∀ l : List (Fin κ),
      Invariant2 Z ((l.map fun k => nodeShellPoint S n a (fun ω => Z ω k) w).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun g _ => action_zero g
    | cons k l ih =>
      exact ZeroEstimates.Cone.fixedByStabilizer_add (fixedByStabilizer_of_component k (nodeShellPoint_fixedByStabilizer S ha (ZetaTheory.GridApproximation.BinomialConeFamilies.nondegenerate_coord12 hDataZ k) w)) ih
  exact key s.toList

theorem windowSum_eq_add_erase {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {a : ProfileFamily r}
    (ha : IsDecreasingTable n a) (k : Fin κ) (w : IntegralProjectivePoint) :
    kappaWindowSum S n a Z w = nodeShellPoint S n a (fun ω => Z ω k) w ⊞₂
      coneSum (Finset.univ.erase k) fun k' => nodeShellPoint S n a (fun ω => Z ω k') w := by
  classical
  obtain ⟨ℒ, hFamilyProperty, hmem, -⟩ := ThreeNodeInterpolation.exists_flat_subcone_node_copies S hDataZ w
  unfold kappaWindowSum
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
  exact ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_insert hFamilyProperty (Finset.notMem_erase k _) fun i _ => hmem a ha i

end ZetaTheory.Filter.ValuationCompatibleWeights.WindowGramEstimates

namespace ZetaTheory.Filter.ValuationCompatibleWeights

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.WeightedSupport2 ZetaTheory.Filter ZetaTheory.Filter.TransportedFamily

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

theorem window_mass_sub_le_gram (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n)
    {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z)
    {f g : (ZMod p)[X]} {e : Fin 3 → ℕ} {t : IntegralProjectivePoint} (hCoeCutWeight : HasPrescribedRamificationAndValue p f g e t)
    {σ : ProfileFamily r} (hσ : IsDecreasingTable n σ) (hScaledAdmissible : isInterlaced p σ)
    (y y₀ : Fin 3 → ProfileFamily r) (hy : ∀ v, IsDecreasingTable n (y v)) (hYProperty4 : ∀ v, isModuliDominated p (y v))
    (hy₀ : ∀ v, IsDecreasingTable n (y₀ v)) (hAllValid : ∀ v, isModuliDominated p (y₀ v))
    (hEval13 : ∀ v, isGapBounded p (fun μ => ((e v : ℝ) * μ).toNNReal) (y v)) (hy0 : ∀ v, e v = 0 → y v = 0) :
    (κ : ℝ) * (∑ v, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ) - (pairDegree f g : ℝ) * rhoWeightedEnergy p n σ) ≤
      pairing2 (fibreInterp p (nodeLevels p) (fun x => kappaWindowSum S n (y (nodeIndex p x) + y₀ (nodeIndex p x)) Z (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0)))
        (kappaWindowSum S n σ Z t) := by
  classical
  obtain ⟨hfg, hδ, hfix, ht⟩ := hCoeCutWeight
  obtain ⟨z, hz⟩ : ∃ z, z = fibreInterp p (nodeLevels p)
      (fun x => kappaWindowSum S n (y (nodeIndex p x) + y₀ (nodeIndex p x)) Z (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0)) := ⟨_, rfl⟩
  rw [← hz]
  have hSumPointwise : ∀ v, IsDecreasingTable n (y v + y₀ v) := fun v => WindowGramEstimates.isAdmissible_add (hy v) (hy₀ v)
  have hSumSubLe : ∀ k : Fin κ, ∑ v, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ) - (pairDegree f g : ℝ) * rhoWeightedEnergy p n σ ≤
      pairing2 z (nodeShellPoint S n σ (fun ω => Z ω k) t) := by
    intro k
    have hZCoordNondegenerate : Uniform2 fun ω => Z ω k := ZetaTheory.GridApproximation.BinomialConeFamilies.nondegenerate_coord12 hDataZ k
    have key := interlaced_pullback_pairing_bound S hW hn hZCoordNondegenerate hσ hScaledAdmissible f g hfg hδ (nodeLevels p) (fun x => e (nodeIndex p x))
      (fun x hx hex => by
        have h := hfix (nodeIndex p x) hex
        rwa [ThreeNodeInterpolation.weight_level_set_aux_node_of_mem hx] at h)
      (fun x => y (nodeIndex p x)) (fun x => y₀ (nodeIndex p x)) (fun _ => hy _) (fun _ hx => hy0 _ hx)
      (fun _ => hy₀ _) (fun _ => hAllValid _) (fun x i l μ hμ _ => hEval13 (nodeIndex p x) i l μ hμ)
      (ThreeNodeInterpolation.liftProjectivePoint p) (ThreeNodeInterpolation.liftProjectivePoint p) ThreeNodeInterpolation.weightLevelSet_rowPoint ThreeNodeInterpolation.weightLevelSet_rowPoint
      (fun _ _ => hYProperty4 _)
      (fun x => coneSum (Finset.univ.erase k) fun k' =>
        nodeShellPoint S n (y (nodeIndex p x) + y₀ (nodeIndex p x)) (fun ω => Z ω k') (ThreeNodeInterpolation.liftProjectivePoint p x))
      (fun _ => WindowGramEstimates.fixedByFiniteCoordStabilizer_boxSum S hDataZ (hSumPointwise _) _ _) (some 0) t ht
    rw [ThreeNodeInterpolation.sum_aux_points_eq_sum_fin (fun v => tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ)] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [hz]
    apply projective_op_congr
    intro x hx
    have hnx : ThreeNodeInterpolation.liftProjectivePoint p x = nodeOfIndex2 (nodeIndex p x) := by
      unfold ThreeNodeInterpolation.liftProjectivePoint
      rw [if_pos hx]
    rw [hnx, WindowGramEstimates.windowSum_eq_add_erase S hDataZ (hSumPointwise _) k, nodeShellPoint_add S (hy _) (hy₀ _) hZCoordNondegenerate]
  calc (κ : ℝ) * (∑ v, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ) - (pairDegree f g : ℝ) * rhoWeightedEnergy p n σ)
      = ∑ _k : Fin κ, (∑ v, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ) - (pairDegree f g : ℝ) * rhoWeightedEnergy p n σ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin κ, pairing2 z (nodeShellPoint S n σ (fun ω => Z ω k) t) := Finset.sum_le_sum fun k _ => hSumSubLe k
    _ ≤ pairing2 z (kappaWindowSum S n σ Z t) := sum_inner_le_inner_finset_box_sum z Finset.univ fun k => nodeShellPoint S n σ (fun ω => Z ω k) t

end ZetaTheory.Filter.ValuationCompatibleWeights
