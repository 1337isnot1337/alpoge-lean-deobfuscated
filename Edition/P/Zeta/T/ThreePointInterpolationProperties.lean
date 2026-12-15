/- Reading edition
Combines nodewise stabilizer invariance, partition Gram formulas, and interpolation
identities to establish equivariance, an exact partition pairing, and approximate
domination by a scaled partition.
-/

module

public import P.Zeta.B.BoundedShiftInterpolationProfiles
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.Zeta.S.ShellPackageLowerBounds
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Zeta.P.PascalShiftMatrixAlgebra
import P.Zeta.T.TriangularChangeOfDigitCoordinates
import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
import P.PrimeCoordinates.F.FibreInterpolationOrthogonalPairs
import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones
import P.PrimeCoordinates.S.SupportFiberLimitReparametrization
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit
import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2.ThreePointInterpolation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.IsSaturated2

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem decreasing_profile_indicator (hf : AdmissibleBandProfile p n ϖ f) : ZeroEstimates.IsDecreasingProfile n (indicator2 f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold indicator2
    exact Measurable.ite (measurableSet_lt measurable_const hf.measurable) measurable_const measurable_const
  · unfold indicator2
    split_ifs <;> simp
  · unfold indicator2
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hf.le μ
    simp only [indicator2, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem is_decreasing_profile_smul9 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem scaled_indicator_table_apply {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • weightedIndicatorTable c f) i = (t * (c i : ℝ≥0)) • indicator2 f := by
  funext j μ
  simp [weightedIndicatorTable, nsmul_eq_mul, mul_assoc]

private theorem decreasing_rows_scaled_indicator (hf : AdmissibleBandProfile p n ϖ f) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    IsDecreasingTable n (t • weightedIndicatorTable c f) := fun i => by
  rw [scaled_indicator_table_apply]
  exact is_decreasing_profile_smul9 (decreasing_profile_indicator hf) _

private theorem smul_profile_zero_le_mul {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • weightedIndicatorTable c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [scaled_indicator_table_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold indicator2
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private theorem mass_smul (t : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    ZeroEstimates.Cone.mass2 p n (t • a) = t * ZeroEstimates.Cone.mass2 p n a := by
  unfold ZeroEstimates.Cone.mass2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold logIntegral ZeroEstimates.cut2
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ admissibleWindow p <;> simp [h]

private theorem mass_scaled_indicator_table {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    hCellDim p n (t • weightedIndicatorTable c f) = t * (∑ i, (c i : ℝ)) * ZeroEstimates.Cone.mass2 p n (indicator2 f) := by
  unfold hCellDim
  simp only [scaled_indicator_table_apply, mass_smul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem twice_sum_fin_reverse_eq (q : ℕ) : (∑ i : Fin (q + 1), ((q - (i : ℕ) : ℕ) : ℝ)) * 2 = q * (q + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((q - i : ℕ) : ℝ)) (q + 1)]
  have h₁ : ∑ i ∈ Finset.range (q + 1), (q - i : ℕ) = ∑ i ∈ Finset.range (q + 1), i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  have h₂ := Finset.sum_range_id_mul_two (q + 1)
  rw [Nat.add_sub_cancel] at h₂
  rw [← Nat.cast_sum, h₁]
  exact_mod_cast (h₂.trans (Nat.mul_comm _ _))

private def binomialMatrixEquiv {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := binomialMatrix s x
  invFun x := binomialMatrix (-s) x
  left_inv x := by simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, neg_add_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]
  right_inv x := by simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, add_neg_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]

private theorem gram_cone_partition_eq_sum_mass {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, ZeroEstimates.IsDecreasingProfile n (A α)) {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) :
    pairing2 (ZeroEstimates.Cone.coneSum2 S n A E) (partitionValue W E) = ∑ α, ZeroEstimates.Cone.mass2 p n (A α) := by
  classical
  have hCoordNondegenerate : ∀ α, Uniform2 fun ω => E ω α := fun α => ((nondegenerate_family_iff (E := fun α ω => E ω α)).1 hE).1 α
  have hCoordFactorsThroughE : ∀ α, determinedBy (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have hGramEqMass : ∀ α, pairing2 (partitionValue W E) (ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α) = ZeroEstimates.Cone.mass2 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := ZeroEstimates.Cone.exists_independent_refinement hE (hCoordNondegenerate α) (hCoordFactorsThroughE α)
    rw [partitionElement_eq_of_refines h₂ h₁]
    exact ZeroEstimates.Cone.gram_indep_pair_layered_sum_eq_mass S (hA α) (hCoordNondegenerate α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, Invariant2 E (ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α) :=
    fun α _ => ((ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (hA α)).eqv.perm_apply_eq_of_fixes_torsion (hCoordNondegenerate α)).mono (hCoordFactorsThroughE α)
  have h := (ZeroEstimates.Cone.foldr_add_fixed_and_gram_sum hE (fun α => ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α) _ hfix).2
  rw [inner_comm]
  show pairing2 _ (coneSum Finset.univ fun α => ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α) = _
  rw [coneSum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => hGramEqMass α

private theorem node_eval_fixed_by_stabilizer {q : ℕ} {a : ProfileFamily q} (ha : IsDecreasingTable n a) {Z : SampleDomain → Fin (q + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (u : IntegralProjectivePoint) : Invariant2 Z (nodeShellPoint S n a Z u) := by
  cases u with
  | none => exact ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S (fun i => ha _) hDataZ
  | some w =>
    exact (ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S ha (Rational2.nondegenerate_binomialMatrix_map hDataZ _)).mono fun ω ω' h => by simp only [h]

private theorem gram_node_eval_partition_eq_mass {q : ℕ} {a : ProfileFamily q} (ha : IsDecreasingTable n a) {Z : SampleDomain → Fin (q + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (u : IntegralProjectivePoint) : pairing2 (nodeShellPoint S n a Z u) (partitionValue W Z) = hCellDim p n a := by
  cases u with
  | none =>
    show pairing2 (ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) Z) (partitionValue W Z) = _
    rw [gram_cone_partition_eq_sum_mass S (A := a ∘ Fin.rev) (fun i => ha _) hDataZ, hCellDim]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  | some w =>
    show pairing2 (ZeroEstimates.Cone.coneSum2 S n a fun ω => binomialMatrix (w : ZMod (p ^ n)) (Z ω)) (partitionValue W Z) = _
    have hF : partitionValue W Z = partitionValue W fun ω => binomialMatrix (w : ZMod (p ^ n)) (Z ω) :=
      partitionElement_eq_of_refines (fun ω ω' h => (binomialMatrixEquiv (q := q) (w : ZMod (p ^ n))).injective h) fun ω ω' h => by simp only [h]
    rw [hF, gram_cone_partition_eq_sum_mass S ha (Rational2.nondegenerate_binomialMatrix_map hDataZ _), hCellDim]

private theorem gram_fibre_interp_partition {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (hDataZ : Uniform2 Z) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) (hz : ∀ v ∈ N, Invariant2 Z (z v)) (s : OnePoint (ZMod p)) :
    pairing2 (fibreInterp p N z s) (partitionValue W Z) = ∑ v ∈ N, pairing2 (z v) (partitionValue W Z) := by
  obtain ⟨B, hB⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hDataZ
  have hFiltrationCond : Filtration2.IsOpposite (partitionValue W Z) (B.neg2 W) := by
    rw [← hB.top]
    exact SignedDigitExpansion.of_equiv2 B
  have hFiltrationAtNodes : ∀ v ∈ N, Filtration2.CancelsOnSteps (partitionValue W Z) (B.neg2 W) (z v) := fun v hWitness => by
    rw [← hB.top]
    exact SignedDigitExpansion.cancelsOnSteps_of_on ((hz v hWitness).on (le_of_eq hB.symm))
  have hOrthogonalAtNodes : ∀ v ∈ N, Orthogonal2 (partitionValue W Z) (B.neg2 W) (z v) := fun v hWitness =>
    (Filtration2.IsOpposite.compatible_iff_params_ok hFiltrationCond).1 (hFiltrationAtNodes v hWitness)
  have hInterpOrthogonal : Orthogonal2 (partitionValue W Z) (B.neg2 W) (fibreInterp p N z s) := ProjectiveGram.orthogonal_fibre_interp N s hFiltrationCond hOrthogonalAtNodes
  have e₀ := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hFiltrationCond _).1 ((Filtration2.IsOpposite.compatible_iff_params_ok hFiltrationCond).2 hInterpOrthogonal)
  have e₁ : ∀ v ∈ N, pairing2 (z v) (partitionValue W Z) + pairing2 (z v) (B.neg2 W) = 0 := fun v hWitness =>
    (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hFiltrationCond _).1 (hFiltrationAtNodes v hWitness)
  have h₁ := ProjectiveGram.sum_gram_le_projective_op_gram N (z := z) s (partitionValue W Z)
  have h₂ := ProjectiveGram.sum_gram_le_projective_op_gram N (z := z) s (B.neg2 W)
  have hs : ∑ v ∈ N, pairing2 (z v) (B.neg2 W) = -∑ v ∈ N, pairing2 (z v) (partitionValue W Z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hWitness => by linarith [e₁ v hWitness]
  linarith

private theorem fibre_interp_box_indep_partition {Γ Δ : Type} [Fintype Δ] {T : SampleDomain → Δ} (hT : Uniform2 T) {X : SampleDomain → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, Invariant2 X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => y v ⊞₂ a v • partitionValue W T) s = fibreInterp p N y s ⊞₂ (∑ v ∈ N, a v) • partitionValue W T := by
  obtain ⟨B, hB, hoff⟩ := Uniform2.exists_representative_of_blocks hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (embed2 (K := PrimeFieldClosure p) p), Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) (y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) := by
    intro v hWitness
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
    rw [Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective w]
    exact SignedDigitExpansion.cancelsOnSteps_of_adapted ((hy w hw).agreeOff hoff)
  have h := support_fiber_add_smul p (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) (embed2 (K := PrimeFieldClosure p) p s) (SignedDigitExpansion.of_equiv2 B) hk
    (fun v => a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))
  have hsum : ∑ v ∈ N.map (embed2 (K := PrimeFieldClosure p) p), a (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective w]
  rw [hsum] at h
  exact h

private theorem node_eval_add_box_partition {q : ℕ} {a : ProfileFamily q} (ha : IsDecreasingTable n a) {ϱ : ℝ≥0} (hGammaLe10 : ∀ i, ∀ μ ∈ admissibleWindow p, a i 0 μ ≤ ϱ)
    {E E' : SampleDomain → Fin (q + 1) → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) (u : IntegralProjectivePoint) :
    nodeShellPoint S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • partitionValue W E' = nodeShellPoint S n a E u ⊞₂ ϱ • partitionValue W E' := by
  cases u with
  | none => exact ZeroEstimates.Cone.cone_sum_le_scaled_partition S (fun i => ha _) (fun i μ hμ => hGammaLe10 _ μ hμ) E E' hE
  | some w =>
    have hU : Uniform2 (pair2 (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω)) fun ω => binomialMatrix (w : ZMod (p ^ n)) (E' ω)) :=
      DigitPartitionGeometry.nondegenerate_pair_comp_balanced hE (uniform_fibers_equiv (binomialMatrixEquiv (q := q) (w : ZMod (p ^ n))))
        (uniform_fibers_equiv (binomialMatrixEquiv (q := q) (w : ZMod (p ^ n))))
    have hL := ZeroEstimates.Cone.cone_sum_le_scaled_partition S ha hGammaLe10 _ _ hU
    have hF : partitionValue W (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E' ω)) = partitionValue W E' :=
      partitionElement_eq_of_refines (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (binomialMatrixEquiv (q := q) (w : ZMod (p ^ n))).injective h
    have hMapAddEq : (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω) + binomialMatrix (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show ZeroEstimates.Cone.coneSum2 S n a (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • partitionValue W E' =
      ZeroEstimates.Cone.coneSum2 S n a (fun ω => binomialMatrix (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • partitionValue W E'
    rw [hMapAddEq, ← hF]
    exact hL

private theorem smul_node_eval_eq_rename {q : ℕ} {a : ProfileFamily q} (ha : IsDecreasingTable n a) (g : RenamingGroup) {E : SampleDomain → Fin (q + 1) → ZMod (p ^ n)}
    (hE : Uniform2 E) (u : IntegralProjectivePoint) : g • nodeShellPoint S n a E u = nodeShellPoint S n a (rename2 g E) u := by
  cases u with
  | none => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S (fun i => ha _)).eqv g E hE
  | some w => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).eqv g _ (Rational2.nondegenerate_binomialMatrix_map hE _)

private theorem three_nodes_pairwise_distinct : IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ IntegralProjectivePoint.weightLevelSet p (some (-2)) ∧
    IntegralProjectivePoint.weightLevelSet p (some (-1)) ≠ IntegralProjectivePoint.weightLevelSet p none ∧ IntegralProjectivePoint.weightLevelSet p (some (-2)) ≠ IntegralProjectivePoint.weightLevelSet p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sum_three_points2 {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ threePoints p, φ v = φ (IntegralProjectivePoint.weightLevelSet p (some (-1))) + φ (IntegralProjectivePoint.weightLevelSet p (some (-2))) + φ (IntegralProjectivePoint.weightLevelSet p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := three_nodes_pairwise_distinct (p := p)
  unfold threePoints
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem three_point_fun_at_nodes {q : ℕ} (t₁ t₂ t₃ : ProfileFamily q) (Z : SampleDomain → Fin (q + 1) → ZMod (p ^ n)) :
    threePointFun S n t₁ t₂ t₃ Z (IntegralProjectivePoint.weightLevelSet p (some (-1))) = nodeShellPoint S n t₁ Z (some (-1)) ∧
    threePointFun S n t₁ t₂ t₃ Z (IntegralProjectivePoint.weightLevelSet p (some (-2))) = nodeShellPoint S n t₂ Z (some (-2)) ∧
    threePointFun S n t₁ t₂ t₃ Z (IntegralProjectivePoint.weightLevelSet p none) = nodeShellPoint S n t₃ Z none := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := three_nodes_pairwise_distinct (p := p)
  refine ⟨?_, ?_, ?_⟩ <;> unfold threePointFun
  · simp [h₁₂, h₁₃]
  · simp [h₂₃]
  · simp

private theorem three_point_fun_fixed_by_stabilizer {q : ℕ} {t₁ t₂ t₃ : ProfileFamily q} (h₁ : IsDecreasingTable n t₁) (h₂ : IsDecreasingTable n t₂) (h₃ : IsDecreasingTable n t₃)
    {Z : SampleDomain → Fin (q + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (v : OnePoint (ZMod p)) :
    Invariant2 Z (threePointFun S n t₁ t₂ t₃ Z v) := by
  unfold threePointFun
  split_ifs
  · exact node_eval_fixed_by_stabilizer S h₃ hDataZ _
  · exact node_eval_fixed_by_stabilizer S h₂ hDataZ _
  · exact node_eval_fixed_by_stabilizer S h₁ hDataZ _

theorem gram_interp_partition_eq_mass (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AdmissibleBandProfile p n ϖ f)
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    pairing2 (normalizedThreePointFibreInterp S n ϖ r 0 f Z) (partitionValue W Z) = 5 * r * (r + 1) * ZeroEstimates.Cone.mass2 p n (indicator2 f) := by
  have hT₁ := decreasing_rows_scaled_indicator hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := decreasing_rows_scaled_indicator hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  unfold normalizedThreePointFibreInterp
  rw [inner_smul_left2, gram_fibre_interp_partition hDataZ _ _ (fun v _ => three_point_fun_fixed_by_stabilizer S hT₁ hT₁ hT₃ hDataZ v), sum_three_points2]
  obtain ⟨e₁, e₂, e₃⟩ := three_point_fun_at_nodes S (ϖ • weightedIndicatorTable (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • weightedIndicatorTable (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • weightedIndicatorTable (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) Z
  rw [e₁, e₂, e₃, gram_node_eval_partition_eq_mass S hT₁ hDataZ, gram_node_eval_partition_eq_mass S hT₁ hDataZ, gram_node_eval_partition_eq_mass S hT₃ hDataZ, mass_scaled_indicator_table, mass_scaled_indicator_table]
  have hs := twice_sum_fin_reverse_eq r
  have hinv : (ϖ : ℝ)⁻¹ * (ϖ : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hϖ.ne')
  simp only [NNReal.coe_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    ← Finset.mul_sum]
  linear_combination (5 * ZeroEstimates.Cone.mass2 p n (indicator2 f)) * hs +
    (10 * (∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ)) * ZeroEstimates.Cone.mass2 p n (indicator2 f)) * hinv

theorem three_point_interp_equivariant (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AdmissibleBandProfile p n ϖ f) :
    Eqv (normalizedThreePointFibreInterp S n ϖ m k f) := by
  intro g E hE
  have hT₁ := decreasing_rows_scaled_indicator hf (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := decreasing_rows_scaled_indicator hf (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold normalizedThreePointFibreInterp
  rw [smul_comm g ϖ⁻¹, smul_projective_op]
  refine congrArg (fun z => ϖ⁻¹ • fibreInterp p (threePoints p) z (IntegralProjectivePoint.weightLevelSet p (some 0))) (funext fun v => ?_)
  unfold threePointFun
  split_ifs
  · exact smul_node_eval_eq_rename S hT₃ g hE _
  · exact smul_node_eval_eq_rename S hT₁ g hE _
  · exact smul_node_eval_eq_rename S hT₁ g hE _

theorem interp_approx_le_ten_mul_partition (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AdmissibleBandProfile p n ϖ f) :
    ApproxLe 0 (normalizedThreePointFibreInterp S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • partitionValue W Z := by
  classical
  intro E E' hE
  have hT₁ := decreasing_rows_scaled_indicator hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := decreasing_rows_scaled_indicator hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ admissibleWindow p, (ϖ • weightedIndicatorTable (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((3 * r : ℕ) : ℝ≥0) := fun i μ _ => smul_profile_zero_le_mul _ _ (fun i => by omega) ϖ i μ
  have hScaledFamilyLe : ∀ i, ∀ μ ∈ admissibleWindow p, (ϖ • weightedIndicatorTable (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => smul_profile_zero_le_mul _ _ (fun i => by omega) ϖ i μ
  have hS : Uniform2 (pair2 (fun ω => E ω + E' ω) E') := DigitPartitionGeometry.nondegenerate_pair_add_left hE
  have hT : Uniform2 E' := Locality.nondegenerate_snd_of_pair hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (WeightedDigitApproximation.indep_of_nondegenerate_pair hS).symm
  have hi₀ : Indep E' E := (WeightedDigitApproximation.indep_of_nondegenerate_pair hE).symm
  have hu₁ : Uniform2 fun ω => E ω + E' ω := Locality.nondegenerate_fst_of_pair hS
  have hENondegenerate : Uniform2 E := Locality.nondegenerate_fst_of_pair hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := three_nodes_pairwise_distinct (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = IntegralProjectivePoint.weightLevelSet p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((3 * r : ℕ) : ℝ≥0)
  let L := threePointFun S n (ϖ • weightedIndicatorTable (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • weightedIndicatorTable (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • weightedIndicatorTable (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f)
  have hBoxTensorAddEq : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • partitionValue W E' = L E v ⊞₂ c v • partitionValue W E' := by
    intro v
    dsimp only [L, c]
    unfold threePointFun
    split_ifs
    · exact node_eval_add_box_partition S hT₃ hScaledFamilyLe hE _
    · exact node_eval_add_box_partition S hT₁ hb₁ hE _
    · exact node_eval_add_box_partition S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ threePoints p, c v = ϖ * ((10 * r : ℕ) : ℝ≥0) := by
    rw [sum_three_points2]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := fibre_interp_box_indep_partition hT hi₁ (threePoints p) (L fun ω => E ω + E' ω)
    (fun v _ => three_point_fun_fixed_by_stabilizer S hT₁ hT₁ hT₃ hu₁ v) c (IntegralProjectivePoint.weightLevelSet p (some 0))
  have k₀ := fibre_interp_box_indep_partition hT hi₀ (threePoints p) (L E) (fun v _ => three_point_fun_fixed_by_stabilizer S hT₁ hT₁ hT₃ hENondegenerate v) c
    (IntegralProjectivePoint.weightLevelSet p (some 0))
  rw [hsum] at k₁ k₀
  have key : fibreInterp p (threePoints p) (L fun ω => E ω + E' ω) (IntegralProjectivePoint.weightLevelSet p (some 0)) ⊞₂
      (ϖ * ((10 * r : ℕ) : ℝ≥0)) • partitionValue W E' =
      fibreInterp p (threePoints p) (L E) (IntegralProjectivePoint.weightLevelSet p (some 0)) ⊞₂ (ϖ * ((10 * r : ℕ) : ℝ≥0)) • partitionValue W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => fibreInterp p (threePoints p) z (IntegralProjectivePoint.weightLevelSet p (some 0))) (funext hBoxTensorAddEq)
  have hF : ((10 * r : ℕ) : ℝ≥0) • partitionValue W E' = ϖ⁻¹ • ((ϖ * ((10 * r : ℕ) : ℝ≥0)) • partitionValue W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • fibreInterp p (threePoints p) (L fun ω => E ω + E' ω) (IntegralProjectivePoint.weightLevelSet p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • partitionValue W E') (ϖ⁻¹ • fibreInterp p (threePoints p) (L E) (IntegralProjectivePoint.weightLevelSet p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • partitionValue W E') ≤ 0
  rw [hF, ← smul_box, ← smul_box, key, dist_self]

end ZetaTheory.IsSaturated2.ThreePointInterpolation
