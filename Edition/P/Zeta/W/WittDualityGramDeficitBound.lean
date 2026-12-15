/- Reading edition
Uses cone metric estimates and partition orthogonality to bound the squared norm of an
equivariant map minus its Gram pairing with a profile sum.
-/

module

public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Auxiliary.O.OrthogonalCoreCompatibleFamily
import P.Zeta.O.OrthogonalPartitionTranslations
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.T.TaggedLimitSymmetrySplitting
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2.UpperStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

private theorem norm_sq_eq_gram_self (x : X) : norm2 x ^ 2 = pairing2 x x := by
  unfold pairing2; rw [dist_self]; ring

private theorem gram_comm7 (x y : X) : pairing2 x y = pairing2 y x := by
  unfold pairing2; rw [dist_comm]; ring

private theorem dist_box_common_right_le (u v w : X) : dist (u ⊞₂ w) (v ⊞₂ w) ≤ dist u v := by
  have := dist_box_eq_of_compatible u w v w; rw [dist_self] at this; linarith

private theorem dist_box_common_left_le (u v w : X) : dist (w ⊞₂ u) (w ⊞₂ v) ≤ dist u v := by
  have := dist_box_eq_of_compatible w u w v; rw [dist_self] at this; linarith

private theorem norm_smul_sq (a : ℝ≥0) (x : X) : norm2 (a • x) ^ 2 = (a : ℝ) ^ 2 * norm2 x ^ 2 := by
  rw [norm_sq_eq_gram_self, norm_sq_eq_gram_self, inner_smul_smul]; ring

private theorem norm_smul_le2 (a : ℝ≥0) (x : X) : norm2 (a • x) ≤ a * norm2 x := by
  have h := norm_smul_sq a x
  have h1 := normOf_nonneg (a • x)
  have h2 : 0 ≤ (a : ℝ) * norm2 x := mul_nonneg a.2 (normOf_nonneg x)
  nlinarith [sq_nonneg (norm2 (a • x) - a * norm2 x), sq_nonneg (norm2 (a • x) + a * norm2 x)]

private theorem dist_le_norm_add_norm2 (x y : X) : dist x y ≤ norm2 x + norm2 y := by
  unfold norm2; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]

end Cone

section Setup3
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ : Type}

private theorem gram_box_partition_of_orthogonal {B : SignedDigitExpansion} {Z : SampleDomain → Γ} {α β : W.M.F} (hα : MetricCone.Orthogonal2 (partitionValue W Z) (B.neg2 W) α)
    (hβ : MetricCone.Orthogonal2 (partitionValue W Z) (B.neg2 W) β) (hαβ : MetricCone.Orthogonal2 (partitionValue W Z) (B.neg2 W) (α ⊞₂ β)) :
    pairing2 (α ⊞₂ β) (partitionValue W Z) = pairing2 α (partitionValue W Z) + pairing2 β (partitionValue W Z) := by
  have h1 := inner_box_left_of_compatible (partitionValue W Z) α β
  have h2 := inner_box_left_of_compatible (B.neg2 W) α β
  unfold MetricCone.Orthogonal2 at hα hβ hαβ
  rw [gram_comm7 (partitionValue W Z) α, gram_comm7 (partitionValue W Z) β, gram_comm7 (partitionValue W Z) (α ⊞₂ β)] at h1
  rw [gram_comm7 (B.neg2 W) α, gram_comm7 (B.neg2 W) β, gram_comm7 (B.neg2 W) (α ⊞₂ β)] at h2
  linarith

private theorem fixed_by_stabilizer_smul4 {Z : SampleDomain → Γ} {y : W.M.F} (hy : Invariant2 Z y) (t : ℝ≥0) : Invariant2 Z (t • y) :=
  fun g hg => by rw [smul_comm, hy g hg]

private theorem box_assoc_smul_partition {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (hB : B.Is Z) (hDataZ : Loc Z) {α β : W.M.F}
    (hα : MetricCone.Orthogonal2 (partitionValue W Z) (B.neg2 W) α) (hβ : MetricCone.Orthogonal2 (partitionValue W Z) (B.neg2 W) β) (t : ℝ≥0) :
    (α ⊞₂ β) ⊞₂ t • partitionValue W Z = α ⊞₂ (β ⊞₂ t • partitionValue W Z) := by
  set F := partitionValue W Z
  have hF : MetricCone.Orthogonal2 F (B.neg2 W) F := IsSaturated2.orthogonal_of_fixed_by_stabilizer hB (partitionElement_fixedByStabilizer hDataZ)
  have hαβ := IsSaturated2.orthogonal_box_add hB hDataZ hα hβ
  have hSatRel : MetricCone.Orthogonal2 F (B.neg2 W) (β ⊞₂ t • F) := IsSaturated2.orthogonal_box_add hB hDataZ hβ (IsSaturated2.orthogonal_of_fixed_by_stabilizer hB (fixed_by_stabilizer_smul4 (partitionElement_fixedByStabilizer hDataZ) t))
  have e1 := gram_box_partition_of_orthogonal hα hβ hαβ
  have hNormSqExpand : norm2 ((α ⊞₂ β) ⊞₂ t • F) ^ 2 = norm2 α ^ 2 + norm2 β ^ 2 + 2 * pairing2 α β + (t : ℝ) ^ 2 * norm2 F ^ 2 +
      2 * t * (pairing2 α F + pairing2 β F) := by
    rw [normOf_box_sq, normOf_box_sq, norm_smul_sq, inner_smul_right2, e1]; ring
  have nR : norm2 (α ⊞₂ (β ⊞₂ t • F)) ^ 2 = norm2 α ^ 2 + norm2 β ^ 2 + 2 * pairing2 α β + (t : ℝ) ^ 2 * norm2 F ^ 2 +
      2 * t * (pairing2 α F + pairing2 β F) := by
    rw [normOf_box_sq, normOf_box_sq, norm_smul_sq, inner_smul_right2, IsSaturated2.gram_box_smul_partition hB hDataZ hα hβ t]; ring
  have p1 : pairing2 ((α ⊞₂ β) ⊞₂ t • F) α = norm2 α ^ 2 + pairing2 α β + t * pairing2 α F := by
    rw [gram_comm7, IsSaturated2.gram_box_smul_partition hB hDataZ hα hαβ t, MetricCone2.gram_box_self_right]
  have p2 : pairing2 ((α ⊞₂ β) ⊞₂ t • F) (β ⊞₂ t • F) =
      norm2 β ^ 2 + pairing2 α β + t * (pairing2 α F + pairing2 β F) + t * (pairing2 β F + t * norm2 F ^ 2) := by
    have hGramAddBeta : pairing2 (α ⊞₂ β) β = norm2 β ^ 2 + pairing2 α β := by
      rw [gram_comm7, box_comm, MetricCone2.gram_box_self_right, gram_comm7 β α]
    rw [gram_comm7, IsSaturated2.gram_box_smul_partition hB hDataZ hSatRel hαβ t, gram_comm7 (β ⊞₂ t • F) (α ⊞₂ β), IsSaturated2.gram_box_smul_partition hB hDataZ hαβ hβ t,
      hGramAddBeta, e1, gram_comm7 (β ⊞₂ t • F) F, IsSaturated2.gram_box_smul_partition hB hDataZ hF hβ t, gram_comm7 F β, ← norm_sq_eq_gram_self F]
  exact MetricCone2.eq_box_of_norm_sq_le_and_gram_le (le_of_eq (by rw [hNormSqExpand, nR])) (le_of_eq (by rw [nR, p1, p2]; ring))

end Setup3

section Vars

private theorem nondegenerate_comp_of_inverse {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) (f : Γ → Δ) (g : Δ → Γ)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : Uniform2 fun ω => f (E ω) :=
  Locality.nondegenerate_comp_equiv h ⟨f, g, hgf, hfg⟩

end Vars

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem norm_from_zero_smul_renaming2 (g : RenamingGroup) (x : W.M.F) : norm2 (g • x) = norm2 x := by
  unfold norm2
  calc dist (g • x) 0 = dist (g • x) (g • (0 : W.M.F)) := by rw [action_zero]
    _ = dist x 0 := _root_.dist_smul g x 0

theorem gram_deficit_le_partition_gram_gap (hW : ZeroEstimates.StandardWindowConventions) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, ZeroEstimates.IsDecreasingProfile n (b α))
    {K : ℝ≥0} (hBoundK3 : ∀ α i, ∀ μ ∈ admissibleWindow p, b α i μ ≤ K) {h : (SampleDomain → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : ApproxLe δ (ZeroEstimates.Cone.coneSum2 S n b) h) (hl₂ : ApproxLe δ h fun E => K • partitionValue W E)
    (h₀ : ∀ E : SampleDomain → σ → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (h E)) ≤ δ)
    {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) :
    norm2 (h E) ^ 2 - pairing2 (ZeroEstimates.Cone.coneSum2 S n b E) (h E) ≤
      K * (pairing2 (h E) (partitionValue W E) - pairing2 (ZeroEstimates.Cone.coneSum2 S n b E) (partitionValue W E)) +
        9 * δ * (K * norm2 (partitionValue W E) + norm2 (h E) + norm2 (ZeroEstimates.Cone.coneSum2 S n b E) + δ) := by
  set q := ZeroEstimates.Cone.coneSum2 S n b
  have hq : EquivariantPolarFamily q := ZeroEstimates.Cone.cone_sum_equivariant_polar S hb
  obtain ⟨Z, -, -, hDataZ, -⟩ := exists_disjoint_uniform_copy ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) ∅
  set A : SampleDomain → σ → ZMod (p ^ n) := fun ω => (Z ω).1
  set X : SampleDomain → σ → ZMod (p ^ n) := fun ω => (Z ω).2
  set L : SampleDomain → σ → ZMod (p ^ n) := fun ω => A ω + X ω
  set A' : SampleDomain → σ → ZMod (p ^ n) := fun ω => -A ω with hAPrimeDef2
  have hNondegAX : Uniform2 (pair2 A X) := hDataZ
  have hNondegXA : Uniform2 (pair2 X A) :=
    nondegenerate_comp_of_inverse hNondegAX (fun c => (c.2, c.1)) (fun c => (c.2, c.1)) (fun _ => rfl) (fun _ => rfl)
  have hNondegLX : Uniform2 (pair2 L X) :=
    nondegenerate_comp_of_inverse hNondegAX (fun c => (c.1 + c.2, c.2)) (fun c => (c.1 - c.2, c.2)) (fun c => by simp) (fun c => by simp)
  have hNondegAPrimeL : Uniform2 (pair2 A' L) :=
    nondegenerate_comp_of_inverse hNondegAX (fun c => (-c.1, c.1 + c.2)) (fun c => (-c.1, c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have hNondegAL : Uniform2 (pair2 A L) :=
    nondegenerate_comp_of_inverse hNondegAX (fun c => (c.1, c.1 + c.2)) (fun c => (c.1, -c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have hNondegA : Uniform2 A := (nondegenerate_pair_iff.mp hNondegAX).1
  have hNondegX : Uniform2 X := (nondegenerate_pair_iff.mp hNondegAX).2.1
  have hNondegL : Uniform2 L := (nondegenerate_pair_iff.mp hNondegLX).1
  have hNondegAPrime : Uniform2 A' := (nondegenerate_pair_iff.mp hNondegAPrimeL).1
  have hIndepLX : Indep L X := (nondegenerate_pair_iff.mp hNondegLX).2.2
  have hIndepLAPrime : Indep L A' := (nondegenerate_pair_iff.mp hNondegAPrimeL).2.2.symm
  have hIndepAL : Indep A L := (nondegenerate_pair_iff.mp hNondegAL).2.2
  have hAPrimeDeterminedByA : determinedBy A' A := fun ω ω' e => by simp only [hAPrimeDef2, e]
  have hADeterminedByAPrime : determinedBy A A' := fun ω ω' e => by simpa [hAPrimeDef2] using e
  have hPartAEqAPrime : partitionValue W A = partitionValue W A' := partitionElement_eq_of_refines hADeterminedByAPrime hAPrimeDeterminedByA
  have hFixedQL : Invariant2 L (q L) := hq.eqv.perm_apply_eq_of_fixes_torsion hNondegL
  have hQLSpec : InFixedPolar (q L) := hq.outputNode L hNondegL
  have hFixedL : Invariant2 L (h L) := hh.perm_apply_eq_of_fixes_torsion hNondegL
  have hFixedX : Invariant2 X (h X) := hh.perm_apply_eq_of_fixes_torsion hNondegX
  have hFixedHAPrime : Invariant2 A' (h A') := hh.perm_apply_eq_of_fixes_torsion hNondegAPrime
  have hFixedSmulA : Invariant2 A' (K • partitionValue W A) := fixed_by_stabilizer_smul4 (hPartAEqAPrime ▸ partitionElement_fixedByStabilizer hNondegAPrime.1) K
  obtain ⟨gA, hgA⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq hE hNondegA
  obtain ⟨gL, hgL⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq hE hNondegL
  obtain ⟨gAPrime, hgAPrime⟩ := DigitPartitions.exists_renaming_of_fiberCount_eq hE hNondegAPrime
  have hqRename : ∀ (g : RenamingGroup) (E' : SampleDomain → σ → ZMod (p ^ n)), rename2 g E = E' → q E' = g • q E :=
    fun g E' e => by rw [← e]; exact (hq.eqv g E hE).symm
  have hhRename : ∀ (g : RenamingGroup) (E' : SampleDomain → σ → ZMod (p ^ n)), rename2 g E = E' → h E' = g • h E :=
    fun g E' e => by rw [← e]; exact (hh g E hE).symm
  have hPartRename : ∀ (g : RenamingGroup) (E' : SampleDomain → σ → ZMod (p ^ n)), rename2 g E = E' → partitionValue W E' = g • partitionValue W E :=
    fun g E' e => by rw [← e]; exact (smul_partitionElement g hE.1).symm
  set distE := dist (q E) (K • partitionValue W E) with hDStep
  have hD : dist (q A) (K • partitionValue W A) = distE := by
    rw [hqRename gA A hgA, hPartRename gA A hgA, ← smul_comm, _root_.dist_smul]
  obtain ⟨B₁, hB₁, hRepX⟩ := Uniform2.exists_representative_of_blocks hNondegL hIndepLX
  obtain ⟨B₂, hB₂, hRepAPrime⟩ := Uniform2.exists_representative_of_blocks hNondegL hIndepLAPrime
  obtain ⟨B₃, hBThree, hRepL⟩ := Uniform2.exists_representative_of_blocks hNondegA hIndepAL
  have hQLBlockOne := IsSaturated2.orthogonal_of_fixed_by_stabilizer hB₁ hFixedQL
  have hHXBlockOne := IsSaturated2.orthogonal_of_adapted hB₁ (Invariant2.agreeOff hFixedX hRepX)
  have hQLBlockTwo := IsSaturated2.orthogonal_of_fixed_by_stabilizer hB₂ hFixedQL
  have hSatAPrime := IsSaturated2.orthogonal_of_adapted hB₂ (Invariant2.agreeOff hFixedHAPrime hRepAPrime)
  have hHLBlockTwo := IsSaturated2.orthogonal_of_fixed_by_stabilizer hB₂ hFixedL
  have hSmulABlockTwo := IsSaturated2.orthogonal_of_adapted hB₂ (Invariant2.agreeOff hFixedSmulA hRepAPrime)
  have hGramQLHAPrime := IsSaturated2.orthogonal_box_add hB₂ hNondegL.1 hQLBlockTwo hSatAPrime
  have hGramHLSmulA := IsSaturated2.orthogonal_box_add hB₂ hNondegL.1 hHLBlockTwo hSmulABlockTwo
  have hQLBlockThree := IsSaturated2.orthogonal_of_adapted hBThree (Invariant2.agreeOff hFixedQL hRepL)
  have hHAPrimeBlockThree := IsSaturated2.orthogonal_of_fixed_by_stabilizer hBThree (hFixedHAPrime.mono hAPrimeDeterminedByA)
  have hHLBlockThree := IsSaturated2.orthogonal_of_adapted hBThree (Invariant2.agreeOff hFixedL hRepL)
  have hGramQLAPrime := IsSaturated2.orthogonal_box_add hBThree hNondegA.1 hQLBlockThree hHAPrimeBlockThree
  have a1 : (q L ⊞₂ h X) ⊞₂ K • partitionValue W L = q L ⊞₂ (h X ⊞₂ K • partitionValue W L) := box_assoc_smul_partition hB₁ hNondegL.1 hQLBlockOne hHXBlockOne K
  have a2 : (q L ⊞₂ h A') ⊞₂ K • partitionValue W L = q L ⊞₂ (h A' ⊞₂ K • partitionValue W L) := box_assoc_smul_partition hB₂ hNondegL.1 hQLBlockTwo hSatAPrime K
  have t1 : dist (h A' ⊞₂ K • partitionValue W L) (h X ⊞₂ K • partitionValue W L) ≤ δ := by
    have e : (fun ω => A' ω + L ω) = X := funext fun ω => neg_add_cancel_left _ _
    have := hl₂ A' L hNondegAPrimeL
    rw [e] at this
    rw [dist_comm]; exact this
  have t2 : dist (q L ⊞₂ h X) (q A ⊞₂ h X) ≤ δ := hl₁ A X hNondegAX
  have hDistHXL : dist (h X ⊞₂ K • partitionValue W A) (h L ⊞₂ K • partitionValue W A) ≤ δ := by
    have e : (fun ω => X ω + A ω) = L := funext fun ω => add_comm _ _
    have := hl₂ X A hNondegXA
    rw [e] at this
    rw [dist_comm]; exact this
  set x := q L ⊞₂ h A' with hx
  set x' := h L ⊞₂ K • partitionValue W A with hx'
  have hxx' : dist x x' ≤ distE + 3 * δ := by
    rw [← IsSaturated2.dist_box_smul_partition_eq hB₂ hNondegL.1 hGramQLHAPrime hGramHLSmulA K]
    have s1 : dist (x ⊞₂ K • partitionValue W L) ((q L ⊞₂ h X) ⊞₂ K • partitionValue W L) ≤ δ := by
      rw [hx, a2, a1]; exact (dist_box_common_left_le _ _ _).trans t1
    have s2 : dist ((q L ⊞₂ h X) ⊞₂ K • partitionValue W L) ((q A ⊞₂ h X) ⊞₂ K • partitionValue W L) ≤ δ :=
      (dist_box_common_right_le _ _ _).trans t2
    have hDistQALe : dist ((q A ⊞₂ h X) ⊞₂ K • partitionValue W L) ((K • partitionValue W A ⊞₂ h X) ⊞₂ K • partitionValue W L) ≤ distE :=
      (dist_box_common_right_le _ _ _).trans ((dist_box_common_right_le _ _ _).trans hD.le)
    have hDistXPrimeLe : dist ((K • partitionValue W A ⊞₂ h X) ⊞₂ K • partitionValue W L) (x' ⊞₂ K • partitionValue W L) ≤ δ := by
      rw [box_comm (K • partitionValue W A) (h X)]; exact (dist_box_common_right_le _ _ _).trans hDistHXL
    linarith [dist_triangle4 (x ⊞₂ K • partitionValue W L) ((q L ⊞₂ h X) ⊞₂ K • partitionValue W L)
      ((q A ⊞₂ h X) ⊞₂ K • partitionValue W L) ((K • partitionValue W A ⊞₂ h X) ⊞₂ K • partitionValue W L),
      dist_triangle (x ⊞₂ K • partitionValue W L) ((K • partitionValue W A ⊞₂ h X) ⊞₂ K • partitionValue W L) (x' ⊞₂ K • partitionValue W L)]
  have hNormSqX : norm2 x ^ 2 = norm2 (q E) ^ 2 + norm2 (h E) ^ 2 := by
    have := (DigitPartitionGeometry.gram_and_box_add_smul_of_indep hIndepLAPrime hQLSpec hFixedQL hFixedHAPrime hFixedHAPrime 1 1).1
    rw [one_smul] at this
    rw [norm_sq_eq_gram_self, this, ← norm_sq_eq_gram_self (h A'), hqRename gL L hgL, hhRename gAPrime A' hgAPrime, norm_from_zero_smul_renaming2, norm_from_zero_smul_renaming2]; push_cast; ring
  have hNormSqXPrime : norm2 x' ^ 2 = norm2 (h E) ^ 2 + (K : ℝ) ^ 2 * norm2 (partitionValue W E) ^ 2 := by
    have z : pairing2 (h L) (partitionValue W A) = 0 := (gram_pair_of_indep_fixed hIndepAL.symm hFixedL).2
    rw [hx', normOf_box_sq, norm_smul_sq, inner_smul_right2, z, hhRename gL L hgL, hPartRename gA A hgA, norm_from_zero_smul_renaming2, norm_from_zero_smul_renaming2]; ring
  have hGramXPart : pairing2 x (partitionValue W A) = pairing2 (h E) (partitionValue W E) := by
    rw [hx, DigitPartitionGeometry.gram_box_of_indep hIndepLAPrime hQLSpec hFixedQL hFixedHAPrime (hPartAEqAPrime ▸ partitionElement_fixedByStabilizer hNondegAPrime.1), hhRename gAPrime A' hgAPrime, hPartAEqAPrime,
      hPartRename gAPrime A' hgAPrime, inner_smul_smul2]
  have hGramExpand2 : pairing2 x x' = pairing2 x (h L) + K * pairing2 (h E) (partitionValue W E) := by
    rw [hx', IsSaturated2.gram_box_smul_partition hBThree hNondegA.1 hGramQLAPrime hHLBlockThree K, hGramXPart]
  have pr : pairing2 x (h L) ≤ pairing2 (stabilizerProj L x) (h L) :=
    (subcone_projection_estimates (stabilizer_fixed_closed_subcone (X := W.M.F) L).1 (stabilizer_fixed_closed_subcone L).2 x).2.2.1 (h L) hFixedL
  have hDecompLX : stabilizerProj L x = q L ⊞₂ fixedProj (h A') := by
    rw [stabilizer_proj_eq_of_mutual_dep (Z' := pair2 L (fun _ : SampleDomain => ())) (Locality.fst_factors_through_pair L _)
      (fun ω ω' e => by show (L ω, ()) = (L ω', ()); rw [e]),
      hx, pair_proj_box_of_indep hIndepLAPrime (fun _ _ _ => rfl) hQLSpec hFixedQL hFixedHAPrime, stabilizer_proj_const]
  have hp0 : norm2 (fixedProj (h A')) ≤ δ := h₀ A' hNondegAPrime
  have hGramUpper3 : pairing2 x (h L) ≤ pairing2 (q E) (h E) + δ * norm2 (h E) := by
    have s := inner_sub_le_norm_mul_dist (h L) (q L ⊞₂ fixedProj (h A')) (q L)
    rw [dist_comm, dist_self_box] at s
    rw [hDecompLX] at pr
    have e1 : pairing2 (q L) (h L) = pairing2 (q E) (h E) := by
      rw [hqRename gL L hgL, hhRename gL L hgL, inner_smul_smul2]
    have e2 : norm2 (h L) = norm2 (h E) := by rw [hhRename gL L hgL, norm_from_zero_smul_renaming2]
    rw [gram_comm7 (h L), gram_comm7 (h L), e1, e2] at s
    nlinarith [normOf_nonneg (h E)]
  have hDistESq : distE ^ 2 = norm2 (q E) ^ 2 + (K : ℝ) ^ 2 * norm2 (partitionValue W E) ^ 2 - 2 * (K * pairing2 (q E) (partitionValue W E)) := by
    rw [hDStep, dist_sq_eq_norm_sq_sub_inner, norm_smul_sq, inner_smul_right2]
  have hDistELe : distE ≤ norm2 (q E) + K * norm2 (partitionValue W E) :=
    (dist_le_norm_add_norm2 _ _).trans (by linarith [norm_smul_le2 K (partitionValue W E)])
  have hD0 : 0 ≤ distE := dist_nonneg
  have hDistXXPrimeSq : dist x x' ^ 2 = norm2 x ^ 2 + norm2 x' ^ 2 - 2 * pairing2 x x' := dist_sq_eq_norm_sq_sub_inner x x'
  have hsq : dist x x' ^ 2 ≤ (distE + 3 * δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hxx' 2
  have h1 := normOf_nonneg (q E)
  have h2 := normOf_nonneg (h E)
  have h3 := normOf_nonneg (partitionValue W E)
  have hK : (0 : ℝ) ≤ K := K.2
  have hDeltaDistELe : δ * distE ≤ δ * (norm2 (q E) + K * norm2 (partitionValue W E)) := mul_le_mul_of_nonneg_left hDistELe hδ
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end ZetaTheory.IsSaturated2.UpperStep
