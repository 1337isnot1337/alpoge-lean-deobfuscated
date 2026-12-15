/- Reading edition
Defines κ-fold window sums, staircase and constant tables and binomial coordinate changes,
and proves superadditivity and monotonicity of Gram pairings for decreasing tables.
-/

module
public import P.Zeta.P.ProjectiveNodeLevels
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.I.IndexedPartitionElementLocality
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.TransportedFamily

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r κ : ℕ}


private theorem is_decreasing_profile_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (hb : ZeroEstimates.IsDecreasingProfile n b) :
    ZeroEstimates.IsDecreasingProfile n (a + b) := by
  obtain ⟨hARegular, ⟨A, hA⟩, hADistBound, hACondition⟩ := ha
  obtain ⟨hBRegular, ⟨B, hB⟩, hBDistBound, hBCondition⟩ := hb
  refine ⟨fun m => (hARegular m).add (hBRegular m), ⟨A + B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact add_le_add (hA m μ) (hB m μ)
  · exact add_le_add (hADistBound m μ) (hBDistBound m μ)
  · rw [Pi.add_apply, hACondition m hm, hBCondition m hm, add_zero]

private theorem is_decreasing_profile_zero (n : ℕ) : ZeroEstimates.IsDecreasingProfile n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem is_decreasing_profile_sum {n : ℕ} {ι : Type} (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, ZeroEstimates.IsDecreasingProfile n (a i)) : ZeroEstimates.IsDecreasingProfile n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using is_decreasing_profile_zero n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact is_decreasing_profile_add (ha j (Finset.mem_insert_self j s))
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi))

private theorem cone_value_zero_profile {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (G : SampleDomain → σ → ZMod (p ^ n))
    (hG : Uniform2 G) : ZeroEstimates.Cone.coneSum2 S n (0 : σ → ℕ → ℝ → ℝ≥0) G = 0 := by
  have h := ZeroEstimates.Cone.cone_sum_smul S (A := (0 : σ → ℕ → ℝ → ℝ≥0)) (fun _ => is_decreasing_profile_zero n) 0 hG
  rw [zero_smul, MetricCone.zero_smul'] at h
  exact h

private theorem sum_gram_cone_le_gram_cone_sum {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {ι : Type} (s : Finset ι)
    {A : ι → σ → ℕ → ℝ → ℝ≥0} (hA : ∀ i ∈ s, ∀ q, ZeroEstimates.IsDecreasingProfile n (A i q)) {G : SampleDomain → σ → ZMod (p ^ n)}
    (hG : Uniform2 G) (x : W.M.F) :
    ∑ i ∈ s, pairing2 x (ZeroEstimates.Cone.coneSum2 S n (A i) G) ≤ pairing2 x (ZeroEstimates.Cone.coneSum2 S n (∑ i ∈ s, A i) G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cone_value_zero_profile S G hG]
  | insert j s hj ih =>
    have hs : ∀ q, ZeroEstimates.IsDecreasingProfile n ((∑ i ∈ s, A i) q) := fun q => by
      rw [Finset.sum_apply q s A]
      exact is_decreasing_profile_sum s fun i hi => hA i (Finset.mem_insert_of_mem hi) q
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      ZeroEstimates.Cone.cone_add_eq_join S (hA j (Finset.mem_insert_self j s)) hs hG]
    have h1 := MetricCone.inner_box_left_of_compatible x (ZeroEstimates.Cone.coneSum2 S n (A j) G) (ZeroEstimates.Cone.coneSum2 S n (∑ i ∈ s, A i) G)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

open ZeroEstimates.Cone CompleteCATZeroSpace in
private theorem gram_cone_mono {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ q, ZeroEstimates.IsDecreasingProfile n (A q)) (hB : ∀ q, ZeroEstimates.IsDecreasingProfile n (B q))
    (hAB : ∀ q m, ∀ μ ∈ admissibleWindow p, A q m μ ≤ B q m μ) {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) {Γ : Type}
    {V : SampleDomain → Γ} (hV : Loc V) {Y : W.M.F} (hY : Invariant2 V Y) :
    pairing2 (coneSum2 S n A E) Y ≤ pairing2 (coneSum2 S n B E) Y := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ q, ∀ μ ∈ admissibleWindow p, B q 0 μ ≤ ρ := by
    choose c hc using fun q => (hB q).2.1
    exact ⟨∑ q, c q, fun q μ _ => (hc q 0 μ).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q))⟩
  have hu := cone_sum_equivariant_polar S hA
  have hy := cone_sum_equivariant_polar S hB
  have hle : Le (coneSum2 S n A) (coneSum2 S n B) := weighted_family_mono S hA hB hAB
  have hLeScaledPartition : Le (coneSum2 S n B) fun F => ρ • partitionValue W F := cone_sum_le_scaled_partition S hB hρ
  have hLeSelf : Le (coneSum2 S n B) (coneSum2 S n B) := weighted_family_mono S hB hB fun _ _ _ _ => le_rfl
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hPairDependsOn : DependsOn (pair2 E V) ((I₁ ∪ I₂ : Finset CoordSlot) : Set CoordSlot) :=
    Locality.pair_dependsOn_support hI₁ hI₂
  obtain ⟨C, J, hDisjoint, hC, hJSpec⟩ := exists_disjoint_uniform_copy (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have hCDependsOn : DependsOn C (J : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hJSpec
  have hIndepCEV : Indep C (pair2 E V) := indep_of_disjoint_supports hCDependsOn hPairDependsOn hDisjoint.symm
  have hCE : Indep C E :=
    hIndepCEV.mono (Locality.factors_through_self C) (Locality.fst_factors_through_pair E V)
  have hIndepCV : Indep C V :=
    hIndepCEV.mono (Locality.factors_through_self C) (Locality.snd_factors_through_pair E V)
  have hCENondeg : Uniform2 (pair2 C E) := nondegenerate_pair_iff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A', hADiffEq⟩ : ∃ A' : SampleDomain → σ → ZMod (p ^ n), A' = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : Uniform2 (pair2 A' C) := by
    have h := Uniform2.pair_add_function_of_snd hCENondeg.swap (fun c => -c)
    rw [hADiffEq]
    simpa only [sub_eq_add_neg] using h
  have hA' : Uniform2 A' := hAC.toPaired
  have hADiffIndepC : Indep A' C := hAC.linear_independent_of_cover
  have hEIndepC : Indep E C := hCE.symm
  have hCAddADiffEqE : (fun ω => C ω + A' ω) = E := by
    funext ω
    rw [hADiffEq]
    exact add_sub_cancel (C ω) (E ω)
  have hADiffAddIdCEqE : (fun ω => A' ω + id (C ω)) = E := by
    funext ω
    rw [hADiffEq]
    exact sub_add_cancel (E ω) (C ω)
  have hADiffInFixedPolar : InFixedPolar (coneSum2 S n B A') := hy.outputNode A' hA'
  have hADiffFixed : Invariant2 A' (coneSum2 S n B A') := hy.eqv.perm_apply_eq_of_fixes_torsion hA'
  have hEInFixedPolar : InFixedPolar (coneSum2 S n B E) := hy.outputNode E hE
  have hEFixed : Invariant2 E (coneSum2 S n B E) := hy.eqv.perm_apply_eq_of_fixes_torsion hE
  have hCInFixedPolar : InFixedPolar (coneSum2 S n A C) := hu.outputNode C hC
  have hfC : Invariant2 C (coneSum2 S n A C) := hu.eqv.perm_apply_eq_of_fixes_torsion hC
  have hSmulPartFixed : Invariant2 C (ρ • partitionValue W C) := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hC.1) ρ
  have h1 : pairing2 (coneSum2 S n A E) Y ≤ pairing2 (coneSum2 S n A E ⊞₂ coneSum2 S n B A') Y := by
    have hb := MetricCone.inner_box_left_of_compatible Y (coneSum2 S n A E) (coneSum2 S n B A')
    have hp := gram_nonneg_of_le_self hy hLeSelf hA' (hY.fixed_by_finite_coord_stabilizer ⟨I₂, hI₂⟩)
    rw [MetricCone.inner_comm Y (coneSum2 S n A E), MetricCone.inner_comm Y (coneSum2 S n B A'), MetricCone.inner_comm Y] at hb
    linarith
  have h2 : coneSum2 S n A E ⊞₂ coneSum2 S n B A' = coneSum2 S n A C ⊞₂ coneSum2 S n B A' := by
    have h := hle C A' hAC.swap
    rw [hCAddADiffEqE] at h
    exact h
  have h0 : pairing2 (ρ • partitionValue W C) Y = 0 :=
    gram_eq_zero_of_indep hIndepCV (InFixedPolar.smul (polar_partitionElement hC.1) ρ) hSmulPartFixed hY
  have h3 : pairing2 (coneSum2 S n A C ⊞₂ coneSum2 S n B A') Y ≤
      pairing2 ((coneSum2 S n A C ⊞₂ coneSum2 S n B A') ⊞₂ ρ • partitionValue W C) Y := by
    have hb := MetricCone.inner_box_left_of_compatible Y (coneSum2 S n A C ⊞₂ coneSum2 S n B A') (ρ • partitionValue W C)
    rw [MetricCone.inner_comm Y (coneSum2 S n A C ⊞₂ coneSum2 S n B A'), MetricCone.inner_comm Y (ρ • partitionValue W C),
      MetricCone.inner_comm Y] at hb
    linarith
  have e1 : (coneSum2 S n A C ⊞₂ coneSum2 S n B A') ⊞₂ ρ • partitionValue W C =
      coneSum2 S n A C ⊞₂ (coneSum2 S n B A' ⊞₂ ρ • partitionValue W C) := by
    rw [MetricCone.box_comm (coneSum2 S n A C) (coneSum2 S n B A'), ← (dist_box_and_assoc_of_indep hADiffIndepC hADiffInFixedPolar hADiffFixed hfC hSmulPartFixed).2]
    exact TowerApproximation.box_interchange_of_indep hADiffIndepC hADiffInFixedPolar hADiffFixed hfC hSmulPartFixed
  have e2 : coneSum2 S n B A' ⊞₂ ρ • partitionValue W C = coneSum2 S n B E ⊞₂ ρ • partitionValue W C := by
    have h := shift_eq_of_le_partition hy.eqv hLeScaledPartition hA' hADiffIndepC id
    rw [hADiffAddIdCEqE] at h
    exact h.symm
  have hAddReorder : coneSum2 S n A C ⊞₂ (coneSum2 S n B E ⊞₂ ρ • partitionValue W C) =
      coneSum2 S n B E ⊞₂ (coneSum2 S n A C ⊞₂ ρ • partitionValue W C) :=
    (TowerApproximation.box_interchange_of_indep hEIndepC hEInFixedPolar hEFixed hfC hSmulPartFixed).symm
  have hPartCEq : partitionValue W C = partitionValue W (restrictTo J) :=
    (SignedDigitExpansion.Is.top hJSpec).symm.trans
      (SignedDigitExpansion.Is.top ((Locality.copySupport_is_iff_ker_eq_agreeOn).2 (ker_restrict J)))
  have hX : InFixedPolar (coneSum2 S n A C ⊞₂ ρ • partitionValue W C) := by
    have hk := SupportedOn.eval_pairing_cancels (W := W) (hfC.supported_on_of_depends_on hCDependsOn)
    have hPartJProp : FinitelySupported (partitionValue W (restrictTo J)) :=
      ⟨J, (partitionElement_fixedByStabilizer (Locality.loc_restrict J)).supported_on_of_depends_on (Locality.restrict_dependsOn J)⟩
    have h := (polar_box_smul_opposites (partition_index_opposite J) ⟨polar_partitionElement (Locality.loc_restrict J), hPartJProp⟩
      ⟨SupportedStabilizerProjections.index_element_in_fixed_polar J, ⟨J, SupportedStabilizerProjections.supported_index_element J⟩⟩ hCInFixedPolar hk ρ).1
    rw [hPartCEq]
    exact h
  have hSumFixedByC : Invariant2 C (coneSum2 S n A C ⊞₂ ρ • partitionValue W C) := TowerApproximation.fixed_box hfC hSmulPartFixed
  have h5 : pairing2 (coneSum2 S n B E ⊞₂ (coneSum2 S n A C ⊞₂ ρ • partitionValue W C)) Y = pairing2 (coneSum2 S n B E) Y := by
    rw [MetricCone.box_comm]
    exact DigitPartitions.gram_box_indep hIndepCEV hX hSumFixedByC (hEFixed.mono (Locality.fst_factors_through_pair E V))
      (hY.mono (Locality.snd_factors_through_pair E V))
  rw [h2] at h1
  rw [e1, e2, hAddReorder, h5] at h3
  linarith

def kappaWindowSum (n : ℕ) (t : ProfileFamily r) (Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)) (u : IntegralProjectivePoint) : W.M.F :=
  coneSum Finset.univ fun k : Fin κ => nodeShellPoint S n t (fun ω => Z ω k) u

def staircaseTable (r : ℕ) (U : Set ℝ) : ProfileFamily r := fun i => ZeroEstimates.glue2 (r - (i : ℕ)) U

def constantTable (r : ℕ) (U : Set ℝ) : ProfileFamily r := fun _ => ZeroEstimates.glue2 r U


private def nodeMonomialProfile (u : IntegralProjectivePoint) (t : ProfileFamily r) : Fin κ × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  match u with
  | none => fun q => t (Fin.rev q.2)
  | some _ => fun q => t q.2

private def transformedCoords {n : ℕ} (u : IntegralProjectivePoint) (Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)) :
    SampleDomain → Fin κ × Fin (r + 1) → ZMod (p ^ n) :=
  match u with
  | none => fun ω q => Z ω q.1 q.2
  | some v => fun ω q => binomialMatrix (v : ZMod (p ^ n)) (Z ω q.1) q.2

private def binomialMatrixEquiv {R : Type} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun := binomialMatrix s
  invFun := binomialMatrix (-s)
  left_inv z := by
    simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, neg_add_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]
  right_inv z := by
    simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, add_neg_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]

private theorem nondegenerate_transformedCoords {n : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (u : IntegralProjectivePoint) :
    Uniform2 (transformedCoords u Z) := by
  cases u with
  | none =>
    exact Locality.nondegenerate_comp_equiv hDataZ (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  | some v =>
    have h := Locality.nondegenerate_comp_equiv hDataZ (Equiv.piCongrRight fun _ : Fin κ => binomialMatrixEquiv r (v : ZMod (p ^ n)))
    exact Locality.nondegenerate_comp_equiv h (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm

private theorem decreasing_transformedTable {n : ℕ} {t : ProfileFamily r} (ht : IsDecreasingTable n t) (u : IntegralProjectivePoint) (q : Fin κ × Fin (r + 1)) :
    ZeroEstimates.IsDecreasingProfile n (nodeMonomialProfile u t q) := by
  cases u <;> exact ht _

private theorem kappaWindowSum_eq_cone {n : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {t : ProfileFamily r}
    (ht : IsDecreasingTable n t) (u : IntegralProjectivePoint) :
    kappaWindowSum S n t Z u = ZeroEstimates.Cone.coneSum2 S n (nodeMonomialProfile u t) (transformedCoords u Z) := by
  classical
  obtain ⟨ℒ, hFamilyProperty, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun q ω => transformedCoords u Z ω q) (nondegenerate_transformedCoords hDataZ u)
  unfold ZeroEstimates.Cone.coneSum2
  rw [FlatSubcone.finsetBoxSum_prod hFamilyProperty fun q => hmem q _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (decreasing_transformedTable ht u q))]
  cases u <;> rfl

theorem is_decreasing_profile_glue {m n : ℕ} (hmn : m ≤ n) {U : Set ℝ} (hU : MeasurableSet U) :
    ZeroEstimates.IsDecreasingProfile n (ZeroEstimates.glue2 m U) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold ZeroEstimates.glue2
    split_ifs
    · exact measurable_one.indicator hU
    · exact measurable_const
  · unfold ZeroEstimates.glue2
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    · exact zero_le_one
  · unfold ZeroEstimates.glue2
    by_cases h : j + 1 < m
    · simp [h, show j < m by omega]
    · simp only [h, ↓reduceIte]
      positivity
  · unfold ZeroEstimates.glue2
    simp [show ¬ j < m by omega]

theorem glue_le_one (m : ℕ) (U : Set ℝ) (j : ℕ) (μ : ℝ) : ZeroEstimates.glue2 m U j μ ≤ 1 := by
  unfold ZeroEstimates.glue2
  split_ifs
  · by_cases hμ : μ ∈ U
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  · exact zero_le_one

theorem decreasingTable_sum {n : ℕ} {ι : Type} (s : Finset ι) {t : ι → ProfileFamily r} (ht : ∀ i ∈ s, IsDecreasingTable n (t i)) :
    IsDecreasingTable n (∑ i ∈ s, t i) := by
  intro i
  have h : (∑ j ∈ s, t j) i = ∑ j ∈ s, t j i := Finset.sum_apply i s t
  rw [h]
  exact is_decreasing_profile_sum s fun j hj => ht j hj i

theorem sum_gram_kappaSum_le {n : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {ι : Type}
    (s : Finset ι) {t : ι → ProfileFamily r} (ht : ∀ i ∈ s, IsDecreasingTable n (t i)) (u : IntegralProjectivePoint) (x : W.M.F) :
    ∑ i ∈ s, pairing2 x (kappaWindowSum S n (t i) Z u) ≤ pairing2 x (kappaWindowSum S n (∑ i ∈ s, t i) Z u) := by
  have hrows : nodeMonomialProfile u (∑ i ∈ s, t i) = ∑ i ∈ s, nodeMonomialProfile (κ := κ) u (t i) := by
    funext q
    cases u <;> simp [nodeMonomialProfile, Finset.sum_apply]
  calc ∑ i ∈ s, pairing2 x (kappaWindowSum S n (t i) Z u)
      = ∑ i ∈ s, pairing2 x (ZeroEstimates.Cone.coneSum2 S n (nodeMonomialProfile u (t i)) (transformedCoords u Z)) :=
        Finset.sum_congr rfl fun i hi => by rw [kappaWindowSum_eq_cone S hDataZ (ht i hi) u]
    _ ≤ pairing2 x (ZeroEstimates.Cone.coneSum2 S n (∑ i ∈ s, nodeMonomialProfile u (t i)) (transformedCoords u Z)) :=
        sum_gram_cone_le_gram_cone_sum S s (fun i hi q => decreasing_transformedTable (ht i hi) u q) (nondegenerate_transformedCoords hDataZ u) x
    _ = pairing2 x (kappaWindowSum S n (∑ i ∈ s, t i) Z u) := by
        rw [kappaWindowSum_eq_cone S hDataZ (decreasingTable_sum s ht) u, hrows]

theorem gram_kappaSum_mono {n : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {a b : ProfileFamily r}
    (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) (hab : ∀ i j, ∀ μ ∈ admissibleWindow p, a i j μ ≤ b i j μ) {Γ : Type} {V : SampleDomain → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : Invariant2 V Y) :
    pairing2 Y (kappaWindowSum S n a Z (some 0)) ≤ pairing2 Y (kappaWindowSum S n b Z (some 0)) := by
  rw [kappaWindowSum_eq_cone S hDataZ ha, kappaWindowSum_eq_cone S hDataZ hb, inner_comm Y, inner_comm Y]
  exact gram_cone_mono S (decreasing_transformedTable ha (some 0)) (decreasing_transformedTable hb (some 0)) (fun q m μ hμ => hab q.2 m μ hμ)
    (nondegenerate_transformedCoords hDataZ _) hV hY

theorem gram_kappaSum_le_uniform {n : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {t : ProfileFamily r}
    (ht : IsDecreasingTable n t) {η : ℕ → ℝ → ℝ≥0} (hη : ZeroEstimates.IsDecreasingProfile n η) (hle : ∀ i j μ, t i j μ ≤ η j μ) (u : IntegralProjectivePoint)
    {Γ : Type} {V : SampleDomain → Γ} (hV : Loc V) {Y : W.M.F} (hY : Invariant2 V Y) :
    pairing2 Y (kappaWindowSum S n t Z u) ≤ pairing2 Y (kappaWindowSum S n (fun _ => η) Z (some 0)) := by
  have hc : IsDecreasingTable n (fun _ : Fin (r + 1) => η) := fun _ => hη
  have hCoordNondeg : ∀ k, Uniform2 fun ω => Z ω k := fun k =>
    hDataZ.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have hEqAtSomeZero : kappaWindowSum S n (fun _ => η) Z u = kappaWindowSum S n (fun _ => η) Z (some 0) := by
    unfold kappaWindowSum
    congr 1
    funext k
    rw [nodeShellPoint_of_constant_rows S hc (fun _ => rfl) (hCoordNondeg k) u, nodeShellPoint_of_constant_rows S hc (fun _ => rfl) (hCoordNondeg k) (some 0)]
  rw [← hEqAtSomeZero, kappaWindowSum_eq_cone S hDataZ ht, kappaWindowSum_eq_cone S hDataZ hc, inner_comm Y, inner_comm Y]
  refine gram_cone_mono S (decreasing_transformedTable ht _) (decreasing_transformedTable hc _) (fun q m μ _ => ?_) (nondegenerate_transformedCoords hDataZ _) hV hY
  cases u <;> exact hle _ _ _

end ZetaTheory.Filter.TransportedFamily
