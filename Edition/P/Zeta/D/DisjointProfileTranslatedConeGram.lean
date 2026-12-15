/- Reading edition
Decomposes sums of disjoint profiles and proves nonpositive Gram pairings with the
translating partition for layered digit sums and reduced cones under independence
assumptions.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.B.BaseSubtractionInvariance
public import P.Zeta.B.BlockSumGram
public import P.ZeroEstimates.M.ModularSplitIndependenceAndGramZero
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
public import P.PrimeCoordinates.U.UniqueFiltrationFramesByLineExtension
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.TranslatedConeGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2
open ZetaTheory.RealizationSystem.BaseSubtractionInvariance ZetaTheory.RealizationSystem.BlockSumGram

section Scheme2

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

theorem insert_insert_disjoint_union {κ : Type} [DecidableEq κ] {k : κ} {B : Finset κ} (hkNotMem4 : k ∉ B) (i : κ) :
    insert i (insert k B) = insert i B ∪ (if i = k then ∅ else {k}) ∧
      Disjoint (insert i B) (if i = k then ∅ else {k}) := by
  by_cases h : i = k
  · subst h
    simp
  · rw [if_neg h]
    refine ⟨?_, Finset.disjoint_singleton_right.2 ?_⟩
    · ext l
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    · simp [hkNotMem4, Ne.symm h]

include S in
theorem step_decomposition [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i))
    (hUniformExists : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → SampleDomain → ZMod (p ^ n)} (hE : ∀ τ, Uniform2 (E τ)) {X : SampleDomain → κ × T → ZMod (p ^ n)} (hX : Uniform2 X)
    (k : κ) (B : Finset κ) (hkNotMem4 : k ∉ B) :
    ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 (insert k B)) α.2) X =
      ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 B) α.2) X ⊞₂
        ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (if α.1 = k then ∅ else {k}) α.2) (eventual_base_mem k X) := by
  have hs : ∀ (C : κ × T → Finset κ) α, IsDecreasingProfile n (intStep a (C α) α.2) := fun C α => is_decreasing_profile_int_step a ha _ _
  have hMono := subtractBase_preserves_cone S k hX (A := fun α => intStep a {k} α.2) (fun α => is_decreasing_profile_int_step a ha _ _) fun _ _ _ _ _ => le_rfl
  have hU : Uniform2 (eventual_base_mem k X) := hMono.1
  set U := ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 B) α.2) X with hPairwiseDisjoint2
  set flagWeightsSatisfy := ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (if α.1 = k then ∅ else {k}) α.2) (eventual_base_mem k X) with hGramComm
  set singleStepCone := ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (if α.1 = k then ∅ else {k}) α.2) X with hGramExpand
  set x := ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 (insert k B)) α.2) X with hxd
  have hx : x = U ⊞₂ singleStepCone := by
    rw [hxd, hPairwiseDisjoint2, hGramExpand, ← ZeroEstimates.Cone.cone_add_eq_join S (fun α => is_decreasing_profile_int_step a ha _ _) (fun α => is_decreasing_profile_int_step a ha _ _) hX]
    congr 1
    funext α
    simp only [Pi.add_apply]
    rw [(insert_insert_disjoint_union hkNotMem4 α.1).1, intStep_union a (insert_insert_disjoint_union hkNotMem4 α.1).2]
  have hGramZero8 : pairing2 U singleStepCone = 0 := by
    rw [hPairwiseDisjoint2, hGramExpand, gram_cone_intStep S a ha hUniformExists hE hX]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.disjoint_iff_inter_eq_empty.1 (insert_insert_disjoint_union hkNotMem4 α.1).2, Finset.sum_empty]
  have hQ : pairing2 singleStepCone singleStepCone = pairing2 flagWeightsSatisfy flagWeightsSatisfy := by
    rw [hGramExpand, hGramComm, gram_cone_intStep S a ha hUniformExists hE hX, gram_cone_intStep S a ha hUniformExists hE hU]
  have hGramNonpos : pairing2 U flagWeightsSatisfy ≤ 0 := by
    have hVs : ∀ i, insert i B ⊆ (if i = k then Finset.univ else Finset.univ.erase k) := by
      intro i
      by_cases h : i = k
      · rw [if_pos h]
        exact Finset.subset_univ _
      · rw [if_neg h]
        intro l hl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_insert.1 hl with h' | h'
        · exact h h'.symm
        · exact hkNotMem4 h'
    have hEraseStepConeEq : ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) X =
        U ⊞₂ ZeroEstimates.Cone.coneSum2 S n
          (fun α => intStep a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X := by
      rw [hPairwiseDisjoint2, ← ZeroEstimates.Cone.cone_add_eq_join S (fun α => is_decreasing_profile_int_step a ha _ _) (fun α => is_decreasing_profile_int_step a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← intStep_union a Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hVs α.1)]
    have hBlock := (subtractBase_preserves_cone S k hX
      (A := fun α => intStep a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (fun α => is_decreasing_profile_int_step a ha _ _)
      fun i τ m μ _ => intStep_mono2 a (by rw [if_pos rfl]; exact Finset.subset_univ _) τ m μ).2
    have h0 : pairing2 flagWeightsSatisfy (ZeroEstimates.Cone.coneSum2 S n
        (fun α => intStep a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (eventual_base_mem k X)) = 0 := by
      rw [hGramComm, gram_cone_intStep S a ha hUniformExists hE hU]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases h : α.1 = k
      · rw [if_pos h, if_pos h, Finset.empty_inter, Finset.sum_empty]
      · rw [if_neg h, if_neg h, Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), Finset.sum_empty]
    have hR : 0 ≤ pairing2 flagWeightsSatisfy (ZeroEstimates.Cone.coneSum2 S n
        (fun α => intStep a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X) :=
      gram_cone_nonneg S (fun α => is_decreasing_profile_int_step a ha _ _) (fun α => is_decreasing_profile_int_step a ha _ _) hU hX
    have hMeasurable2 := MetricCone.inner_box_left_of_compatible flagWeightsSatisfy U (ZeroEstimates.Cone.coneSum2 S n
      (fun α => intStep a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X)
    rw [← hEraseStepConeEq, ← hBlock, h0] at hMeasurable2
    rw [inner_comm]
    linarith
  have hGramLe4 : pairing2 flagWeightsSatisfy flagWeightsSatisfy ≤ pairing2 x flagWeightsSatisfy := by
    have hsplit : x = ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a {k} α.2) X ⊞₂
        ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a ((insert α.1 (insert k B)).erase k) α.2) X := by
      rw [hxd, ← ZeroEstimates.Cone.cone_add_eq_join S (fun α => is_decreasing_profile_int_step a ha _ _) (fun α => is_decreasing_profile_int_step a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← intStep_union a (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), ← Finset.insert_eq,
        Finset.insert_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self k B))]
    have h1 : pairing2 flagWeightsSatisfy (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a {k} α.2) (eventual_base_mem k X)) = pairing2 flagWeightsSatisfy flagWeightsSatisfy := by
      rw [hGramComm, gram_cone_intStep S a ha hUniformExists hE hU, gram_cone_intStep S a ha hUniformExists hE hU]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α.1 = k <;> simp [h]
    have hR : 0 ≤ pairing2 flagWeightsSatisfy (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a ((insert α.1 (insert k B)).erase k) α.2) X) :=
      gram_cone_nonneg S (fun α => is_decreasing_profile_int_step a ha _ _) (fun α => is_decreasing_profile_int_step a ha _ _) hU hX
    have hMeasurable2 := MetricCone.inner_box_left_of_compatible flagWeightsSatisfy (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a {k} α.2) X)
      (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a ((insert α.1 (insert k B)).erase k) α.2) X)
    rw [← hsplit, ← hMono.2, h1] at hMeasurable2
    rw [inner_comm x flagWeightsSatisfy]
    linarith
  have hnx : norm2 x ^ 2 = norm2 U ^ 2 + pairing2 flagWeightsSatisfy flagWeightsSatisfy := by
    rw [hx, MetricCone.normOf_box_sq, hGramZero8, ← inner_self singleStepCone, hQ]
    ring
  have hxU : pairing2 x U = norm2 U ^ 2 := by
    rw [hx, inner_comm, Top.gram_self_box, hGramZero8, add_zero]
  have hy : norm2 (U ⊞₂ flagWeightsSatisfy) ^ 2 = norm2 U ^ 2 + pairing2 flagWeightsSatisfy flagWeightsSatisfy + 2 * pairing2 U flagWeightsSatisfy := by
    rw [MetricCone.normOf_box_sq, ← inner_self flagWeightsSatisfy]
  have hxy := MetricCone.inner_box_left_of_compatible x U flagWeightsSatisfy
  apply Top.eq_of_norm_sq_le_gram2
  · linarith
  · linarith

include S in
theorem gram_translated_digit_sum_nonpos [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i))
    (hUniformExists : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hDataZ : Uniform2 Z) (E' : Unit × T → SampleDomain → ZMod (p ^ n)) (hRenamed : Uniform2 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (hIndexJ : Uniform2 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o))) :
    pairing2 (coneSum Finset.univ fun i => layeredDigitSum S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (partitionValue W Z) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [show (Finset.univ : Finset (κ × T)) = ∅ from Finset.univ_eq_empty]
    simp [coneSum]
  set X : SampleDomain → κ × T → ZMod (p ^ n) := fun o i => E' ((), i.2) o + g i (Z o) with hdStep
  have hEPrimeCoordNondeg : ∀ τ : T, Uniform2 (E' ((), τ)) := fun τ => ((nondegenerate_family_iff (E := E')).1 hRenamed).1 ((), τ)
  have hPartitionFixed : Invariant2 Z (partitionValue W Z) := partitionElement_fixedByStabilizer hDataZ.1
  have hdiff : ∀ k (α : κ × T), α.1 ≠ k → ∀ ω, eventual_base_mem k X ω α = g α (Z ω) - g (k, α.2) (Z ω) := by
    intro k α h ω
    simp only [eventual_base_mem, if_neg h, hdStep]
    ring
  have hDiffDetermined : ∀ k (α : κ × T), α.1 ≠ k → determinedBy (fun ω => eventual_base_mem k X ω α) Z := by
    intro k α h ω ω' e
    simp only [hdiff k α h, e]
  have hNondeg12 : ∀ k, Uniform2 (eventual_base_mem k X) := fun k =>
    (subtractBase_preserves_cone S k hIndexJ (A := fun α => intStep a {k} α.2) (fun α => is_decreasing_profile_int_step a ha _ _)
      fun _ _ _ _ _ => le_rfl).1
  have hEmptyStepZero : ∀ k (α : κ × T), layeredDigitSum S n (intStep a ∅ α.2) (fun ω => eventual_base_mem k X ω α) = 0 := by
    intro k α
    rw [show intStep a (∅ : Finset κ) α.2 = 0 by simp [intStep], ZeroEstimates.Cone.layered_digit_sum_zero S (nondegenerate_coord_family (hNondeg12 k) α)]
  have hind : ∀ B : Finset κ, pairing2 (partitionValue W Z) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 ∅) α.2) X) +
      ∑ k ∈ B, pairing2 (partitionValue W Z) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (if α.1 = k then ∅ else {k}) α.2) (eventual_base_mem k X)) ≤
        pairing2 (partitionValue W Z) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 B) α.2) X) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert k B hk ih =>
      rw [Finset.sum_insert hk, step_decomposition S a ha hUniformExists hEPrimeCoordNondeg hIndexJ k B hk]
      have h1 := MetricCone.inner_box_left_of_compatible (partitionValue W Z) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 B) α.2) X)
        (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (if α.1 = k then ∅ else {k}) α.2) (eventual_base_mem k X))
      linarith
  have hOffDiagSumLe : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else ZeroEstimates.Cone.mass2 p n (a (k, α.2))) ≤
      pairing2 (partitionValue W Z) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (if α.1 = k then ∅ else {k}) α.2) (eventual_base_mem k X)) := by
    intro k
    have hb := AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum (partitionValue W Z) (Finset.univ : Finset (κ × T))
      fun α => layeredDigitSum S n (intStep a (if α.1 = k then ∅ else {k}) α.2) fun ω => eventual_base_mem k X ω α
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k
    · rw [if_pos h, if_pos h, hEmptyStepZero, inner_zero_right2]
    · rw [if_neg h, if_neg h, show intStep a {k} α.2 = a (k, α.2) by simp [intStep]]
      exact (gram_partition_digitSum S hDataZ (ha _) (nondegenerate_coord_family (hNondeg12 k) α) (hDiffDetermined k α h)).symm
  have htop : pairing2 (partitionValue W Z) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 Finset.univ) α.2) X) =
      ∑ α : κ × T, (if α.1 = k₀ then 0 else ZeroEstimates.Cone.mass2 p n (intStep a Finset.univ α.2)) := by
    have e1 : (fun α : κ × T => intStep a (insert α.1 Finset.univ) α.2) = fun α => intStep a Finset.univ α.2 := by
      funext α
      rw [Finset.insert_eq_of_mem (Finset.mem_univ _)]
    have e2 := (subtractBase_preserves_cone S k₀ hIndexJ (A := fun α => intStep a Finset.univ α.2) (fun α => is_decreasing_profile_int_step a ha _ _)
      fun _ _ _ _ _ => le_rfl).2
    have hUnivStepEq : (fun α : κ × T => intStep a Finset.univ α.2) =
        (fun α => intStep a (if α.1 = k₀ then Finset.univ else ∅) α.2) +
          fun α => intStep a (if α.1 = k₀ then ∅ else Finset.univ) α.2 := by
      funext α
      simp only [Pi.add_apply]
      by_cases h : α.1 = k₀ <;> simp [h, intStep]
    rw [e1, ← e2, hUnivStepEq, ZeroEstimates.Cone.cone_add_eq_join S (fun α => is_decreasing_profile_int_step a ha _ _) (fun α => is_decreasing_profile_int_step a ha _ _) (hNondeg12 k₀)]
    set shiftedE : SampleDomain → Unit × T → ZMod (p ^ n) := fun ω q => E' q ω + g (k₀, q.2) (Z ω) with hEqDef2
    have hShiftedNondegIndep : Uniform2 shiftedE ∧ Indep shiftedE Z :=
      Indep.shearMatrix hRenamed hi fun d => Equiv.addRight fun q : Unit × T => g (k₀, q.2) d
    have hfx : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        Invariant2 shiftedE (layeredDigitSum S n (intStep a (if α.1 = k₀ then Finset.univ else ∅) α.2) fun ω => eventual_base_mem k₀ X ω α) := by
      rintro ⟨i, τ⟩ -
      by_cases h : i = k₀
      · subst h
        rw [if_pos rfl]
        refine Invariant2.mono ((ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (is_decreasing_profile_int_step a ha _ _)).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_coord_family (hNondeg12 i) (i, τ))) ?_
        intro ω ω' e
        have e' := congrFun e ((), τ)
        simp only [hEqDef2] at e'
        simp only [eventual_base_mem, if_pos rfl, hdStep]
        exact e'
      · rw [if_neg h]
        have hz := hEmptyStepZero k₀ (i, τ)
        rw [hz]
        exact fun g _ => action_zero g
    have hfy : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        Invariant2 Z (layeredDigitSum S n (intStep a (if α.1 = k₀ then ∅ else Finset.univ) α.2) fun ω => eventual_base_mem k₀ X ω α) := by
      intro α _
      by_cases h : α.1 = k₀
      · rw [if_pos h, hEmptyStepZero]
        exact fun g _ => action_zero g
      · rw [if_neg h]
        exact Invariant2.mono ((ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (is_decreasing_profile_int_step a ha _ _)).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_coord_family (hNondeg12 k₀) α)) (hDiffDetermined k₀ α h)
    have hx := ZeroEstimates.Cone.foldr_add_fixed_and_gram_sum hShiftedNondegIndep.1 _ _ hfx
    have hy := ZeroEstimates.Cone.foldr_add_fixed_and_gram_sum hDataZ _ _ hfy
    have hN := (ZeroEstimates.Cone.cone_sum_equivariant_polar S (fun α => is_decreasing_profile_int_step a ha (if α.1 = k₀ then Finset.univ else ∅) α.2)).outputNode _
      (hNondeg12 k₀)
    simp only [ZeroEstimates.Cone.coneSum2, coneSum] at hN ⊢
    rw [inner_comm, DigitPartitionGeometry.gram_box_of_indep hShiftedNondegIndep.2 hN hx.1 hy.1 hPartitionFixed, inner_comm]
    refine hy.2.trans ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k₀
    · rw [if_pos h, if_pos h, hEmptyStepZero, inner_zero_right2]
    · rw [if_neg h, if_neg h]
      exact gram_partition_digitSum S hDataZ (is_decreasing_profile_int_step a ha _ _) (nondegenerate_coord_family (hNondeg12 k₀) α) (hDiffDetermined k₀ α h)
  set M : T → ℝ := fun τ => ∑ l, ZeroEstimates.Cone.mass2 p n (a (l, τ)) with hMAux4
  have hInsertUnivConeEq : pairing2 (partitionValue W Z) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 Finset.univ) α.2) X) =
      (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ := by
    have hm : ∀ τ, ZeroEstimates.Cone.mass2 p n (intStep a Finset.univ τ) = M τ := fun τ => mass_intStep S a ha (hEPrimeCoordNondeg τ) Finset.univ τ
    rw [htop]
    simp only [hm]
    exact eq_sub_of_add_eq (sum_eq_card_mul_sum k₀ M)
  have hsum : (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ ≤
      ∑ k, pairing2 (partitionValue W Z) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (if α.1 = k then ∅ else {k}) α.2) (eventual_base_mem k X)) := by
    have hk : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else ZeroEstimates.Cone.mass2 p n (a (k, α.2))) =
        (Fintype.card κ : ℝ) * ∑ τ, ZeroEstimates.Cone.mass2 p n (a (k, τ)) - ∑ τ, ZeroEstimates.Cone.mass2 p n (a (k, τ)) :=
      fun k => eq_sub_of_add_eq (sum_eq_card_mul_sum k fun τ => ZeroEstimates.Cone.mass2 p n (a (k, τ)))
    have hc : ∑ k, ∑ τ, ZeroEstimates.Cone.mass2 p n (a (k, τ)) = ∑ τ, M τ := Finset.sum_comm
    calc (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ =
        ∑ k, ((Fintype.card κ : ℝ) * ∑ τ, ZeroEstimates.Cone.mass2 p n (a (k, τ)) - ∑ τ, ZeroEstimates.Cone.mass2 p n (a (k, τ))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      _ = ∑ k, ∑ α : κ × T, (if α.1 = k then 0 else ZeroEstimates.Cone.mass2 p n (a (k, α.2))) :=
          Finset.sum_congr rfl fun k _ => (hk k).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => hOffDiagSumLe k
  have h0 := hind Finset.univ
  have hu0 : ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (insert α.1 ∅) α.2) X =
      coneSum Finset.univ fun i => layeredDigitSum S n (a i) fun o => X o i := by
    simp only [ZeroEstimates.Cone.coneSum2]
    congr 1
    funext α
    simp [intStep]
  rw [hu0] at h0
  rw [inner_comm]
  linarith

end Scheme2

theorem finset_box_sum_zero5 {K : Type} [Field K] {W : EquivariantModel K} {σ : Type} (s : Finset σ) :
    coneSum s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, MetricCone.box_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_translated_cone_sum_nonpos (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, IsDecreasingProfile n (a i)) (hOneLeA3 : ∀ i j μ, a i j μ ≤ 1) (hPairZeroOne : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (hUniformExists : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hDataZ : Uniform2 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hRenamed : Uniform2 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (hIndexJ : Uniform2 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    pairing2 (coneSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.toBase5.cone2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.reduce2 P (partitionValue w.W Z)) ≤ 0 := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · rw [w.reduceAt_partitionElement hP hDataZ.1]
    erw [← (w.toBase5.core P).pushforward_partitionElement hDataZ.1]
    simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
    rw [← ZeroEstimates.shift_finsetBoxSum, ((w.toBase5.core P).gram_norm_pushforward _ _).1]
    exact gram_translated_digit_sum_nonpos (w.toBase5.sys P h7) a ha hUniformExists hDataZ E' hRenamed hi g hIndexJ
  · simp only [ZeroEstimates.Setup2.cone2, dif_neg h7, finset_box_sum_zero5]
    exact le_of_eq (gram_zero_left4 _)

end ZetaTheory.RealizationSystem.TranslatedConeGram
