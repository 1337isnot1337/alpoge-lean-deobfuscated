/- Reading edition
Proves reduction properties on an imported height-transfer site, including vanishing
section mass defect, preservation of opposite and cancelling filtrations, Gram-pairing
bounds, superadditivity of the site pairing, and entropy identities.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.ZeroEstimates.P.PlacePairingSectionDefectInequality
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.Zeta.B.BoolIndicatorPairingAndHeight
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.Zeta.O.OppositeFiltrationReductionLaws
public import P.Zeta.O.OppositePartitionElementExistence
public import P.Zeta.R.ReducedGramComparisonByCancellation
public import P.ZeroEstimates.D.DisjointBlockOppositeReduction
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}
  (S : ImportedHeightTransferSite h c p)

theorem sectionMassDefect_eq_zero_of_cancels {u u' y : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u')
    (hk : Filtration2.CancelsOnSteps u u' y) (hy : y.mean2 = 0) : ZeroEstimates.sectionMassDefect S.stageFactor u y = 0 := by
  have hu0 := Quantitative2.InAdaptedPathRange.first_moment_eq_zero2 hu
  have hMeanZero := Quantitative2.InAdaptedPathRange.first_moment_eq_zero2 hu'
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  have hl := S.line x x' hx hx' hTopNegCompatible (S.nu2 y) (S.stageFactor.center_properties y y).2.1
  have hInnerFxBound := (S.stageFactor.inner_le_busemann (h.W.F x) y).1
  have hInnerFxPrimeBound := (S.stageFactor.inner_le_busemann (h.W.F x') y).1
  rw [ZeroEstimates.centered_of_first_moment_zero hu0, ZeroEstimates.centered_of_first_moment_zero hy] at hInnerFxBound
  rw [ZeroEstimates.centered_of_first_moment_zero hMeanZero, ZeroEstimates.centered_of_first_moment_zero hy] at hInnerFxPrimeBound
  have hOppositeInner := (hTopNegCompatible.compatible_iff_inner_add_eq_zero y).1 hk
  rw [inner_comm y, inner_comm y] at hOppositeInner
  unfold ZeroEstimates.sectionMassDefect
  linarith

theorem isOpposite_reduce {u u' : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u') :
    Filtration2.IsOpposite (S.reduce2 u) (S.reduce2 u') := by
  exact OppositeReductionProperties.isOpposite_reduce S hu hu' hTopNegCompatible

theorem reduce_preserves_cancel_gram_box {u u' y : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u')
    (hk : Filtration2.CancelsOnSteps u u' y) :
    Filtration2.CancelsOnSteps (S.reduce2 u) (S.reduce2 u') (S.reduce2 y) ∧ pairing2 (S.reduce2 y) (S.reduce2 u) = pairing2 y u ∧
      S.reduce2 (y ⊞₂ u) = S.reduce2 y ⊞₂ S.reduce2 u := by
  exact OppositeReductionProperties.reduce_preserves_cancel_gram_box S hu hu' hTopNegCompatible hk

theorem is_opposite_reduce_smul_top_neg (expansion5 : SignedDigitExpansion) (t : ℝ≥0) : Filtration2.IsOpposite (S.reduce2 (t • expansion5.top h.W)) (S.reduce2 (t • expansion5.neg2 h.W)) := by
  have hg : IsLocalRenaming expansion5.g.1 := expansion5.g.2
  have hT : Quantitative2.InAdaptedPathRange h (expansion5.top h.W) := by
    rw [SignedDigitExpansion.decomposition_eq (W := h.W)]
    have hp := partitionPath_isAdapted (Locality.loc_restrict expansion5.I)
    exact ⟨(PartitionPath.F (Setoid.ker (restrictTo expansion5.I))).move expansion5.g.1, hp.move hg, (h.W.actOn_embed expansion5.g hp).symm⟩
  exact OppositeReductionProperties.isOpposite_reduce S (Quantitative2.InAdaptedPathRange.smul hT t) (Quantitative2.InAdaptedPathRange.smul (Quantitative2.block_neg_output expansion5) t)
    ((SignedDigitExpansion.of_equiv2 (W := h.W) expansion5).smul t)

theorem is_opposite_reduce_disjoint_box_sums {κ : Type} (s : Finset κ) (g : finiteRenamingGroup CoordSlot) (I : κ → Finset CoordSlot)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (t : κ → ℝ≥0) :
    Filtration2.IsOpposite (S.reduce2 (coneSum s fun i => t i • (SignedDigitExpansion.mk g (I i)).top h.W))
      (S.reduce2 (coneSum s fun i => t i • (SignedDigitExpansion.mk g (I i)).neg2 h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have hFinsetImageProperty : ∀ J : Finset CoordSlot, (PartitionPath.F (agreeOn J)).IsFinitelyAdapted := fun J => by
    have := partitionPath_isAdapted (Locality.loc_restrict J)
    rwa [ker_restrict] at this
  have hT : ∀ i ∈ s.toList, (ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scalePathOrZero (t i) (PartitionPath.F (agreeOn (I i)))).IsFinitelyAdapted ∧
      (ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scalePathOrZero (t i) (PartitionPath.F (agreeOn (I i)))).AdaptedTo (I i) := fun i _ =>
    ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scale_path_or_zero_adapted (t i) (hFinsetImageProperty (I i)) (PartitionPath.supported_F le_rfl)
  have hN : ∀ i ∈ s.toList, (ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scalePathOrZero (t i) (PartitionPath.negStep ⊤ (I i))).IsFinitelyAdapted ∧
      (ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scalePathOrZero (t i) (PartitionPath.negStep ⊤ (I i))).AdaptedTo (I i) := fun i _ =>
    ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scale_path_or_zero_adapted (t i) (negStep_top_adapted (I i)) (PartitionPath.supported_negative_step le_top)
  have hListTopEstimate := ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.adapted_list_sum_and_model_eq h.W I s.toList _ hnd hdis hT
  have hListNegEstimate := ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.adapted_list_sum_and_model_eq h.W I s.toList _ hnd hdis hN
  have eT : (coneSum s fun i => t i • (SignedDigitExpansion.mk g (I i)).top h.W) =
      g • h.W.F (PartitionPath.listSum2 (s.toList.map fun i => ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scalePathOrZero (t i) (PartitionPath.F (agreeOn (I i))))) := by
    unfold coneSum
    rw [show (fun i => t i • (SignedDigitExpansion.mk g (I i)).top h.W) =
        fun i => g • h.W.F (ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scalePathOrZero (t i) (PartitionPath.F (agreeOn (I i)))) from
        funext fun i => ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.smul_top_eq_renamed_scaled_path h.W (t i) g (I i), ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.foldr_box_sum_smul, hListTopEstimate.2.2]
  have hNegBoxSumEq : (coneSum s fun i => t i • (SignedDigitExpansion.mk g (I i)).neg2 h.W) =
      g • h.W.F (PartitionPath.listSum2 (s.toList.map fun i => ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scalePathOrZero (t i) (PartitionPath.negStep ⊤ (I i)))) := by
    unfold coneSum
    rw [show (fun i => t i • (SignedDigitExpansion.mk g (I i)).neg2 h.W) =
        fun i => g • h.W.F (ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scalePathOrZero (t i) (PartitionPath.negStep ⊤ (I i))) from
        funext fun i => ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.smul_neg_eq_renamed_scaled_path h.W (t i) g (I i), ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.foldr_box_sum_smul, hListNegEstimate.2.2]
  have hg : IsLocalRenaming g.1 := g.2
  have hTopBoxSumProperty : Quantitative2.InAdaptedPathRange h (coneSum s fun i => t i • (SignedDigitExpansion.mk g (I i)).top h.W) := by
    rw [eT]
    exact ⟨_, hListTopEstimate.1.move hg, (h.W.actOn_embed g hListTopEstimate.1).symm⟩
  have hNegBoxSumProperty : Quantitative2.InAdaptedPathRange h (coneSum s fun i => t i • (SignedDigitExpansion.mk g (I i)).neg2 h.W) := by
    rw [hNegBoxSumEq]
    exact ⟨_, hListNegEstimate.1.move hg, (h.W.actOn_embed g hListNegEstimate.1).symm⟩
  have hO : Filtration2.IsOpposite (coneSum s fun i => t i • (SignedDigitExpansion.mk g (I i)).top h.W)
      (coneSum s fun i => t i • (SignedDigitExpansion.mk g (I i)).neg2 h.W) := by
    rw [eT, hNegBoxSumEq]
    unfold Filtration2.IsOpposite
    simp only [EquivariantModel.smul_eq_actOn]
    rw [← EquivariantModel.actOn_add, ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.list_sums_cancel_of_disjoint h.W I s.toList _ _ hnd hdis hT hN
      (fun i _ => ZeroEstimates.Field.Quantitative2.LowerBound.PathOps.PathOps2.scaled_top_neg_cancel h.W (t i) (I i)), EquivariantModel.actOn_zero]
  exact OppositeReductionProperties.isOpposite_reduce S hTopBoxSumProperty hNegBoxSumProperty hO

theorem reduced_pair_eq_boxAdd_and_gram_zero {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Uniform2 (pair2 Z Z')) :
    S.stepFiber (pair2 Z Z') = S.stepFiber Z ⊞₂ S.stepFiber Z' ∧ pairing2 (S.stepFiber Z) (S.stepFiber Z') = 0 := by
  obtain ⟨hU, hU', hI⟩ := nondegenerate_pair_iff.mp hDataZ
  have hL : Loc Z := hU.1
  have hL' : Loc Z' := hU'.1
  obtain ⟨hPartitionLeft, hPartitionRight⟩ := partitionElement_pair_of_indep (W := h.W) hI
  obtain ⟨u', hu', hTopNegCompatible, -, hUpperTailBound⟩ := OppositePartitionExistence.exists_grading_with_upperTails (h := h) hDataZ 1
  rw [one_smul] at hTopNegCompatible hUpperTailBound
  have hy : Filtration2.CancelsOnSteps (partitionValue h.W Z) u' (partitionValue h.W Z') :=
    hUpperTailBound _ (Quantitative2.InAdaptedPathRange.outputNode (Quantitative2.partition_element_output hL')) (partitionElement_fixedByStabilizer hL')
  obtain ⟨-, hip, hPairConclusion⟩ := OppositeReductionProperties.reduce_preserves_cancel_gram_box S (Quantitative2.partition_element_output hL) hu' hTopNegCompatible hy
  refine ⟨?_, ?_⟩
  · show S.reduce2 (partitionValue h.W (pair2 Z Z')) = S.reduce2 (partitionValue h.W Z) ⊞₂ S.reduce2 (partitionValue h.W Z')
    rw [hPartitionLeft, box_comm, hPairConclusion, box_comm]
  · show pairing2 (S.reduce2 (partitionValue h.W Z)) (S.reduce2 (partitionValue h.W Z')) = 0
    rw [inner_comm, hip, inner_comm, hPartitionRight]

theorem gram_reduced_eq_entropy {Γ Δ : Type} [Fintype Γ] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Uniform2 Z) (hZ' : determinedBy Z' Z) :
    pairing2 (S.stepFiber Z) (S.stepFiber Z') = H Z' := by
  have hL : Loc Z := hDataZ.1
  have hL' : Loc Z' := hL.of_determined hZ'
  have hUnitPairMap : isBalancedMap (fun g : Γ => (g, ())) := by
    intro q
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
    have : Nat.card {a : Γ // (a, ()) = q} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨q.1, Prod.ext rfl rfl⟩, fun x => Subtype.ext (congrArg Prod.fst x.2)⟩
    rw [this, one_mul]
  have hP : Uniform2 (pair2 Z fun _ => ()) := Uniform2.comp hDataZ hUnitPairMap
  obtain ⟨u', hu', hTopNegCompatible, hGradingBound, -⟩ := OppositePartitionExistence.exists_grading_with_upperTails (h := h) hP 1
  rw [one_smul] at hTopNegCompatible hGradingBound
  have hy : Filtration2.CancelsOnSteps (partitionValue h.W Z) u' (partitionValue h.W Z') := hGradingBound _ ((partitionElement_fixedByStabilizer hL').mono hZ')
  obtain ⟨-, hip, -⟩ := OppositeReductionProperties.reduce_preserves_cancel_gram_box S (Quantitative2.partition_element_output hL) hu' hTopNegCompatible hy
  show pairing2 (S.reduce2 (partitionValue h.W Z)) (S.reduce2 (partitionValue h.W Z')) = H Z'
  rw [inner_comm, hip, inner_comm, gram_partitionElement_of_coarser hL hZ']

theorem gram_reduce_le_neg_gram_opposite {u u' : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u')
    (y : h.W.M.F) : pairing2 (S.reduce2 u) (S.reduce2 y) ≤ -pairing2 u' y := by
  exact OppositeReductionProperties.gram_reduce_le_neg_gram_opposite S hu hu' hTopNegCompatible y

theorem b_box_add_gram_of_opposite {u u' x y : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u')
    (hkx : Filtration2.CancelsOnSteps u u' x) (hCancelsY : Filtration2.CancelsOnSteps u u' y) (hx : x.mean2 = 0) (hy : y.mean2 = 0) :
    S.b y (S.nu2 (x ⊞₂ u)) = S.b y (S.nu2 x) + pairing2 y u := by
  have hu0 := Quantitative2.InAdaptedPathRange.first_moment_eq_zero2 hu
  have hMeanZero := Quantitative2.InAdaptedPathRange.first_moment_eq_zero2 hu'
  have swap : ∀ {z : h.W.M.F}, Filtration2.CancelsOnSteps u u' z → Filtration2.CancelsOnSteps u' u z := fun hz a => by
    have := hz a
    unfold Filtration2.IsCellSplit at this ⊢
    linarith
  have hd : ZeroEstimates.sectionMassDefect S.stageFactor u x = 0 := sectionMassDefect_eq_zero_of_cancels S hu hu' hTopNegCompatible hkx hx
  have h1 := ZeroEstimates.pairing_box_lower_bound_of_defect S.stageFactor hy hx hu0
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h1
  have hk : Filtration2.CancelsOnSteps u u' (x ⊞₂ u) := hTopNegCompatible.compatible_box hkx hTopNegCompatible.compatible_left
  have hm : (x ⊞₂ u).mean2 = 0 := by rw [Filtration2.degree_box, hx, hu0, add_zero]
  have hd' : ZeroEstimates.sectionMassDefect S.stageFactor u' (x ⊞₂ u) = 0 := sectionMassDefect_eq_zero_of_cancels S hu' hu hTopNegCompatible.symm (swap hk) hm
  have h2 := ZeroEstimates.pairing_box_lower_bound_of_defect S.stageFactor hy hm hMeanZero
  rw [hd', mul_zero, Real.sqrt_zero, mul_zero, sub_zero, hTopNegCompatible.box_opposite_cancel hkx] at h2
  have hYMap2 := (hTopNegCompatible.compatible_iff_inner_add_eq_zero y).1 hCancelsY
  linarith

theorem b_add_le_b_boxAdd_of_cancels {u u' y : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u')
    (hCancelsY : Filtration2.CancelsOnSteps u u' y) (hy : y.mean2 = 0) (n : S.X) (hn : S.volume3 n = 0) :
    S.b y n + S.b u n ≤ S.b (y ⊞₂ u) n := by
  have hu0 := Quantitative2.InAdaptedPathRange.first_moment_eq_zero2 hu
  have hsy : ∀ r : ℝ≥0, (r • y).mean2 = 0 := fun r => by rw [Filtration2.degree_smul, hy, mul_zero]
  have hSmulValueZero : ∀ r : ℝ≥0, (r • u).mean2 = 0 := fun r => by rw [Filtration2.degree_smul, hu0, mul_zero]
  have hYMap2 := (hTopNegCompatible.compatible_iff_inner_add_eq_zero y).1 hCancelsY
  have hSmulRelation : ∀ r : ℝ≥0, Filtration2.CancelsOnSteps u u' (r • y) := fun r =>
    (hTopNegCompatible.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_smul_left2, inner_smul_left2, ← mul_add, hYMap2, mul_zero])
  have d1 : ∀ r : ℝ≥0, ZeroEstimates.sectionMassDefect S.stageFactor u (r • y) = 0 := fun r =>
    sectionMassDefect_eq_zero_of_cancels S hu hu' hTopNegCompatible (hSmulRelation r) (hsy r)
  have hMassDefectSmulLeft : ∀ (a : ℝ≥0) (w z : h.W.M.F), ZeroEstimates.sectionMassDefect S.stageFactor (a • w) z = a * ZeroEstimates.sectionMassDefect S.stageFactor w z := by
    intro a w z
    unfold ZeroEstimates.sectionMassDefect
    have e := S.stageFactor.busemann_smul_shift a 0 w (S.stageFactor.nu2 z)
    rw [Filtration2.translate_zero] at e
    rw [e, inner_smul_left2]
    ring
  have d2 : ∀ r : ℝ≥0, ZeroEstimates.sectionMassDefect S.stageFactor y (r • u) = 0 := by
    intro r
    refine le_antisymm ?_ (ZeroEstimates.section_mass_defect_nonneg S.stageFactor hy (hSmulValueZero r))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hq : 0 < ε / (norm2 y ^ 2 + 1) := by positivity
    set r' : ℝ≥0 := ⟨ε / (norm2 y ^ 2 + 1), hq.le⟩ with hrDef3
    have hr' : 0 < r' := hq
    have he : ZeroEstimates.sectionMassDefect S.stageFactor (r • u) (r' • y) ≤ 0 := by rw [hMassDefectSmulLeft, d1, mul_zero]
    have hScaledDefectEstimate := sectionMassDefect_swap_le S.stageFactor (hSmulValueZero r) hy hr' he
    have hRadius5 : (r' : ℝ) = ε / (norm2 y ^ 2 + 1) := rfl
    have hb : (r' : ℝ) * norm2 y ^ 2 / 2 ≤ ε := by
      rw [hRadius5, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (norm2 y)]
    rw [zero_mul, zero_add] at hScaledDefectEstimate
    linarith
  show S.stageFactor.b y n + S.stageFactor.b u n ≤ S.stageFactor.b (y ⊞₂ u) n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD := sq_nonneg (dist n ImportedChain.o)
  have hq : 0 < dist n ImportedChain.o ^ 2 / (2 * ε) + 1 := by positivity
  set t : ℝ≥0 := ⟨dist n ImportedChain.o ^ 2 / (2 * ε) + 1, hq.le⟩ with htDef2
  have ht : 0 < t := hq
  have htv : (t : ℝ) = dist n ImportedChain.o ^ 2 / (2 * ε) + 1 := rfl
  have hs := b_box_add_lower_bound_of_section_defect S.stageFactor hy hu0 n hn ht
  simp only [hMassDefectSmulLeft, d1, d2, mul_zero, add_zero, zero_div, Real.sqrt_zero, sub_zero] at hs
  have hb : dist n ImportedChain.o ^ 2 / (2 * (t : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity), htv]
    have : dist n ImportedChain.o ^ 2 / (2 * ε) * (2 * ε) = dist n ImportedChain.o ^ 2 := by field_simp
    nlinarith
  exact le_trans (sub_le_iff_le_add.mp hs) (add_le_add le_rfl hb)

theorem gram_reduce_le_add_norm_mul_dist {u u' u'' α β β' : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u')
    (hu'' : Quantitative2.InAdaptedPathRange h u'') (hSumZero4 : Filtration2.IsOpposite u u') (hDisjoint9 : Filtration2.IsOpposite u u'') (hα : Filtration2.CancelsOnSteps u u' α)
    (hβ' : Filtration2.CancelsOnSteps u u' β') (hβ : Filtration2.CancelsOnSteps u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    pairing2 (S.reduce2 α) (S.reduce2 β) ≤ pairing2 (S.reduce2 α) (S.reduce2 β') + norm2 α * o := by
  exact CancellationComparison.gram_reduce_le_add_norm_mul_dist S hu hu' hu'' hSumZero4 hDisjoint9 hα hβ' hβ hd

theorem exists_grading_with_upperTails {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Uniform2 (pair2 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, Quantitative2.InAdaptedPathRange h u' ∧ Filtration2.IsOpposite (t • partitionValue h.W Z) u' ∧
      (∀ y : h.W.M.F, Invariant2 Z y → Filtration2.CancelsOnSteps (t • partitionValue h.W Z) u' y) ∧
      ∀ y : h.W.M.F, InFixedPolar y → Invariant2 Z' y → Filtration2.CancelsOnSteps (t • partitionValue h.W Z) u' y := by
  exact OppositePartitionExistence.exists_grading_with_upperTails hDataZ t

end ZetaTheory.ImportedHeightTransferSite
