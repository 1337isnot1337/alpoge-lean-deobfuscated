/- Reading edition
Establishes invariance, distance, and functional lower bounds for iterated upper-ray folds
and defines the state structure generating a shifted basepoint with nonnegativity and
orthogonality properties under block embeddings.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.Zeta.Z.ZeroVolumeRayGeometry
public import P.Zeta.E.EquivarianceOfShiftedLatticeRays
public import P.Zeta.E.EquivariantReductionFromLowerLifts
public import P.Zeta.C.CanonicalEmbeddingConstruction
public import P.Zeta.C.CopyZeroPermutationEmbedding
public import P.Zeta.C.CenteredEmbeddedGramLowerBound
public import P.Zeta.O.OppositeFiltrationBusemannSum
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.PrimeCoordinates.B.BoxSumGrowthAndDegreeBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

namespace UpperRayFold

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓}

theorem origin_mem_ray_domain : (ImportedChain.o : B.T.toMeasuredLattice.X) ∈ boundedZeroVolumePoints B := by
  have hPowMemL : B.T.o.pow Unit ∈ B.T.L Unit := B.T.base_mem_closed Unit
  have hOMemC : B.T.o ∈ B.T.C Unit := by
    have := B.T.closure3 Unit hPowMemL
    rwa [Closed2.pow_unit] at this
  refine ⟨B.stageFactor.height_origin, hPowMemL, 0, ?_⟩
  show B.T.scale2 0 B.T.o ≤ B.T.o.pow Unit ∧ B.T.o.pow Unit ≤ B.T.scale2 (-0) B.T.o
  rw [neg_zero, Closed2.shift_zero hOMemC, Closed2.pow_unit]
  exact ⟨le_rfl, le_rfl⟩

theorem upper_ray_mem_of_mem {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) {z : M.F} (hz : IsBoundedStep2 z) :
    upperRay B n z ∈ boundedZeroVolumePoints B := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨by rw [volume_upperRay hn.2]; exact hn.1, upperRay_closed hn.2 ha⟩

theorem foldl_upperRay_mem_ray_domain {elems : List M.F} (hb : ∀ z ∈ elems, IsBoundedStep2 z) {n : B.T.toMeasuredLattice.X}
    (hn : n ∈ boundedZeroVolumePoints B) : elems.foldl (upperRay B) n ∈ boundedZeroVolumePoints B := by
  induction elems generalizing n with
  | nil => exact hn
  | cons z elems ih =>
    rw [List.foldl_cons]
    exact ih (fun w hw => hb w (List.mem_cons_of_mem z hw))
      (upper_ray_mem_of_mem hn (hb z List.mem_cons_self))

theorem dist_foldl_upper_ray_le_add_sum_norm {elems : List M.F} (hc : ∀ z ∈ elems, HasZeroFirstMoment z) (hb : ∀ z ∈ elems, IsBoundedStep2 z)
    {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) :
    dist (elems.foldl (upperRay B) n) ImportedChain.o ≤ dist n ImportedChain.o + (elems.map norm2).sum := by
  induction elems generalizing n with
  | nil => simp
  | cons z elems ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (upper_ray_mem_of_mem hn (hb z List.mem_cons_self))
    have h2 := dist_triangle (upperRay B n z) n ImportedChain.o
    have h3 := dist_upperRay_base hn (hc z List.mem_cons_self)
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith

theorem b_foldl_upperRay_ge_sub {elems : List M.F} (hc : ∀ z ∈ elems, HasZeroFirstMoment z) (hb : ∀ z ∈ elems, IsBoundedStep2 z)
    {y : M.F} (hy : HasZeroFirstMoment y) (c : ℝ) (hip : ∀ z ∈ elems, -(c * norm2 z) ≤ pairing2 y z)
    {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) :
    B.stageFactor.b y n - c * (elems.map norm2).sum ≤ B.stageFactor.b y (elems.foldl (upperRay B) n) := by
  induction elems generalizing n with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, sub_zero]; exact le_rfl
  | cons z elems ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (fun w hw => hip w (List.mem_cons_of_mem z hw))
      (upper_ray_mem_of_mem hn (hb z List.mem_cons_self))
    have h2 := b_add_gram_le_b_upper_ray hn hy (hc z List.mem_cons_self)
    have h3 := hip z List.mem_cons_self
    have e : B.stageFactor.b y (List.foldl (upperRay B) n (z :: elems)) =
        B.stageFactor.b y (List.foldl (upperRay B) (upperRay B n z) elems) := rfl
    rw [e, List.map_cons, List.sum_cons]
    linarith

theorem b_foldl_upperRay_origin_ge {elems : List M.F} (hc : ∀ z ∈ elems, HasZeroFirstMoment z) (hb : ∀ z ∈ elems, IsBoundedStep2 z)
    {y : M.F} (hy : HasZeroFirstMoment y) (c : ℝ) (hip : ∀ z ∈ elems, -(c * norm2 z) ≤ pairing2 y z) :
    -(c * (elems.map norm2).sum) ≤ B.stageFactor.b y (elems.foldl (upperRay B) ImportedChain.o) :=
  calc -(c * (elems.map norm2).sum) = B.stageFactor.b y ImportedChain.o - c * (elems.map norm2).sum := by
        rw [B.stageFactor.busemann_origin]; ring
    _ ≤ _ := b_foldl_upperRay_ge_sub hc hb hy c hip origin_mem_ray_domain

end Block

section Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def renamingDimensionAction (h : LocalExpansionData L) : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) h.W.M := ⟨h.W.act, h.W.hActDim⟩

theorem copyIndex_fixes_supported {h : LocalExpansionData L} (g : finiteRenamingGroup CoordSlot) {z : h.W.M.F} (hz : ∃ I : Finset CoordSlot, AvoidsZeroDirection I ∧ SupportedOn I z) :
    (renamingDimensionAction h).toFiltration3 (copyIndex g) z = z := by
  obtain ⟨I, hI, hIndexProperty⟩ := hz
  obtain ⟨J, hIndexJ⟩ := g.2
  have hRenaming : Renaming (copyIndex g).1 (J.image (CoordSlot.copyIndex 0)) := renaming_embeddingPermutation hIndexJ
  have hd : Disjoint I (J.image (CoordSlot.copyIndex 0)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hI _ hn m rfl
  exact hIndexProperty (copyIndex g) _ hRenaming hd

theorem actOnChains_foldl_upperRay_eq {h : LocalExpansionData L} {p : Place2 L} (g : finiteRenamingGroup CoordSlot) {elems : List h.W.M.F}
    (hz : ∀ z ∈ elems, (renamingDimensionAction h).toFiltration3 g z = z) {n : (h.matrixBlock p).T.toMeasuredLattice.X} (hn : (h.localAction p).actOnChains g n = n) :
    (h.localAction p).actOnChains g (elems.foldl (upperRay (h.matrixBlock p)) n) = elems.foldl (upperRay (h.matrixBlock p)) n := by
  induction elems generalizing n with
  | nil => exact hn
  | cons z elems ih =>
    rw [List.foldl_cons]
    refine ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) ?_
    rw [actOnChains_upperRay (h.matrixBlock p) (h.localAction p) (renamingDimensionAction h) (h.action_frobenius_lift_comm p), hn, hz z List.mem_cons_self]

theorem firstMoment_blockEmbedding_eq (h : Ext L) (y : h.W.M.F) : ((permutingSymmetry h).φ y).mean2 = y.mean2 := by
  show (copyEmbed (ext_generatedDense h) y).mean2 = y.mean2
  simp only [copyEmbed, Filtration2.mean2, FiniteRankModel.isoTransfer_preserves_total]

theorem gram_blockEmbedding_adapted_eq_zero (h : Ext L) {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) {z : h.W.M.F}
    (hz : ∃ J : Finset CoordSlot, AvoidsZeroDirection J ∧ SupportedOn J z) : pairing2 ((permutingSymmetry h).φ (h.W.F x)) z = 0 := by
  haveI := h.isDense
  obtain ⟨J, hIndexJ, hzJ⟩ := hz
  obtain ⟨I, hI⟩ := hx
  have hIndexProperty : SupportedOn I (h.W.F x) := supported_on_of_adapted (W := h.W) hI
  obtain ⟨g, hg⟩ := exists_smul_eq_copyEmbed (ext_generatedDense h) I
  have heq : (permutingSymmetry h).φ (h.W.F x) = g • h.W.F x := hg _ hIndexProperty
  have hN : InFixedPolar ((permutingSymmetry h).φ (h.W.F x)) := by
    intro q hq
    rw [heq, ← hq g, EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, h.W.inner_actOn]
    exact polar_of_adapted_path (W := h.W) ⟨I, hI⟩ q hq
  have hd : Disjoint (I.image (CoordSlot.copyIndex 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hIndexJ _ hn' m rfl
  exact gram_eq_zero_of_disjoint_support (W := h.W) hd hN (supportedOn_copyEmbed (ext_generatedDense h) hIndexProperty) hzJ

end Host

end UpperRayFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure SumProductState (h : LocalExpansionData L) (p : Place2 L) where
  elems : List h.W.M.F
  hMeanZero8 : ∀ z ∈ elems, HasZeroFirstMoment z
  bdd : ∀ z ∈ elems, IsBoundedStep2 z
  eventually_low_gap_top : ∀ z ∈ elems, ∃ I : Finset CoordSlot, AvoidsZeroDirection I ∧ SupportedOn I z

namespace SumProductState

variable {h : LocalExpansionData L} {p : Place2 L} (s : SumProductState h p)

def point2 : (h.matrixBlock p).T.toMeasuredLattice.X := s.elems.foldl (upperRay (h.matrixBlock p)) ImportedChain.o

def residueCount : ℝ := (s.elems.map norm2).sum

theorem residue_count_nonneg : 0 ≤ s.residueCount :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact dist_nonneg

theorem point_to_model_spec : s.point2 ∈ boundedZeroVolumePoints (h.matrixBlock p) :=
  UpperRayFold.foldl_upperRay_mem_ray_domain s.bdd UpperRayFold.origin_mem_ray_domain

theorem perm_apply_eq_of_fixes_torsion (g : finiteRenamingGroup CoordSlot) : (h.localAction p).app (copyIndex g) s.point2.pt.1 = s.point2.pt.1 :=
  congrArg (fun n : (h.matrixBlock p).T.toMeasuredLattice.X => n.pt.1)
    (UpperRayFold.actOnChains_foldl_upperRay_eq (copyIndex g) (fun z hz => UpperRayFold.copyIndex_fixes_supported g (s.eventually_low_gap_top z hz)) ((h.localAction p).actOnChains_origin (copyIndex g)))

theorem dist_point_to_model_origin_le_residue_count : dist s.point2 ImportedChain.o ≤ s.residueCount := by
  have := UpperRayFold.dist_foldl_upper_ray_le_add_sum_norm s.hMeanZero8 s.bdd (UpperRayFold.origin_mem_ray_domain (B := h.matrixBlock p))
  rw [dist_self, zero_add] at this
  exact this

theorem b_blockEmbedding_pointToModel_ge {y : h.W.M.F} (hy : y.mean2 = 0) :
    -(norm2 (fixedProj y) * s.residueCount) ≤ (h.stageFactor p).b ((permutingSymmetry h.toExt).φ y) s.point2 := by
  have hc : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ y) := (UpperRayFold.firstMoment_blockEmbedding_eq h.toExt y).trans hy
  exact UpperRayFold.b_foldl_upperRay_origin_ge s.hMeanZero8 s.bdd hc (norm2 (fixedProj y)) fun z hz => by
    obtain ⟨J, hIndexJ, hzJ⟩ := s.eventually_low_gap_top z hz
    exact FixedProjectionPairings.neg_norm_mul_le_gram_of_centered h.toExt hy (s.hMeanZero8 z hz) hIndexJ hzJ

theorem b_opposite_adapted_add_le_zero {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted)
    (hTopNegCompatible : Filtration2.IsOpposite (h.W.F x) (h.W.F x')) (n : (h.stageFactor p).T.toMeasuredLattice.X) (hn : (h.stageFactor p).volume3 n = 0) :
    (h.stageFactor p).b ((permutingSymmetry h.toExt).φ (h.W.F x)) n + (h.stageFactor p).b ((permutingSymmetry h.toExt).φ (h.W.F x')) n ≤ 0 := by
  haveI := h.isDense
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  obtain ⟨g, hg⟩ := exists_smul_eq_copyEmbed (ext_generatedDense h.toExt) (I ∪ I')
  have e1 : (permutingSymmetry h.toExt).φ (h.W.F x) = h.W.modularAction g (h.W.F x) :=
    hg _ ((supported_on_of_adapted (W := h.W) hI).mono Finset.subset_union_left)
  have e2 : (permutingSymmetry h.toExt).φ (h.W.F x') = h.W.modularAction g (h.W.F x') :=
    hg _ ((supported_on_of_adapted (W := h.W) hI').mono Finset.subset_union_right)
  obtain ⟨n', rfl⟩ : ∃ n' : (h.matrixBlock p).T.toMeasuredLattice.X, n' = n := ⟨n, rfl⟩
  have hvol : (h.stageFactor p).volume3 ((h.localAction p).actOnChains g⁻¹ n') = 0 := by
    rw [← hn]
    exact (h.localAction p).volume3 g⁻¹ n'.pt.2
  have k := OppositePathEstimates.busemann_sum_nonpos_of_opposite h p ⟨I, hI⟩ ⟨I', hI'⟩ hTopNegCompatible _ hvol
  have e : (h.localAction p).actOnChains g ((h.localAction p).actOnChains g⁻¹ n') = n' := by
    rw [← (h.localAction p).actOnChains_mul, mul_inv_cancel, (h.localAction p).actOnChains_one]
  have hPairX := h.pairing_action_invariant p g (h.W.F x) ((h.localAction p).actOnChains g⁻¹ n')
  have hPairXOther := h.pairing_action_invariant p g (h.W.F x') ((h.localAction p).actOnChains g⁻¹ n')
  rw [e] at hPairX hPairXOther
  rw [e1, e2, hPairX, hPairXOther]
  exact k

theorem b_opposite_pointToModel_nonneg {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted)
    (hTopNegCompatible : Filtration2.IsOpposite (h.W.F x) (h.W.F x')) :
    0 ≤ (h.stageFactor p).b ((permutingSymmetry h.toExt).φ (h.W.F x)) s.point2 +
      (h.stageFactor p).b ((permutingSymmetry h.toExt).φ (h.W.F x')) s.point2 := by
  have key : ∀ {u : PartitionPath CoordSlot}, u.IsFinitelyAdapted → 0 ≤ (h.stageFactor p).b ((permutingSymmetry h.toExt).φ (h.W.F u)) s.point2 := by
    intro u hu
    have hc : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (h.W.F u)) :=
      (UpperRayFold.firstMoment_blockEmbedding_eq h.toExt _).trans (h.W.degree_norm_embed hu).1
    have := UpperRayFold.b_foldl_upperRay_origin_ge (B := h.matrixBlock p) s.hMeanZero8 s.bdd hc 0
      (fun z hz => by rw [UpperRayFold.gram_blockEmbedding_adapted_eq_zero h.toExt hu (s.eventually_low_gap_top z hz)]; simp)
    rw [zero_mul, neg_zero] at this
    exact this
  exact add_nonneg (key hx) (key hx')

end SumProductState

end ZetaTheory.ScalarExtensionEquiv
