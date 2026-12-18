/- Reading edition
Develops general position for coordinate functions on disjoint index sets, joint partition
elements and theta splittings, culminating in averaging bounds controlling norms and
distances of Frobenius lift averages.
-/

module

public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ Θ : Type}

theorem nondegenerate_comp_bijective [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) {f : Γ → Δ}
    (hf : Function.Bijective f) :
    Uniform2 (f ∘ E) :=
  h.comp (uniform_fibers_equiv (Equiv.ofBijective f hf))
theorem determined_comp (Z : SampleDomain → Γ) (f : Γ → Δ) : determinedBy (f ∘ Z) Z :=
  Locality.determined_comp Z f
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') :=
  Locality.fst_factors_through_pair Z Z'
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') :=
  Locality.snd_factors_through_pair Z Z'
theorem is_comp_injective {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) :
    B.Is (f ∘ Z) := by
  rw [SignedDigitExpansion.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem refines_of_determined {B : SignedDigitExpansion} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : B.Is Z) (h' : determinedBy Z' Z) :
    B.refinesBlock Z' := by
  rw [SignedDigitExpansion.refinesBlock, ← h]
  exact ker_le_of_refines h'
theorem on_of_fixed {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.Is Z) {y : W.M.F} (hy : Invariant2 Z y) : B.On2 y :=
  hy.on h.ge
structure GeneralPosition2 [Fintype Γ] (I : Finset CoordSlot) (e : SampleDomain → Γ) : Prop where
  exists_uniform_multiplier_of_lifts : Uniform2 e
  is : (SignedDigitExpansion.copySupport I).Is e

namespace GeneralPosition2
variable [Fintype Γ] [Fintype Δ] {I J : Finset CoordSlot} {e : SampleDomain → Γ} {w : SampleDomain → Δ}
theorem dependsOn (h : GeneralPosition2 I e) : DependsOn e (I : Set CoordSlot) :=
  Locality.dependsOn_of_copySupport_is h.is
theorem linear_independent_of_cover (h : GeneralPosition2 I e) (h' : GeneralPosition2 J w) (hd : Disjoint I J) : Indep e w :=
  indep_of_disjoint_supports h.dependsOn h'.dependsOn hd
theorem pair2 (h : GeneralPosition2 I e) (h' : GeneralPosition2 J w) (hd : Disjoint I J) : GeneralPosition2 (I ∪ J) (pair2 e w) :=
  ⟨nondegenerate_pair_iff.2 ⟨h.exists_uniform_multiplier_of_lifts, h'.exists_uniform_multiplier_of_lifts, h.linear_independent_of_cover h' hd⟩, by
    rw [Locality.copySupport_is_iff_ker_eq_agreeOn, ker_pair, Locality.copySupport_is_iff_ker_eq_agreeOn.1 h.is,
      Locality.copySupport_is_iff_ker_eq_agreeOn.1 h'.is, agreeOn_union]⟩
theorem comp_bijective2 (h : GeneralPosition2 I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPosition2 I (f ∘ e) :=
  ⟨nondegenerate_comp_bijective h.exists_uniform_multiplier_of_lifts hf, is_comp_injective h.is hf.injective⟩
theorem supported_on_of_depends_on (h : GeneralPosition2 I e) {y : W.M.F} (hy : Invariant2 e y) : SupportedOn I y :=
  hy.supported_on_of_depends_on h.dependsOn
theorem indexElement_eq_box_union (h' : GeneralPosition2 J w) (hd : Disjoint I J) : indexElement W I = partitionValue W w ⊞₂ indexElement W (I ∪ J) := by
  rw [AuxiliaryTheory.PrimeCoordinates.indexElement_eq_box_union hd]
  show W.F _ ⊞₂ _ = W.F _ ⊞₂ _
  rw [Locality.copySupport_is_iff_ker_eq_agreeOn.1 h'.is]
  rfl
end GeneralPosition2

private theorem is_mk_of_rename_fixed {S : Finset CoordSlot} {z : SampleDomain → Γ} (hz : (SignedDigitExpansion.copySupport S).Is z) {g : RenamingGroup}
    (hg : rename2 g z = z) : (SignedDigitExpansion.mk g S).Is z := by
  show Setoid.ker z = ConfigPartition.move g.1 (agreeOn S)
  rw [← Locality.copySupport_is_iff_ker_eq_agreeOn.1 hz, ← ker_rename, hg]

private theorem neg_mk_eq_partition_box [Fintype Δ] {S₁ S₂ S : Finset CoordSlot} (hd : Disjoint S₁ S₂)
    (hS : S₁ ∪ S₂ = S) {g : RenamingGroup} (hg : Renaming g.1 S) {z : SampleDomain → Δ} (hz : GeneralPosition2 S₂ z) :
    (SignedDigitExpansion.mk g S₁).neg2 W = partitionValue W (rename2 g z) ⊞₂ indexElement W S := by
  have hn : g • indexElement W S = indexElement W S :=
    (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨g, S⟩) (B' := SignedDigitExpansion.copySupport S) hg.agreeOn_move.2).trans (one_smul _ _)
  show g • indexElement W S₁ = _
  rw [hz.indexElement_eq_box_union hd, hS, smul_box2, smul_partitionElement g hz.exists_uniform_multiplier_of_lifts.1, hn]

private theorem exists_renaming_comp_equiv [Fintype Δ] {S : Finset CoordSlot} {Z : SampleDomain → Δ} (h : GeneralPosition2 S Z) (F : Δ ≃ Δ) :
    ∃ g : RenamingGroup, Renaming g.1 S ∧ rename2 g Z = F ∘ Z :=
  PrimeCoordinates.conj h.dependsOn (Locality.dependsOn_of_determined h.dependsOn (Locality.determined_comp Z F))
    (Locality.same_law_of_nondegenerate h.exists_uniform_multiplier_of_lifts (h.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_equiv F)))

variable [W.IsDense]

theorem box_partition_pair_of_indep {B : SignedDigitExpansion} {z : SampleDomain → Γ} {z' : SampleDomain → Δ} (h : Indep z z') (hz : B.refinesBlock z)
    (hz' : B.refinesBlock z') :
    partitionValue W z ⊞₂ (partitionValue W z' ⊞₂ B.neg2 W) = partitionValue W (pair2 z z') ⊞₂ B.neg2 W := by
  rw [(partitionElement_pair_of_indep h).1, MetricCone.Orthogonal2.box_assoc2 (neg_box_top2 B) (orthogonal_top_neg ((partitionElement_fixedByStabilizer h.1).on hz)).symm
    (orthogonal_top_neg ((partitionElement_fixedByStabilizer h.2.1).on hz')).symm]
theorem box_smul_assoc_of_on {B : SignedDigitExpansion} {x y : W.M.F} (hx : B.On2 x) (hy : B.On2 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.neg2 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.neg2 W := by
  rw [smul_box]
  exact (MetricCone.Orthogonal2.box_assoc2 (MetricCone.smul_box_eq_zero (neg_box_top2 B) θ) ((orthogonal_top_neg hx).symm.smul_left2 θ)
    (((orthogonal_top_neg hy).symm.smul θ).smul_left2 θ)).symm
variable [Fintype Γ] [AddCommGroup Γ]
structure ThetaSplitting (θ : ℝ≥0) (M P : (SampleDomain → Γ) → W.M.F) : Prop where
  polarM : EquivariantPolarFamily M
  goodPrimeCount : EquivariantPolarFamily P
  sum : ∀ e, Uniform2 e → P e ⊞₂ M e = θ • partitionValue W e
  le : Le M fun e => θ • partitionValue W e
  neg : ∀ e, Uniform2 e → M (fun ω => -e ω) = M e

def jointPartition (W : EquivariantModel K) (I : Finset CoordSlot) (e w : SampleDomain → Γ) : W.M.F :=
  partitionValue W (fun ω => e ω + w ω) ⊞₂ indexElement W I

variable {θ : ℝ≥0} {M P : (SampleDomain → Γ) → W.M.F} {I J J' : Finset CoordSlot} {e w w' : SampleDomain → Γ}

omit [W.IsDense] in
private theorem supportedOn_partition_sum (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hd : Disjoint I J) :
    SupportedOn (I ∪ J) (partitionValue W fun ω => e ω + w ω) :=
  have f := Locality.determined_comp (pair2 e w) fun p : Γ × Γ => p.1 + p.2
  (he.pair2 hw hd).supported_on_of_depends_on ((partitionElement_fixedByStabilizer ((he.pair2 hw hd).exists_uniform_multiplier_of_lifts.1.of_determined f)).mono f)

private theorem neg_mk_eq_jointPartition (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hw' : GeneralPosition2 J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (hIndexJ : Disjoint J J') {g : RenamingGroup} (hg : Renaming g.1 (J ∪ J' ∪ I))
    (ge : rename2 g e = fun ω => e ω + w ω + w' ω) (hFixW : rename2 g w' = w') :
    (SignedDigitExpansion.mk g J).neg2 W = jointPartition W (I ∪ J) e w := by
  have h₂ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', hIndexJ⟩
  rw [neg_mk_eq_partition_box (Finset.disjoint_union_right.2 ⟨hd.symm, hIndexJ⟩) (by ext; simp; tauto) hg
    (he.pair2 hw' hd')]
  show partitionValue W (pair2 (rename2 g e) (rename2 g w')) ⊞₂ _ = _
  rw [ge, hFixW, jointPartition, GeneralPosition2.indexElement_eq_box_union hw' h₂, show I ∪ J ∪ J' = J ∪ J' ∪ I by ext; simp; tauto,
    ← MetricCone.Orthogonal2.box_assoc2 (is_opposite_symm (partition_index_opposite _))
      (orthogonal_of_opposite_cancels_on_steps (partition_index_opposite _) ((supportedOn_partition_sum he hw hd).mono ?_).eval_pairing_cancels).symm
      (orthogonal_of_opposite_cancels_on_steps (partition_index_opposite _) ((hw'.supported_on_of_depends_on (partitionElement_fixedByStabilizer hw'.exists_uniform_multiplier_of_lifts.1)).mono ?_).eval_pairing_cancels).symm,
    ← (partitionElement_pair_of_indep (((he.pair2 hw hd).linear_independent_of_cover hw' h₂).mono
      (Locality.determined_comp _ fun p : Γ × Γ => p.1 + p.2) (Locality.factors_through_self _))).1]
  · congr 1
    exact partitionElement_eq_of_refines (Locality.determined_comp (pair2 _ w') fun p : Γ × Γ => (p.1 + p.2, p.2))
      fun x y h => by
        simp only [pair2, Prod.mk.injEq] at h ⊢
        exact ⟨by simpa [h.2] using h.1, h.2⟩
  all_goals intro x hx; simp at hx ⊢; tauto

omit [W.IsDense] in
private theorem exists_expansion_jointPartition (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hd : Disjoint I J) :
    ∃ B : SignedDigitExpansion, B.Is e ∧ B.neg2 W = jointPartition W (I ∪ J) e w := by
  obtain ⟨g, hg, h⟩ := exists_renaming_comp_equiv (he.pair2 hw hd) (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
  exact ⟨_, is_mk_of_rename_fixed he.is (congrArg (Prod.fst ∘ ·) h),
    (neg_mk_eq_partition_box hd rfl hg hw).trans
      (congrArg (partitionValue W · ⊞₂ indexElement W (I ∪ J)) (congrArg (Prod.snd ∘ ·) h))⟩

omit [W.IsDense] in
theorem exists_expansions_of_joint (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hd : Disjoint I J) :
    (∃ B : SignedDigitExpansion, B.Is e ∧ B.neg2 W = jointPartition W (I ∪ J) e w) ∧
      ∃ B : SignedDigitExpansion, B.Is w ∧ B.neg2 W = jointPartition W (I ∪ J) e w := by
  refine ⟨exists_expansion_jointPartition he hw hd, ?_⟩
  simpa only [jointPartition, add_comm (w _), Finset.union_comm J I] using exists_expansion_jointPartition (W := W) hw he hd.symm
omit [W.IsDense] in
theorem supported_on_joint (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hd : Disjoint I J) :
    SupportedOn (I ∪ J) (jointPartition W (I ∪ J) e w) :=
  (supported_on_closed_subcone (I ∪ J)).1.box _ (supportedOn_partition_sum he hw hd) _ (supported_of_adapted_path (PartitionPath.supported_negative_step le_top))
theorem ThetaSplitting.swap (h : ThetaSplitting θ M P) (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • jointPartition W (I ∪ J) e w = M w ⊞₂ θ • jointPartition W (I ∪ J) e w := by
  have k := h.le (fun ω => -e ω) (fun ω => e ω + w ω) ((he.pair2 hw hd).exists_uniform_multiplier_of_lifts.comp
    (uniform_fibers_equiv (Equiv.prodShear (Equiv.neg Γ) Equiv.addLeft)))
  simp only [neg_add_cancel_left, h.neg e he.exists_uniform_multiplier_of_lifts] at k
  unfold jointPartition
  rw [← copySupport_neg, box_smul_assoc_of_on
    (copySupport_on_iff.2 ((he.supported_on_of_depends_on (h.polarM.eqv.perm_apply_eq_of_fixes_torsion he.exists_uniform_multiplier_of_lifts)).mono Finset.subset_union_left))
    (copySupport_on_iff.2 (supportedOn_partition_sum he hw hd)), box_smul_assoc_of_on
    (copySupport_on_iff.2 ((hw.supported_on_of_depends_on (h.polarM.eqv.perm_apply_eq_of_fixes_torsion hw.exists_uniform_multiplier_of_lifts)).mono Finset.subset_union_right))
    (copySupport_on_iff.2 (supportedOn_partition_sum he hw hd)), ← k]
theorem ThetaSplitting.of_equiv2 (h : ThetaSplitting θ M P) (hw : Uniform2 w) {B : SignedDigitExpansion} (hB : B.Is w) :
    (M w ⊞₂ θ • B.neg2 W) ⊞₂ P w = 0 ∧ InFixedPolar (M w ⊞₂ θ • B.neg2 W) ∧ B.On2 (M w ⊞₂ θ • B.neg2 W) := by
  have hab2 := MetricCone.smul_box_eq_zero (neg_box_top2 (W := W) B) θ
  have conj_mul_embed_eq_map := (h.polarM.eqv.perm_apply_eq_of_fixes_torsion hw).on hB.ge
  have h₀ : (M w ⊞₂ θ • B.neg2 W) ⊞₂ P w = 0 := by
    rw [box_comm _ (P w), ← MetricCone.Orthogonal2.box_assoc2 hab2
      ((orthogonal_top_neg ((h.goodPrimeCount.eqv.perm_apply_eq_of_fixes_torsion hw).on hB.ge)).symm.smul_left2 θ) ((orthogonal_top_neg conj_mul_embed_eq_map).symm.smul_left2 θ),
      h.sum w hw, ← hB.top (W := W), box_comm, hab2]
  refine ⟨h₀, fun p hp => ?_,
    (on_closed_subcone B).1.box _ conj_mul_embed_eq_map _ ((on_closed_subcone B).1.smul θ _ (SignedDigitExpansion.on_top B).2)⟩
  simpa [h₀, inner_comm p, (h.goodPrimeCount.outputNode w hw).gram_eq_zero_of_finite_support ((h.goodPrimeCount.eqv.perm_apply_eq_of_fixes_torsion hw).finitely_supported hw.1) hp] using
    inner_box_left_of_compatible p (M w ⊞₂ θ • B.neg2 W) (P w)
theorem ThetaSplitting.trace_zero_on_real_span (h : ThetaSplitting θ M P) (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hw' : GeneralPosition2 J' w')
    (hd : Disjoint I J) (hd' : Disjoint I J') (hIndexJ : Disjoint J J') :
    pairing2 (M e ⊞₂ θ • jointPartition W (I ∪ J') e w') (M e ⊞₂ θ • jointPartition W (I ∪ J) e w) = 0 ∧
      pairing2 (M e ⊞₂ θ • jointPartition W (I ∪ J') e w') (P w) = 0 := by
  obtain ⟨g, hg, hc⟩ := exists_renaming_comp_equiv ((hw.pair2 hw' hIndexJ).pair2 he (Finset.disjoint_union_left.2
    ⟨hd.symm, hd'.symm⟩)) (Equiv.prodShear (Equiv.refl _) fun p : Γ × Γ =>
      (Equiv.addRight p.1).trans (Equiv.addRight p.2))
  have ge : rename2 g e = fun ω => e ω + w ω + w' ω := congrArg (Prod.snd ∘ ·) hc
  have hGFixesW : rename2 g w = w := congrArg (Prod.fst ∘ Prod.fst ∘ ·) hc
  have hFixW : rename2 g w' = w' := congrArg (Prod.snd ∘ Prod.fst ∘ ·) hc
  rw [h.swap he hw hd, h.swap he hw' hd', ← neg_mk_eq_jointPartition he hw hw' hd hd' hIndexJ hg ge hFixW,
    ← neg_mk_eq_jointPartition he hw' hw hd' hd hIndexJ.symm (Finset.union_comm J J' ▸ hg)
      (ge.trans (funext fun ω => add_right_comm _ _ _)) hGFixesW]
  have o := h.of_equiv2 hw.exists_uniform_multiplier_of_lifts (is_mk_of_rename_fixed hw.is hGFixesW)
  have o' := h.of_equiv2 hw'.exists_uniform_multiplier_of_lifts (is_mk_of_rename_fixed hw'.is hFixW)
  have sp := (expansion_union_split g hIndexJ).symm
  exact ⟨gram_eq_zero_of_on_adapted o'.2.1 o'.2.2 (sp.adapted_left_of_on_right o.2.2),
    gram_eq_zero_of_on_adapted o'.2.1 o'.2.2 (sp.adapted_left_of_on_right ((h.goodPrimeCount.eqv.perm_apply_eq_of_fixes_torsion hw.exists_uniform_multiplier_of_lifts).on (is_mk_of_rename_fixed hw.is hGFixesW).ge))⟩
theorem ThetaSplitting.prefixBarycenter (h : ThetaSplitting θ M P) (he : GeneralPosition2 I e) {J : ℕ → Finset CoordSlot} {w : ℕ → SampleDomain → Γ}
    (hw : ∀ i, GeneralPosition2 (J i) (w i)) (hd : ∀ i, Disjoint I (J i))
    (hIndexJ : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : Invariant2 e ξ) (hip : θ * pairing2 ξ (partitionValue W e) ≤ pairing2 ξ (M e)) (n : ℕ) :
    norm2 (prefixBarycenter (fun i => (ξ ⊞₂ M e) ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) n) ^ 2 ≤
            norm2 ξ ^ 2 + norm2 (P e) ^ 2 / (n + 1) ∧
      dist (prefixBarycenter (fun i => (ξ ⊞₂ M e) ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤
        norm2 (P e) ^ 2 / (n + 1) := by
  have hBoxWithPEqZero : ∀ i, (M e ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, hn⟩ := (exists_expansions_of_joint (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← hn]
    exact (h.of_equiv2 (hw i).exists_uniform_multiplier_of_lifts hB).1
  have hP : ∀ i, pairing2 ξ (P (w i)) = 0 := fun i => (inner_comm _ _).trans (gram_eq_zero_of_indep
    (he.linear_independent_of_cover (hw i) (hd i)).symm (h.goodPrimeCount.outputNode _ (hw i).exists_uniform_multiplier_of_lifts) (h.goodPrimeCount.eqv.perm_apply_eq_of_fixes_torsion (hw i).exists_uniform_multiplier_of_lifts) hξ)
  have hm : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • jointPartition W (I ∪ J i) e (w i) =
      ξ ⊞₂ (M e ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) ∧
        0 ≤ pairing2 ξ (M e ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) := fun i => by
    obtain ⟨B, hB, hn⟩ := (exists_expansions_of_joint (W := W) he (hw i) (hd i)).1
    have hab2 := MetricCone.smul_box_eq_zero (neg_box_top2 (W := W) B) θ
    have hOrthogonalSmul := (orthogonal_top_neg (hξ.on hB.ge)).symm.smul_left2 θ
    have pM := (orthogonal_top_neg ((h.polarM.eqv.perm_apply_eq_of_fixes_torsion he.exists_uniform_multiplier_of_lifts).on hB.ge)).symm.smul_left2 θ
    have e₁ := hOrthogonalSmul.symm
    rw [MetricCone.Orthogonal2, inner_smul_right2, hB.top] at e₁
    rw [← hn, MetricCone.Orthogonal2.inner_box_left_of_compatible hab2 pM hOrthogonalSmul]
    exact ⟨MetricCone.Orthogonal2.box_assoc2 hab2 hOrthogonalSmul pM, by linarith⟩
  rw [funext fun i => (hm i).1]
  refine average_box_norm_bound (P := fun i => P (w i)) hBoxWithPEqZero (fun i => ⟨le_antisymm ?_ (hm i).2, hP i⟩)
    (fun i i' hIndicesNe => h.trace_zero_on_real_span he (hw i) (hw i') (hd i) (hd i') (hIndexJ i i' (Ne.symm hIndicesNe)))
    (fun i => ?_) n
  · have h₁ := inner_box_left_of_compatible ξ (M e ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) (P (w i))
    rw [hBoxWithPEqZero i, hP i, inner_zero_right2] at h₁
    linarith
  · obtain ⟨g, hg⟩ := conj' he.exists_uniform_multiplier_of_lifts.1 (hw i).exists_uniform_multiplier_of_lifts.1
      (Locality.same_law_of_nondegenerate he.exists_uniform_multiplier_of_lifts (hw i).exists_uniform_multiplier_of_lifts)
    rw [← (MetricCone.norm_inner_dist_of_box_eq_zero (hBoxWithPEqZero i)).1, ← hg, ← h.goodPrimeCount.eqv g e he.exists_uniform_multiplier_of_lifts, norm2, norm2,
      ← dist_smul g (P e) 0, action_zero]
end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
