/- Reading edition
Disjoint supports give pairing orthogonality. For an e-invariant ξ with θ⟨ξ,
partitionValue W e⟩ ≤ ⟨ξ, M e⟩, the squared norm excess and squared distance of
the first n+1 terms’ barycenter are at most ‖P e‖²/(n+1).
-/

module

public import P.PrimeCoordinates.B.BoxSumsAndControlledApproximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ Θ : Type}

theorem nondegenerate_comp_bijective [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) {f : Γ → Δ} (hf : Function.Bijective f) :
    Uniform2 (f ∘ E) := h.comp (uniform_fibers_equiv (Equiv.ofBijective f hf))
theorem determined_comp (Z : SampleDomain → Γ) (f : Γ → Δ) : determinedBy (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem is_comp_injective {B : CoordBlock} {Z : SampleDomain → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) : B.Is (f ∘ Z) := by
  rw [CoordBlock.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem refines_of_determined {B : CoordBlock} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : B.Is Z) (h' : determinedBy Z' Z) : B.refinesBlock Z' := by
  rw [CoordBlock.refinesBlock, ← h]
  exact fun a b e => h' a b e
theorem on_of_fixed {B : CoordBlock} {Z : SampleDomain → Γ} (h : B.Is Z) {y : W.M.F} (hy : Invariant2 Z y) : B.On2 y :=
  hy.on (refines_of_determined h fun _ _ e => e)

structure GeneralPosition2 [Fintype Γ] (I : Finset CoordSlot) (e : SampleDomain → Γ) : Prop where
  uniform : Uniform2 e
  is : (CoordBlock.ofFinset I).Is e

namespace GeneralPosition2
variable [Fintype Γ] [Fintype Δ] {I J : Finset CoordSlot} {e : SampleDomain → Γ} {w : SampleDomain → Δ}
theorem dependsOn (h : GeneralPosition2 I e) : DependsOn e (I : Set CoordSlot) := dependsOn_iff_kerOn.2 h.is.ge
theorem indep_of_disjoint (h : GeneralPosition2 I e) (h' : GeneralPosition2 J w) (hd : Disjoint I J) : Indep e w := indep_of_disjoint_supports h.dependsOn h'.dependsOn hd
theorem pair2 (h : GeneralPosition2 I e) (h' : GeneralPosition2 J w) (hd : Disjoint I J) : GeneralPosition2 (I ∪ J) (pair2 e w) :=
  ⟨uniform_pair_iff.2 ⟨h.uniform, h'.uniform, h.indep_of_disjoint h' hd⟩, by
    rw [CoordBlock.Is, ker_pair, h.is, h'.is]; exact (agreeOn_union I J).symm⟩
theorem comp_bijective2 (h : GeneralPosition2 I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPosition2 I (f ∘ e) :=
  ⟨nondegenerate_comp_bijective h.uniform hf, is_comp_injective h.is hf.1⟩
theorem supported_on_of_depends_on (h : GeneralPosition2 I e) {y : W.M.F} (hy : Invariant2 e y) : SupportedOn I y := hy.supported_on_of_depends_on h.dependsOn
theorem indexElement_eq_box_union (h' : GeneralPosition2 J w) (hd : Disjoint I J) : indexElement W I = partitionValue W w ⊞₂ indexElement W (I ∪ J) := by
  have := (expansion_union_split 1 hd).top_and_neg_decomposition (W := W) |>.2.2
  rwa [← CoordBlock.ofFinset, ← CoordBlock.ofFinset, ← CoordBlock.ofFinset, copySupport_neg, copySupport_neg, h'.is.top] at this
end GeneralPosition2

variable [W.IsDense]
theorem box_partition_pair_of_indep {B : CoordBlock} {z : SampleDomain → Γ} {z' : SampleDomain → Δ} (h : Indep z z') (hz : B.refinesBlock z) (hz' : B.refinesBlock z') :
    partitionValue W z ⊞₂ (partitionValue W z' ⊞₂ B.neg2 W) = partitionValue W (pair2 z z') ⊞₂ B.neg2 W := by
  rw [(partitionElement_pair_of_indep h).1, MetricCone.PairingSumZero.box_assoc2 (neg_box_top2 B) (orthogonal_top_neg ((partitionElement_fixedByStabilizer h.1).on hz)).symm
    (orthogonal_top_neg ((partitionElement_fixedByStabilizer h.2.1).on hz')).symm]

theorem box_smul_assoc_of_on {B : CoordBlock} {x y : W.M.F} (hx : B.On2 x) (hy : B.On2 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.neg2 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.neg2 W := by
  rw [smul_box, MetricCone.PairingSumZero.box_assoc2 (smul_box_eq_zero (neg_box_top2 B) θ) ((orthogonal_top_neg hx).symm.smul_left2 θ)
    ((orthogonal_top_neg ((on_closed_subcone B).1.smul θ _ hy)).symm.smul_left2 θ)]

variable [Fintype Γ] [AddCommGroup Γ]
structure ThetaSplitting (θ : ℝ≥0) (M P : (SampleDomain → Γ) → W.M.F) : Prop where
  equivariantM : EquivariantPolarFamily M
  equivariantP : EquivariantPolarFamily P
  sum : ∀ e, Uniform2 e → P e ⊞₂ M e = θ • partitionValue W e
  le : Le M fun e => θ • partitionValue W e
  neg : ∀ e, Uniform2 e → M (fun ω => -e ω) = M e

def jointPartition (W : EquivariantModel K) (I : Finset CoordSlot) (e w : SampleDomain → Γ) : W.M.F :=
  partitionValue W (fun ω => e ω + w ω) ⊞₂ indexElement W I

variable {θ : ℝ≥0} {M P : (SampleDomain → Γ) → W.M.F} {I J J' : Finset CoordSlot} {e w w' : SampleDomain → Γ}

omit [W.IsDense] in
theorem exists_expansions_of_joint (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hd : Disjoint I J) :
    (∃ B : CoordBlock, B.Is e ∧ B.neg2 W = jointPartition W (I ∪ J) e w) ∧ ∃ B : CoordBlock, B.Is w ∧ B.neg2 W = jointPartition W (I ∪ J) e w := by
  have g₁ := (he.pair2 hw hd).comp_bijective2 (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.pair2 hw hd).comp_bijective2 (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := CoordBlock.exists_split_of_uniform_pair (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.uniform
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := CoordBlock.exists_split_of_uniform_pair (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.uniform
  exact ⟨⟨B₁, b₁, by rw [s.top_and_neg_decomposition.2.2, b₂.top, copySupport_neg, jointPartition]⟩, B₃, b₃, by
    rw [s'.top_and_neg_decomposition.2.2, b₄.top, copySupport_neg, jointPartition]⟩

omit [W.IsDense] in
theorem supported_on_joint (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hd : Disjoint I J) :
    SupportedOn (I ∪ J) (jointPartition W (I ∪ J) e w) := by
  have g := he.pair2 hw hd
  have f : determinedBy (fun ω => e ω + w ω) (pair2 e w) := determined_comp (pair2 e w) fun x => x.1 + x.2
  refine (supported_on_closed_subcone _).1.box _ (g.supported_on_of_depends_on ((partitionElement_fixedByStabilizer (g.uniform.1.of_determined f)).mono f)) _ ?_
  rw [← copySupport_neg]
  exact copySupport_on_iff.1 (CoordBlock.on_top _).2

theorem ThetaSplitting.swap (h : ThetaSplitting θ M P) (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • jointPartition W (I ∪ J) e w = M w ⊞₂ θ • jointPartition W (I ∪ J) e w := by
  have g := he.pair2 hw hd
  have f : determinedBy (fun ω => e ω + w ω) (pair2 e w) := determined_comp (pair2 e w) fun x => x.1 + x.2
  have u := uniform_pair_iff.1 (nondegenerate_comp_bijective g.uniform (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    Uniform2 (pair2 (fun ω => -w ω) fun ω => e ω + w ω))
  have hEquivAux := shift_eq_of_le_partition h.equivariantM.eqv h.le u.1 u.2.2 id
  have on := on_of_fixed g.is ((partitionElement_fixedByStabilizer (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at hEquivAux
  rw [jointPartition, ← copySupport_neg, box_smul_assoc_of_on (on_of_fixed g.is ((h.equivariantM.eqv.invariant_of_uniform he.uniform).mono (fst_factors_through_pair e w))) on,
    box_smul_assoc_of_on (on_of_fixed g.is ((h.equivariantM.eqv.invariant_of_uniform hw.uniform).mono (snd_factors_through_pair e w))) on, ← h.neg w hw.uniform, ← hEquivAux]

theorem ThetaSplitting.box_zero_and_on_of_uniform (h : ThetaSplitting θ M P) (hw : Uniform2 w) {B : CoordBlock} (hB : B.Is w) :
    (M w ⊞₂ θ • B.neg2 W) ⊞₂ P w = 0 ∧ InFixedPolar (M w ⊞₂ θ • B.neg2 W) ∧ B.On2 (M w ⊞₂ θ • B.neg2 W) := by
  have hOnLeft := on_of_fixed hB (h.equivariantM.eqv.invariant_of_uniform hw)
  have hOnRight := on_of_fixed hB (h.equivariantP.eqv.invariant_of_uniform hw)
  refine ⟨?_, (polar_box_smul_opposites B.isOpposite_top_neg ⟨B.inFixedPolar.1, B.on_top.1.finitely_supported⟩ ⟨B.inFixedPolar.2, B.on_top.2.finitely_supported⟩ (h.equivariantM.inFixedPolar w hw)
    (CoordBlock.cancelsOnSteps_of_on hOnLeft) θ).2, (on_closed_subcone B).1.box _ hOnLeft _ ((on_closed_subcone B).1.smul θ _ B.on_top.2)⟩
  rw [box_comm, ← MetricCone.PairingSumZero.box_assoc2 (smul_box_eq_zero (neg_box_top2 B) θ) ((orthogonal_top_neg hOnRight).symm.smul_left2 θ)
    ((orthogonal_top_neg hOnLeft).symm.smul_left2 θ), h.sum w hw, ← hB.top]
  exact smul_box_eq_zero B.isOpposite_top_neg θ

theorem ThetaSplitting.pairing_eq_zero_of_disjoint (h : ThetaSplitting θ M P) (he : GeneralPosition2 I e) (hw : GeneralPosition2 J w) (hw' : GeneralPosition2 J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (hDisjointJJ : Disjoint J J') :
    pairing2 (M e ⊞₂ θ • jointPartition W (I ∪ J') e w') (M e ⊞₂ θ • jointPartition W (I ∪ J) e w) = 0 ∧
      pairing2 (M e ⊞₂ θ • jointPartition W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', hDisjointJJ⟩
  have hDisjointUnion2 : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, hDisjointJJ.symm⟩
  constructor
  · let x : SampleDomain → Γ := fun ω => e ω + w ω + w' ω
    have g : GeneralPosition2 (I ∪ J ∪ J') (pair2 w (pair2 w' x)) := ((he.pair2 hw hd).pair2 hw' d₃).comp_bijective2
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨hLeftNondegenerate, hRightNondegenerate, hPairIndep⟩ := uniform_pair_iff.1 g.uniform
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := CoordBlock.exists_split_of_uniform_pair g.is g.uniform
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := CoordBlock.exists_split_of_uniform_pair b₂ hRightNondegenerate
    have hOuterPair := fst_factors_through_pair w (pair2 w' x)
    have fw' : determinedBy w' (pair2 w (pair2 w' x)) := determined_comp (pair2 w (pair2 w' x)) fun y => y.2.1
    have fx : determinedBy x (pair2 w (pair2 w' x)) := determined_comp (pair2 w (pair2 w' x)) fun y => y.2.2
    have hDisjointUnionStep : ∀ {J J' : Finset CoordSlot} {w w' : SampleDomain → Γ}, GeneralPosition2 J w → GeneralPosition2 J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        jointPartition W (I ∪ J) e w = partitionValue W (pair2 (fun ω => e ω + w ω + w' ω) w') ⊞₂ indexElement W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.pair2 hw hd).pair2 hw' d₃
      have f : determinedBy (fun ω => e ω + w ω) (pair2 e w) := determined_comp (pair2 e w) fun x => x.1 + x.2
      rw [jointPartition, hw'.indexElement_eq_box_union d₃, ← copySupport_neg, box_partition_pair_of_indep (((he.pair2 hw hd).indep_of_disjoint hw' d₃).mono f fun _ _ e => e)
        (refines_of_determined g.is fun a b e => f a b (fst_factors_through_pair _ _ a b e)) (refines_of_determined g.is (snd_factors_through_pair _ _))]
      congr 1
      refine partitionElement_eq_of_refines (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.neg2 W = jointPartition W (I ∪ J) e w := by
      rw [s.top_and_neg_decomposition.2.2, b₂.top, copySupport_neg, hDisjointUnionStep hw hw' hd d₃]
      congr 1
      exact partitionElement_eq_of_refines (determined_comp _ Prod.swap) (determined_comp _ Prod.swap)
    have n₃ : B₃.neg2 W = jointPartition W (I ∪ J') e w' := by
      rw [s'.top_and_neg_decomposition.2.2, b₄.top, s.symm.top_and_neg_decomposition.2.2, b₁.top,
        box_partition_pair_of_indep (hPairIndep.symm.mono (snd_factors_through_pair w' x) fun _ _ e => e) (refines_of_determined g.is fx) (refines_of_determined g.is hOuterPair),
        hDisjointUnionStep hw' hw hd' hDisjointUnion2, copySupport_neg, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, inner_comm]
    exact gram_eq_zero_of_on_adapted (h.box_zero_and_on_of_uniform hLeftNondegenerate b₁).2.1 (h.box_zero_and_on_of_uniform hLeftNondegenerate b₁).2.2 (s.adapted_left_of_on_right (s'.on (h.box_zero_and_on_of_uniform hw'.uniform b₃).2.2))
  · rw [inner_comm]
    exact gram_eq_zero_of_disjoint_support hDisjointUnion2.symm (h.equivariantP.inFixedPolar w hw.uniform) (hw.supported_on_of_depends_on (h.equivariantP.eqv.invariant_of_uniform hw.uniform))
      ((supported_on_closed_subcone _).1.box _ ((he.supported_on_of_depends_on (h.equivariantM.eqv.invariant_of_uniform he.uniform)).mono Finset.subset_union_left) _
        ((supported_on_closed_subcone _).1.smul θ _ (supported_on_joint he hw' hd')))

theorem ThetaSplitting.prefixBarycenter (h : ThetaSplitting θ M P) (he : GeneralPosition2 I e) {J : ℕ → Finset CoordSlot} {w : ℕ → SampleDomain → Γ}
    (hw : ∀ i, GeneralPosition2 (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (hPairwiseDisjoint : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : Invariant2 e ξ) (hip : θ * pairing2 ξ (partitionValue W e) ≤ pairing2 ξ (M e)) (n : ℕ) :
    norm2 (prefixBarycenter (fun i => (ξ ⊞₂ M e) ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) n) ^ 2 ≤ norm2 ξ ^ 2 + norm2 (P e) ^ 2 / (n + 1) ∧
      dist (prefixBarycenter (fun i => (ξ ⊞₂ M e) ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ norm2 (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, Invariant2 e y → MetricCone.PairingSumZero (jointPartition W (I ∪ J i) e (w i)) (partitionValue W e) y ∧
      jointPartition W (I ∪ J i) e (w i) ⊞₂ partitionValue W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (exists_expansions_of_joint (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(orthogonal_top_neg (on_of_fixed hB hy)).symm, neg_box_top2 B⟩
  have hBoxZero : ∀ i, (M e ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (exists_expansions_of_joint (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.box_zero_and_on_of_uniform (hw i).uniform hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • jointPartition W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • jointPartition W (I ∪ J i) e (w i)) :=
    fun i => MetricCone.PairingSumZero.box_assoc2 (smul_box_eq_zero (par i hξ).2 θ) ((par i hξ).1.smul_left2 θ)
      ((par i (h.equivariantM.eqv.invariant_of_uniform he.uniform)).1.smul_left2 θ)
  simp only [assoc]
  refine average_box_norm_bound hBoxZero (fun i => ?_) (fun i i' hi => h.pairing_eq_zero_of_disjoint he (hw i) (hw i') (hd i) (hd i') (hPairwiseDisjoint i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : pairing2 ξ (P (w i)) = 0 := by
      rw [inner_comm]
      exact gram_eq_zero_of_indep ((hw i).indep_of_disjoint he (hd i).symm) (h.equivariantP.inFixedPolar _ (hw i).uniform) (h.equivariantP.eqv.invariant_of_uniform (hw i).uniform) hξ
    have h₂ := inner_add_nonpos_of_box_eq_zero (hBoxZero i) ξ
    have h₃ := inner_add_le_inner_box ξ (M e) (θ • jointPartition W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [inner_smul_right2] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.uniform.1 (hw i).uniform.1 fun c => (he.uniform.2 c).trans ((hw i).uniform.2 c).symm
    rw [← (norm_inner_dist_of_box_eq_zero (hBoxZero i)).1, ← hg, ← h.equivariantP.eqv g e he.uniform, ← inner_self, inner_smul_smul2, inner_self]

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
