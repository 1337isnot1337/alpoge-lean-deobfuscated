/- Reading edition
Shows that a lift relation against a constant family places each shifted value within 4δ
of its stabilizer projection, giving a signed expansion witness for every nondegenerate
configuration.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.S.ShearControlOfStabilizerProjection
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
public import P.PrimeCoordinates.I.IndexedPartitionElementLocality
public import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ExpansionProjection

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem index_shift_dist_proj_le {w : ZeroEstimates.Setup2} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : StructuralData w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (StructuralData.scaledPartitionFamily θ) y δ) {I : Finset CoordSlot} (E : SampleDomain → Γ)
    (hE : Uniform2 E) (hEqI : (SignedDigitExpansion.copySupport I).Is E) :
    dist (y.Y E ⊞₂ θ • indexElement w.A.toEquivariantModel I)
      (stabilizerProj E (y.Y E ⊞₂ θ • indexElement w.A.toEquivariantModel I)) ≤ 4 * δ := by
  obtain ⟨A, J, hIJ, hA, hADepends2⟩ := exists_disjoint_uniform_copy G I
  have hEDepends2 : DependsOn E (I : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hEqI
  have hADepends : DependsOn A (J : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hADepends2
  have hEANondeg : Uniform2 (pair2 E A) := nondegenerate_pair_iff.2 ⟨hE, hA, indep_of_disjoint_supports hEDepends2 hADepends hIJ⟩
  let f : Γ × G → Γ × G := fun p => (p.1, p.2 + ι p.1)
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ⟨(q.1, q.2 - ι q.1), by simp [f]⟩⟩
    simp only [f, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  have hCompNondeg : Uniform2 (f ∘ pair2 E A) := DigitPartitions.nondegenerate_comp_bijective hEANondeg hf
  have hPairDepends : DependsOn (pair2 E A) ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := by
    intro x x' hxx
    have h1 : E x = E x' := hEDepends2 fun i hi => hxx i (by simp [hi])
    have h2 : A x = A x' := hADepends fun i hi => hxx i (by simp [hi])
    simp [pair2, h1, h2]
  have hCompPairDepends : DependsOn (f ∘ pair2 E A) ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := by
    intro x x' hxx
    simp only [Function.comp_apply]
    rw [hPairDepends hxx]
  obtain ⟨ς, hConjAction, hRenamePair⟩ := conj hPairDepends hCompPairDepends (Locality.same_law_of_nondegenerate hEANondeg hCompNondeg)
  have hRenameE : rename2 ς E = E := by
    funext ω
    exact congrArg Prod.fst (congrFun hRenamePair ω)
  have hRenameA : rename2 ς A = fun ω => A ω + ι (E ω) := by
    funext ω
    exact congrArg Prod.snd (congrFun hRenamePair ω)
  have hAENondeg : Uniform2 (fun o => (A o, E o)) :=
    nondegenerate_pair_iff.2 ⟨hA, hE, indep_of_disjoint_supports hADepends hEDepends2 hIJ.symm⟩
  have hPairEstimate := h.2 A E hAENondeg
  have hSmulSumEq : ς • ((StructuralData.scaledPartitionFamily θ).Y A ⊞₂ y.Y E) =
      (StructuralData.scaledPartitionFamily θ).Y (fun o => A o + ι (E o)) ⊞₂ y.Y E := by
    rw [smul_box2, (StructuralData.scaledPartitionFamily θ).eqv ς A hA, y.eqv ς E hE, hRenameE, hRenameA]
  have hdist : dist (ς • ((StructuralData.scaledPartitionFamily θ).Y A ⊞₂ y.Y E)) ((StructuralData.scaledPartitionFamily θ).Y A ⊞₂ y.Y E) ≤ δ := by
    rw [hSmulSumEq, dist_comm]
    exact hPairEstimate
  have hYESupported : SupportedOn I (y.Y E) := Invariant2.supported_on_of_depends_on (y.fix E hE) hEDepends2
  have hPartitionFixed : Invariant2 A (partitionValue w.A.toEquivariantModel A) := by
    have := (StructuralData.scaledPartitionFamily (w := w) (Γ := G) 1).fix A hA
    simpa [StructuralData.scaledPartitionFamily] using this
  have hCopOnYE : (SignedDigitExpansion.copySupport (I ∪ J)).On2 (y.Y E) := by
    show SupportedOn (I ∪ J) ((1 : RenamingGroup)⁻¹ • y.Y E)
    rw [inv_one, one_smul]
    exact hYESupported.mono Finset.subset_union_left
  have hCopOnPartition : (SignedDigitExpansion.copySupport (I ∪ J)).On2 (partitionValue w.A.toEquivariantModel A) := by
    show SupportedOn (I ∪ J) ((1 : RenamingGroup)⁻¹ • partitionValue w.A.toEquivariantModel A)
    rw [inv_one, one_smul]
    exact (Invariant2.supported_on_of_depends_on hPartitionFixed hADepends).mono Finset.subset_union_right
  have hneg : indexElement w.A.toEquivariantModel I = partitionValue w.A.toEquivariantModel A ⊞₂ indexElement w.A.toEquivariantModel (I ∪ J) :=
    DigitPartitions.GeneralPosition2.indexElement_eq_box_union ⟨hA, hADepends2⟩ hIJ
  have hu0 : y.Y E ⊞₂ θ • indexElement w.A.toEquivariantModel I =
      ((StructuralData.scaledPartitionFamily θ).Y A ⊞₂ y.Y E) ⊞₂ θ • indexElement w.A.toEquivariantModel (I ∪ J) := by
    have key := DigitPartitions.box_smul_assoc_of_on hCopOnYE hCopOnPartition θ
    simp only [SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport, one_smul] at key
    rw [hneg, key, box_comm (y.Y E)]
    rfl
  have hSmulDistLeDelta : dist (ς • (y.Y E ⊞₂ θ • indexElement w.A.toEquivariantModel I)) (y.Y E ⊞₂ θ • indexElement w.A.toEquivariantModel I) ≤ δ := by
    rw [hu0, smul_box2, smul_comm ς θ, SupportedStabilizerProjections.smul_indexElement_of_renaming hConjAction]
    calc _ ≤ dist (ς • ((StructuralData.scaledPartitionFamily θ).Y A ⊞₂ y.Y E)) ((StructuralData.scaledPartitionFamily θ).Y A ⊞₂ y.Y E) +
          dist (θ • indexElement w.A.toEquivariantModel (I ∪ J)) (θ • indexElement w.A.toEquivariantModel (I ∪ J)) := dist_box_eq_of_compatible _ _ _ _
      _ ≤ δ := by rw [dist_self, add_zero]; exact hdist
  have hSumSupported : SupportedOn I (y.Y E ⊞₂ θ • indexElement w.A.toEquivariantModel I) :=
    (supported_on_closed_subcone I).1.box _ hYESupported _ ((supported_on_closed_subcone I).1.smul θ _ (SupportedStabilizerProjections.supported_index_element I))
  exact TransferCertificate.dist_stabilizer_proj_le_four_mul hIJ hEqI hA hADepends hι hConjAction hRenameE hRenameA hSumSupported hSmulDistLeDelta

theorem exists_expansion_dist_proj_le {w : ZeroEstimates.Setup2} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : StructuralData w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (StructuralData.scaledPartitionFamily θ) y δ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    ∃ B : SignedDigitExpansion, B.Is X ∧
      dist (y.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel) (stabilizerProj X (y.Y X ⊞₂ θ • B.neg2 w.A.toEquivariantModel)) ≤ 4 * δ := by
  have : Nonempty Γ := ⟨X (fun _ => 0)⟩
  obtain ⟨B₀, hB₀⟩ := DigitPartitionGeometry.exists_signed_digit_expansion2 hX
  obtain ⟨E, I, -, hE, hEqI⟩ := exists_disjoint_uniform_copy Γ (∅ : Finset CoordSlot)
  obtain ⟨g, hGSpec, -⟩ := Locality.exists_move_matching_blocks hB₀ hEqI hX hE
  subst hGSpec
  refine ⟨SignedDigitExpansion.move g (SignedDigitExpansion.copySupport I), Locality.is_move hEqI g, ?_⟩
  have hneg : (SignedDigitExpansion.move g (SignedDigitExpansion.copySupport I)).neg2 w.A.toEquivariantModel = g • indexElement w.A.toEquivariantModel I := by
    simp [SignedDigitExpansion.neg2, SignedDigitExpansion.move, SignedDigitExpansion.copySupport]
  rw [hneg, ← y.eqv g E hE, ← smul_comm g θ, ← smul_box2, ← smul_stabilizer_proj, _root_.dist_smul]
  exact index_shift_dist_proj_le hι h E hE hEqI

end ZetaTheory.Filter.ExpansionProjection
