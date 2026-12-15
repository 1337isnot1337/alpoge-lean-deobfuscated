/- Reading edition
Splits finite box sums over option and sum types and establishes preservation of fixed
polar membership and stabilizer invariance under joint nondegeneracy.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
import P.ZeroEstimates.I.IndependentBoxSumPythagoreanIdentities
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.D.DisjointSupportBarycenterConvergencePart2
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

theorem finset_box_sum_insert_of_flat {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, InFixedPolar (y i)) (hf : ∀ i, Invariant2 (X i) (y i))
    {s : Finset ν} {i : ν} (hi : i ∉ s) : coneSum (insert i s) y = y i ⊞₂ coneSum s y := by
  have hI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨K, hK, hMembership4, -⟩ := exists_flatSubcone_of_indep (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  unfold coneSum
  rw [RenamingInvariance.foldr_box_add_eq_of_perm hK (List.Perm.map y (Finset.toList_insert hi))
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact hMembership4 j)]
  rfl

theorem finset_box_sum_option_of_flat {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : Option ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y : Option ν → w.W.M.F) (hy : ∀ i, InFixedPolar (y i))
    (hf : ∀ i, Invariant2 (X i) (y i)) :
    coneSum Finset.univ y = y none ⊞₂ coneSum Finset.univ fun i => y (some i) := by
  have hI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨K, hK, hMembership4, -⟩ := exists_flatSubcone_of_indep (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hu : (Finset.univ : Finset (Option ν)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  rw [hu, finset_box_sum_insert_of_flat hX y hy hf (by simp), DigitPartitionGeometry.cone_sum_map hK Function.Embedding.some
    (fun i _ => hMembership4 _)]
  rfl

theorem finset_box_sum_sum_type_of_flat {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {Γ : ν ⊕ ν' → Type} [∀ i, Fintype (Γ i)] {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o))
    (y : ν ⊕ ν' → w.W.M.F) (hy : ∀ i, InFixedPolar (y i)) (hf : ∀ i, Invariant2 (X i) (y i)) :
    coneSum Finset.univ y = (coneSum Finset.univ fun i => y (Sum.inl i)) ⊞₂ coneSum Finset.univ fun i => y (Sum.inr i) := by
  have hI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨K, hK, hMembership4, -⟩ := exists_flatSubcone_of_indep (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hmem : ∀ l : List (ν ⊕ ν'), (l.map y).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => exact hK.zero
    | cons a l ih => exact hK.box _ (hMembership4 a) _ ih
  have hListMemCondition : ∀ (l : List (ν ⊕ ν')) (B : w.W.M.F), B ∈ K →
      (l.map y).foldr (· ⊞₂ ·) B = (l.map y).foldr (· ⊞₂ ·) 0 ⊞₂ B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      exact (MetricCone.FlatSubcone.box_assoc2 hK (hMembership4 a) (hmem l) hB).symm
  have hUnivListPerm : (Finset.univ : Finset (ν ⊕ ν')).toList.Perm
      ((Finset.univ : Finset ν).toList.map Sum.inl ++ (Finset.univ : Finset ν').toList.map Sum.inr) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr ?_
    · refine List.Nodup.append ((Finset.nodup_toList _).map Sum.inl_injective)
        ((Finset.nodup_toList _).map Sum.inr_injective) ?_
      simp [List.Disjoint]
    · intro i; cases i <;> simp
  unfold coneSum
  rw [RenamingInvariance.foldr_box_add_eq_of_perm hK (List.Perm.map y hUnivListPerm)
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact hMembership4 j)]
  rw [List.map_append, List.foldr_append, hListMemCondition _ _ (hmem _)]
  simp [List.map_map, Function.comp_def]

theorem in_fixed_polar_finset_box_sum2 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, InFixedPolar (y i)) (hf : ∀ i, Invariant2 (X i) (y i)) :
    InFixedPolar (coneSum Finset.univ y) := by
  have hI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨hN, -, -, -⟩ := indep_sum_with_extra_factor (W := w.W) (Z' := fun _ : SampleDomain => ()) hI
    (FiniteProbability.indep_const_unit (Loc.stack hI.1)) (fun i => ZeroEstimates.Field.Quantitative2.LocalExpansion2.fixed_polar_set_tangent_realization w.toLocalExpansionData (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y) (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf i, hy i⟩)
    (y := 0) (y' := 0) (ImportedChain.fixedByStabilizer_zero _) (ImportedChain.fixedByStabilizer_zero _)
  exact hN

theorem fixed_by_stabilizer_finset_box_sum4 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, InFixedPolar (y i)) (hf : ∀ i, Invariant2 (X i) (y i)) :
    Invariant2 (fun o i => X i o) (coneSum Finset.univ y) := by
  intro g hg
  rw [smul_finset_box_sum]
  refine finsetBoxSum_congr fun i _ => ?_
  have key : rename2 g (X i) = X i :=
    congrArg (fun W : SampleDomain → (∀ j, Γ j) => (fun v : (∀ j, Γ j) => v i) ∘ W) hg
  exact hf i g key

end ZetaTheory.RealizationSystem
