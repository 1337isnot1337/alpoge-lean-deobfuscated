/- Reading edition
Shows box sums over flat cones are invariant under Unit reindexing and split along product
indices, then uses this to relate stacked approximations of random modular families. Plain name
`E2` is the equality of the two stacked values. It has no index pair, so it cannot be
renamed.
-/

module
public import P.Zeta.S.StackedPushCompatibility
public import P.Zeta.F.FrameGramDefinitions
public import P.Zeta.A.ActionCloseness
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Full2.ConeApproximationAssembly.StackedBoxSums

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private theorem boxSum_unit_reindex {w : ZeroEstimates.Setup2} {κ : ℕ} {K : Set w.A.M.F} (hK : FlatSubcone K) (u : Fin κ → w.A.M.F)
    (hu : ∀ j, u j ∈ K) : coneSum Finset.univ u = coneSum Finset.univ fun φ : Unit × Fin κ => u φ.2 := by
  refine hK.cone_sum_eq_of_inner_sum_eq (fun j _ => hu j) (fun φ _ => hu φ.2) fun z _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

private theorem finset_box_sum_eq_iterated_box_sum {w : ZeroEstimates.Setup2} {κ m : ℕ} {K : Set w.A.M.F} (hK : FlatSubcone K)
    (u : (Unit × Fin κ) × Fin (m + 1) → w.A.M.F) (hu : ∀ α, u α ∈ K) :
    coneSum Finset.univ u =
      coneSum Finset.univ fun j : Fin κ => coneSum Finset.univ fun β : Unit × Fin (m + 1) => u (((), j), β.2) := by
  refine hK.cone_sum_eq_of_inner_sum_eq (fun α _ => hu α) (fun j _ => hK.finsetBoxSum_mem fun β _ => hu _) fun z hz => ?_
  rw [Finset.sum_congr rfl fun j _ => hK.sum_inner_le_inner_finset_box_sum hz fun β _ => hu _]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

theorem approx_stack_unit_split {w : ZeroEstimates.Setup2} {m κ q' N₁ : ℕ} [NeZero q'] [NeZero N₁]
    (ξ : StructuralData w (Unit × Fin (m + 1) → ZMod q')) (ζ : Unit × Fin (m + 1) → StructuralData w (ZMod N₁)) (c s : ℝ≥0) {δ : ℝ}
    (h : Le (liftAdd (Q := fun _ : ZetaTheory.BlockIndex3.GroupedIndex Unit κ m => q') (q := fun _ : ZetaTheory.BlockIndex3.GroupedIndex Unit κ m => N₁))
      (TransferCertificate.comap2 (GradedFlag.splitByRowEquiv fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
        (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
        (StructuralData.stack fun _ : Unit × Fin κ => ξ))
      (TransferCertificate.add (StructuralData.scaledPartitionFamily c) (StructuralData.smul s (StructuralData.stack fun α : ZetaTheory.BlockIndex3.GroupedIndex Unit κ m => ζ ((), α.2)))) δ) :
    Le (fun (a : Fin κ → Unit × Fin (m + 1) → ZMod q') (d : Fin κ → Unit × Fin (m + 1) → ZMod N₁) j =>
        liftAdd (a j) (d j))
      (StructuralData.stack fun _ : Fin κ => ξ)
      (StructuralData.stack fun _ : Fin κ => StructuralData.addFamily (StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily c)
        (StructuralData.smul s (StructuralData.stack ζ))) δ := by
  obtain ⟨-, h2⟩ := h
  have hbij : ∀ d : Fin κ → Unit × Fin (m + 1) → ZMod N₁,
      Function.Bijective fun a : Fin κ → Unit × Fin (m + 1) → ZMod q' => fun j => liftAdd (a j) (d j) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun j β => b j β - ((d j β).val : ZMod q'), ?_⟩⟩
    · funext j β
      have := congrFun (congrFun hab j) β
      simpa [liftAdd] using this
    · funext j β
      simp [liftAdd]
  refine ⟨hbij, fun A X hPairNondeg => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, hPairCompat⟩ := nondegenerate_pair_iff.mp hPairNondeg
  have hM : Uniform2 (fun o j => liftAdd (A o j) (X o j)) :=
    (Indep.shearMatrix hA hPairCompat fun d => Equiv.ofBijective _ (hbij d)).1
  let reindexEquiv : ∀ R : Type, (Fin κ → Unit × Fin (m + 1) → R) ≃ ((Unit × Fin κ) × Fin (m + 1) → R) := fun R =>
    { toFun := fun a α => a α.1.2 ((), α.2), invFun := fun b j β => b (((), j), β.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  set A' : SampleDomain → (Unit × Fin κ) × Fin (m + 1) → ZMod q' := fun o α => A o α.1.2 ((), α.2) with hA'
  set X' : SampleDomain → (Unit × Fin κ) × Fin (m + 1) → ZMod N₁ := fun o α => X o α.1.2 ((), α.2) with hX'
  have hU' : Uniform2 (fun o => (A' o, X' o)) :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv ((reindexEquiv _).prodCongr (reindexEquiv _))) _ hPairNondeg
  have hXPrimeNondeg : Uniform2 X' := (nondegenerate_pair_iff.mp hU').2.1
  have key := h2 A' X' hU'
  have hStackYEq : ∀ B : SampleDomain → Fin κ → Unit × Fin (m + 1) → ZMod q', Uniform2 B →
      (StructuralData.stack fun _ : Fin κ => ξ).Y B =
        (TransferCertificate.comap2 (GradedFlag.splitByRowEquiv fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
          (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
          (StructuralData.stack fun _ : Unit × Fin κ => ξ)).Y (fun o α => B o α.1.2 ((), α.2)) := by
    intro B hB
    obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun j ω => B ω j)).mp hB
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hI (x := fun j => ξ.Y fun ω => B ω j)
      fun j => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod (ξ.mean _ (hU j)), ξ.fix _ (hU j)⟩
    exact boxSum_unit_reindex hK _ hmem
  have E2 : (StructuralData.stack fun _ : Fin κ => StructuralData.addFamily (StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily c)
        (StructuralData.smul s (StructuralData.stack ζ))).Y X =
      (TransferCertificate.add (StructuralData.scaledPartitionFamily c) (StructuralData.smul s (StructuralData.stack fun α : ZetaTheory.BlockIndex3.GroupedIndex Unit κ m => ζ ((), α.2)))).Y X' := by
    obtain ⟨hU', hI'⟩ := (nondegenerate_family_iff (E := fun α ω => X' ω α)).mp hXPrimeNondeg
    obtain ⟨hEachNondeg, hFamilyCompat⟩ := (nondegenerate_family_iff (E := fun j ω => X ω j)).mp hX
    have hPartitionEqBoxSum : partitionValue w.A.toEquivariantModel X' = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel fun o => X' o α :=
      (finset_box_sum_partition_eq_joint w.A hI' hI'.1).symm
    obtain ⟨K₁, hK₁, hm₁, -⟩ := exists_flatSubcone_of_indep hI' (x := fun α => c • partitionValue w.A.toEquivariantModel fun o => X' o α)
      fun α => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((StructuralData.scaledPartitionFamily (w := w) c).mean _ (hU' α)), (StructuralData.scaledPartitionFamily (w := w) c).fix _ (hU' α)⟩
    obtain ⟨K₂, hK₂, hm₂, -⟩ := exists_flatSubcone_of_indep hI' (x := fun α => s • (ζ ((), α.2)).Y fun o => X' o α)
      fun α => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((StructuralData.smul s (ζ ((), α.2))).mean _ (hU' α)),
        (StructuralData.smul s (ζ ((), α.2))).fix _ (hU' α)⟩
    have hP : ∀ j, (StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily (w := w) c).Y (fun o => X o j) ∈
        stabilizerSlice w.A (fun o => X o j) :=
      fun j => ⟨(StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily (w := w) c).fix _ (hEachNondeg j),
        (StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily (w := w) c).mean _ (hEachNondeg j)⟩
    have hQ : ∀ j, (StructuralData.smul s (StructuralData.stack ζ)).Y (fun o => X o j) ∈ stabilizerSlice w.A (fun o => X o j) :=
      fun j => ⟨(StructuralData.smul s (StructuralData.stack ζ)).fix _ (hEachNondeg j), (StructuralData.smul s (StructuralData.stack ζ)).mean _ (hEachNondeg j)⟩
    have hsplit := (dist_sq_and_box_sum_of_mutually_indep w.A hFamilyCompat hP hQ).2
    have hStackBoxSum : coneSum Finset.univ (fun j => (StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily (w := w) c).Y
        (fun o => X o j)) = c • partitionValue w.A.toEquivariantModel X' := by
      rw [hPartitionEqBoxSum, AuxiliaryTheory.PrimeCoordinates.smul_box_sum]
      exact (finset_box_sum_eq_iterated_box_sum hK₁ _ hm₁).symm
    have hSmulStackBoxSum : coneSum Finset.univ (fun j => (StructuralData.smul s (StructuralData.stack ζ)).Y (fun o => X o j)) =
        s • coneSum Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α) := by
      rw [AuxiliaryTheory.PrimeCoordinates.smul_box_sum, finset_box_sum_eq_iterated_box_sum hK₂ _ hm₂]
      refine finsetBoxSum_congr fun j _ => ?_
      show s • coneSum Finset.univ (fun β => (ζ β).Y fun o => X o j β) = _
      exact AuxiliaryTheory.PrimeCoordinates.smul_box_sum _ _ _
    show coneSum Finset.univ (fun j : Fin κ =>
        (StructuralData.stack fun _ : Unit × Fin (m + 1) => StructuralData.scaledPartitionFamily (w := w) c).Y (fun o => X o j) ⊞₂
          (StructuralData.smul s (StructuralData.stack ζ)).Y (fun o => X o j)) =
      c • partitionValue w.A.toEquivariantModel X' ⊞₂ s • coneSum Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α)
    rw [← hsplit, hStackBoxSum, hSmulStackBoxSum]
  rw [hStackYEq A hA, hStackYEq (fun o j => liftAdd (A o j) (X o j)) hM, E2]
  exact key

end ZetaTheory.Full2.ConeApproximationAssembly.StackedBoxSums

end
