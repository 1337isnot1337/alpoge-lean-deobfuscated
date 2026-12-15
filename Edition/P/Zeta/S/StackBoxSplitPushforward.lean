/- Reading edition
Shows that pushing forward a reindexed box of stacked graded families over a sum index
type recovers the stack of the left-indexed families with zero controlled error.
-/

module

public import P.Zeta.M.MixedModulusCoordinateMerge
public import P.Zeta.L.LeftSummandSubtypeEquivalence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.CoordinateMerge

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.SieveParams.DigitMap

variable {w : Setup2} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem push_comap_box_stack_controlled_zero (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (F₀ : ∀ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ rightSummands σ₁ σ₀}, StructuralData w (ZMod (mixedModuli q q' k.1.1)))
    (F₁ : ∀ α, StructuralData w (ZMod (q α))) :
    ControlledApprox (push (comap2 (mergeCoordinates N q q') (isBalanced_mergeCoordinates N q q')
        ((StructuralData.box (StructuralData.stack F₀) (StructuralData.stack fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ rightSummands σ₁ σ₀} => F₁ k.1.1)).comap2
          (splitResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q')) (nondegenerate_splitResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q')))))
      (StructuralData.stack fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)) 0 := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := exists_nondegenerate_indep (∀ k : σ₀ × Fin N, ZMod (q' k.1)) hX.1
  have hPairXUNondeg : Uniform2 (pair2 X U) := nondegenerate_pair_iff.2 ⟨hX, hU, hUX.symm⟩
  rw [push_apply_of_nondegenerate_pair _ X U hPairXUNondeg]
  set b : SampleDomain → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (ZetaTheory.chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') k) :=
    fun o => mergeCoordinates N q q' (pair2 X U o)
  have hBNondeg : Uniform2 b := nondegenerate_comp_balanced (isBalanced_mergeCoordinates N q q') _ hPairXUNondeg
  set Z₂ := fun o => (ZetaTheory.splitResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q') (b o)).1
  set Z₃ := fun o => (ZetaTheory.splitResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q') (b o)).2
  have hPairZNondeg : Uniform2 (pair2 Z₂ Z₃) := nondegenerate_splitResidues N (rightSummands σ₁ σ₀) q (mixedModuli q q') b hBNondeg
  obtain ⟨hZLeftNondeg, hIndep11, hI⟩ := nondegenerate_pair_iff.1 hPairZNondeg
  have hZRightCoordEqX : ∀ o (k : σ₁ × Fin N), Z₃ o (leftSubtypeEquiv N k) = X o k := by
    intro o k
    exact val_cast_val_eq (unit_box_inl N q q' k.1 k.2) (X o k)
  have hXDeterminedByZ : determinedBy X Z₃ := by
    intro ω ω' h
    funext k
    rw [← hZRightCoordEqX ω k, ← hZRightCoordEqX ω' k, h]
  have hY : ((StructuralData.box (StructuralData.stack F₀) (StructuralData.stack fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ rightSummands σ₁ σ₀} =>
      F₁ k.1.1))).Y (pair2 Z₂ Z₃) = (StructuralData.stack F₀).Y Z₂ ⊞₂
        (StructuralData.stack fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ rightSummands σ₁ σ₀} => F₁ k.1.1).Y Z₃ := rfl
  change dist (stabilizerProj X ((StructuralData.box (StructuralData.stack F₀) (StructuralData.stack fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ rightSummands σ₁ σ₀} =>
      F₁ k.1.1)).Y (pair2 Z₂ Z₃))) _ ≤ 0
  rw [hY, proj_box_eq_of_indep hI hXDeterminedByZ (polar_of_mean_zero_of_dimensionProduct w.A.prod ((StructuralData.stack F₀).mean Z₂ hZLeftNondeg))
    ((StructuralData.stack F₀).fix Z₂ hZLeftNondeg) ((StructuralData.stack _).fix Z₃ hIndep11)]
  obtain ⟨hCoordNondeg, hindep⟩ := nondegenerate_family_iff.1 hIndep11
  obtain ⟨𝒦, hConeValid, hmem, -⟩ := exists_flatSubcone_of_indep hindep (x := fun k => (F₁ k.1.1).Y fun o => Z₃ o k)
    fun k => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F₁ k.1.1).mean _ (hCoordNondeg k)), (F₁ k.1.1).fix _ (hCoordNondeg k)⟩
  have hProductYEq : (StructuralData.stack fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ rightSummands σ₁ σ₀} => F₁ k.1.1).Y Z₃ =
      (StructuralData.stack fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X := by
    change coneSum Finset.univ _ = coneSum Finset.univ _
    rw [← Finset.map_univ_equiv (leftSubtypeEquiv (σ₀ := σ₀) N),
      DigitPartitionGeometry.cone_sum_map hConeValid (leftSubtypeEquiv N).toEmbedding fun k _ => hmem _]
    refine finsetBoxSum_congr fun k _ => ?_
    change (F₁ (Sum.inl k.1)).Y (fun o => Z₃ o (leftSubtypeEquiv N k)) = _
    simp only [hZRightCoordEqX]
  have hfix : stabilizerProj X ((StructuralData.stack fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X) =
      (StructuralData.stack fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X :=
    CompleteCATZeroSpace.proj_eq_self ((stabilizer_fixed_closed_subcone X).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone X).2) ((StructuralData.stack _).fix X hX)
  rw [hProductYEq, hfix, dist_self]

end ZetaTheory.SieveParams.CoordinateMerge
