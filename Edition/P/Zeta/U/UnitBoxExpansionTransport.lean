/- Reading edition
Shows that casting along equal moduli preserves residue values, and builds a local product
expansion from a uniformly approximating output on unit-box residues together with
well-behaved auxiliary modular weights.
-/

module

public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.M.MixedModulusResidueLift
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.OffsetHeight

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {w : ZeroEstimates.Setup2}

namespace ZModDigits

theorem cast_symm_val_eq {a b : ℕ} (h : a = b) (x : ZMod b) :
    ((Equiv.cast (congrArg ZMod h)).symm x).val = x.val := by
  subst h; rfl

end ZModDigits

theorem nonempty_expansion_of_unit_box {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {P : σ → WeightSystem}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η P α))
    (ζ' : ∀ α, α ∈ (Finset.univ : Finset σ) → CellStableFamily w sc (q' α) (boundedStepFamily h η P α))
    (hζ : ∀ α (hα : α ∈ (Finset.univ : Finset σ)), PrimePowerApproximation.CellApproximationBounds (ζ' α hα))
    (Y : StructuralData w (∀ k : σ × Fin N, ZMod (chosenModulus N Finset.univ q q' k))) {R D o d ε' : ℝ}
    (hY : ∀ Z : SampleDomain → ∀ k : σ × Fin N, ZMod (chosenModulus N Finset.univ q q' k), Uniform2 Z →
      dist (Y.Y Z)
          (((StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toStructuralData)
            (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toStructuralData)).comap2
            (splitResidues N Finset.univ q q') (nondegenerate_splitResidues N Finset.univ q q')).Y Z) ≤ d ∧
        w.PathApproximation (Y.Y Z) R D o)
    (hd : d ≤ ε' * Real.sqrt (Fintype.card (σ × Fin N))) :
    Nonempty (HasLocalProductExpansion w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => q' p.1) D R o ε') := by
  have hbq : ∀ k : σ × Fin N, chosenModulus N Finset.univ q q' k = q' k.1 := fun k => if_pos (Finset.mem_univ _)
  let e : (∀ k : σ × Fin N, ZMod (chosenModulus N Finset.univ q q' k)) ≃ (∀ k : σ × Fin N, ZMod (q' k.1)) :=
    Equiv.piCongrRight fun k => Equiv.cast (congrArg ZMod (hbq k))
  have hu : ∀ X : SampleDomain → (∀ k : σ × Fin N, ZMod (q' k.1)), Uniform2 X → Uniform2 fun o => e.symm (X o) :=
    fun X hX => Locality.nondegenerate_comp_equiv hX e.symm
  refine ⟨⟨fun p => ζ' p.1 (Finset.mem_univ p.1), fun p => hζ p.1 (Finset.mem_univ p.1), Y.comap2 e.symm hu,
    fun X hX => (hY _ (hu X hX)).2, fun X hX => ?_⟩⟩
  set decoded : SampleDomain → ∀ k : σ × Fin N, ZMod (chosenModulus N Finset.univ q q' k) := fun o => e.symm (X o) with hNormDzLe
  have h1 := (hY decoded (hu X hX)).1
  set Z₂ := fun o => (splitResidues N Finset.univ q q' (decoded o)).1 with hZNondeg3
  set Z₃ := fun o => (splitResidues N Finset.univ q q' (decoded o)).2 with hNeTop7
  have hIndepPair : Uniform2 (pair2 Z₂ Z₃) := nondegenerate_splitResidues N Finset.univ q q' decoded (hu X hX)
  obtain ⟨hLoc, -, -⟩ := nondegenerate_pair_iff.1 hIndepPair
  have hZTwoEq : ∀ o (k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)}), Z₂ o k = X o k.1 := by
    intro o k
    show (((e.symm (X o)) k.1).val : ZMod (q' k.1.1)) = X o k.1
    rw [show ((e.symm (X o)) k.1).val = (X o k.1).val from
      ZModDigits.cast_symm_val_eq (hbq k.1) (X o k.1), ZMod.natCast_zmod_val]
  have hempty : IsEmpty {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} :=
    ⟨fun k => k.2 (Finset.mem_univ _)⟩
  have h0 : (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toStructuralData).Y Z₃ = 0 := by
    change coneSum Finset.univ _ = 0
    exact AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_zero fun i _ => (IsEmpty.false i).elim
  obtain ⟨hMeasurable, hindep⟩ := nondegenerate_family_iff.1 hLoc
  obtain ⟨𝒦, hKSpec, hmem, -⟩ := exists_flatSubcone_of_indep hindep (x := fun k => (ζ' k.1.1 k.2).toStructuralData.Y fun o => Z₂ o k)
    fun k => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((ζ' k.1.1 k.2).toStructuralData.mean _ (hMeasurable k)), (ζ' k.1.1 k.2).toStructuralData.fix _ (hMeasurable k)⟩
  have hpi : (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toStructuralData).Y Z₂ =
      (StructuralData.stack fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toStructuralData).Y X := by
    change coneSum Finset.univ _ = coneSum Finset.univ _
    rw [← Finset.map_univ_equiv (Equiv.subtypeUnivEquiv (fun k : σ × Fin N => Finset.mem_univ k.1)).symm,
      DigitPartitionGeometry.cone_sum_map hKSpec _ fun k _ => hmem _]
    refine finsetBoxSum_congr fun k _ => ?_
    simp only [hZTwoEq]
    rfl
  have hBoxEq : ((StructuralData.box (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toStructuralData)
      (StructuralData.stack fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toStructuralData)).comap2
      (splitResidues N Finset.univ q q') (nondegenerate_splitResidues N Finset.univ q q')).Y decoded =
      (StructuralData.stack fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toStructuralData).Y X := by
    change (StructuralData.stack _).Y Z₂ ⊞₂ (StructuralData.stack _).Y Z₃ = _
    rw [h0, box_zero, hpi]
  rw [hBoxEq] at h1
  exact le_trans h1 hd

end ZetaTheory.SieveParams.Sieve.OffsetHeight
