/- Reading edition
Splits a finite gathered sum over an index type at two distinct indices while casting
moduli along equalities to a distinguished modulus and a uniform remaining modulus.
-/

module
public import P.Zeta.M.ModulusCastAndPairTransvection

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.GatheredSumTwoSplit
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2.PairTransvection

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gathered_sum_split_two (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → GaloisWeightFamily L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (hIndexJ : E.jointlyNondegenerate X)
    (hF : ∀ z, E.SizeParams m (a z) (q z)) :
    E.combinedOutput a q X = E.ℛ.evalOrZero (a x) n₁ (castMod2 hx (X x)) ⊞₂ E.ℛ.evalOrZero (a y) n₂ (castMod2 (hz y hxy.symm) (X y)) ⊞₂
      E.combinedOutput (fun z : OtherIndices x y => a z.1) (fun _ => n₂) (fun z => castMod2 (hz z.1 z.2.1) (X z.1)) := by
  let U := castMod2 hx (X x)
  let Y₀ := castMod2 (hz y hxy.symm) (X y)
  let T₀ : OtherIndices x y → SampleDomain → ResidueVector E.w.D n₂ := fun z => castMod2 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (OtherIndices x y)) → GaloisWeightFamily L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := ReductionCompat2.optionModulus2 (ι := OtherIndices x y) n₁ n₂ n₂
  let localLift : ∀ o, SampleDomain → ResidueVector E.w.D (qq o) := ReductionCompat2.optionFamily U Y₀ T₀
  have hNondegTriple : Uniform2 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := nondegenerate_split_family E hxy q X hx hz hIndexJ
  have hJX : E.jointlyNondegenerate localLift := ReductionCompat2.nondegenerate_optionFamily _ _ _ hNondegTriple
  have hRelAll : ∀ o, E.SizeParams m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.SizeParams m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.SizeParams m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.SizeParams m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := nondegenerate_family_iff.1 hJX
  have hxo : ∀ o, InFixedPolar (E.ℛ.evalOrZero (a' o) (qq o) (localLift o)) ∧ Invariant2 (localLift o) (E.ℛ.evalOrZero (a' o) (qq o) (localLift o)) := by
    intro o
    have hT : ShiftChainCondition E.w E.sc E.depth6 E.B m (a' o) :=
      ⟨(hRelAll o).1, (hRelAll o).2.1, E.g, E.width_params_exist, E.hAdmit, (hRelAll o).2.2.2.1⟩
    exact ⟨E.ℛ.outputNode (localLift o) hT (hRelAll o).2.2.2.2 (hX'.1 o), E.ℛ.fix (localLift o) hT (hRelAll o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toLocalExpansionData.isDense
  obtain ⟨𝒦, hKSpec, hmem, -⟩ := exists_flatSubcone_of_indep hX'.2 hxo
  let e : Option (Option (OtherIndices x y)) ≃ ι := splitPairIndexEquiv hxy
  have hGatherEq : ∀ o, E.ℛ.evalOrZero (a (e o)) (q (e o)) (X (e o)) = E.ℛ.evalOrZero (a' o) (qq o) (localLift o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.evalOrZero (a x) (q x) (X x) = E.ℛ.evalOrZero (a x) n₁ (castMod2 hx (X x))
      exact gatherAt_eq_castMod E hx (a x) _
    · show E.ℛ.evalOrZero (a y) (q y) (X y) = E.ℛ.evalOrZero (a y) n₂ Y₀
      exact gatherAt_eq_castMod E _ (a y) _
    · show E.ℛ.evalOrZero (a z.1) (q z.1) (X z.1) = E.ℛ.evalOrZero (a z.1) n₂ (T₀ z)
      exact gatherAt_eq_castMod E _ (a z.1) _
  calc E.combinedOutput a q X = coneSum Finset.univ (fun i => E.ℛ.evalOrZero (a i) (q i) (X i)) := rfl
    _ = coneSum (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.evalOrZero (a i) (q i) (X i)) := by
      rw [Finset.map_univ_equiv]
    _ = coneSum Finset.univ (fun o => E.ℛ.evalOrZero (a (e o)) (q (e o)) (X (e o))) :=
      DigitPartitionGeometry.cone_sum_map hKSpec e.toEmbedding (fun o _ => by
        show E.ℛ.evalOrZero (a (e o)) (q (e o)) (X (e o)) ∈ 𝒦
        rw [hGatherEq o]
        exact hmem o)
    _ = coneSum Finset.univ (fun o => E.ℛ.evalOrZero (a' o) (qq o) (localLift o)) := by
      congr 1
      funext o
      exact hGatherEq o
    _ = _ := ReductionCompat2.sum_option_option_eq_box_split hKSpec _ hmem

end ZetaTheory.ZeroDensityData2.GatheredSumTwoSplit

end
