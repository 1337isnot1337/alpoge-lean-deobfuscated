/- Reading edition
Defines modulus casting along an equality of moduli, an index equivalence
splitting off two distinct indices, and the matching splitting of residue
families. Cast invariance for gathers, step fibers, and lifted addition holds by
substitution. A unit shift by a lifted family equals lifted addition. Splitting
a jointly uniform family and adding the second family into the first preserve
`Uniform2`. Weight level sets are monotone in the depth profile. Under joint
uniformity and the size parameter hypotheses, replacing the `x` family by its
lifted sum with the `y` family decomposes the combined output into the `x`, `y`,
and remaining index parts.
Names left unchanged: `hIndexJ` binds joint uniformity, with no index or `J`
fact, and the `nondegenerate` theorem names conclude `Uniform2`.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.Zeta.F.FlatConeSumSplitting
public import P.Zeta.O.OptionIndexedFamilies
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.PairTransvection
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def castMod2 {D : Type} {n n' : ℕ} (h : n = n') (X : SampleDomain → ResidueVector D n) : SampleDomain → ResidueVector D n' :=
  fun ω => cast (congrArg (ResidueVector D) h) (X ω)

theorem gatherAt_eq_castMod (E : ZeroDensityData2 L) {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : GaloisWeightFamily L)
    (X : SampleDomain → ResidueVector E.w.D n) : E.ℛ.evalOrZero a n X = E.ℛ.evalOrZero a n' (castMod2 h X) := by
  subst h
  rfl

theorem uniformization_eq_castMod (E : ZeroDensityData2 L) {n n' : ℕ} (h : n = n') (X : SampleDomain → ResidueVector E.w.D n) :
    E.S.stepFiber X = E.S.stepFiber (castMod2 h X) := by
  subst h
  rfl

theorem addMod_castMod (E : ZeroDensityData2 L) {n n' k k' : ℕ} (h : n = n') (h' : k = k') (X : SampleDomain → ResidueVector E.w.D n)
    (Y : SampleDomain → ResidueVector E.w.D k) : E.addLiftedResidues (castMod2 h X) (castMod2 h' Y) = castMod2 h (E.addLiftedResidues X Y) := by
  subst h
  subst h'
  rfl

theorem transvection_one_eq_addMod (E : ZeroDensityData2 L) {q q' : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (Y : SampleDomain → ResidueVector E.w.D q') :
    E.w.shiftByIntegralVector 1 X (fun o => (1 : 𝓞 L) * E.w.galoisIntegerLift 1 Y o) = E.addLiftedResidues X Y := by
  funext o j
  simp only [ZeroEstimates.Field.Quantitative2.Setup2.shiftByIntegralVector, ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift, ZeroDensityData2.addLiftedResidues, shiftByElement, coordReduce, ZeroEstimates.Field.lift2, one_mul,
    Pi.add_apply]
  congr 1
  rw [Module.Basis.repr_sum_self]
  simp

def splitPairIndexEquiv {ι : Type} [DecidableEq ι] {x y : ι} (hxy : x ≠ y) : Option (Option (OtherIndices x y)) ≃ ι where
  toFun o := match o with
    | none => x
    | some none => y
    | some (some z) => z.1
  invFun i := if h : i = x then none else if h' : i = y then some none else some (some ⟨i, h, h'⟩)
  left_inv o := by
    rcases o with _ | _ | z
    · simp
    · simp [hxy.symm]
    · simp [z.2.1, z.2.2]
  right_inv i := by
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']

def splitTwoCoordinatesEquiv (D : Type) {ι : Type} [DecidableEq ι] (q : ι → ℕ) {x y : ι} (hxy : x ≠ y) {n₁ n₂ : ℕ}
    (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) :
    (∀ i, ResidueVector D (q i)) ≃ ResidueVector D n₁ × ResidueVector D n₂ × (OtherIndices x y → ResidueVector D n₂) where
  toFun c := (cast (congrArg (ResidueVector D) hx) (c x), cast (congrArg (ResidueVector D) (hz y hxy.symm)) (c y),
    fun z => cast (congrArg (ResidueVector D) (hz z.1 z.2.1)) (c z.1))
  invFun p i := if h : i = x then cast (congrArg (ResidueVector D) ((congrArg q h).trans hx)).symm p.1
    else if h' : i = y then cast (congrArg (ResidueVector D) (hz i h)).symm p.2.1
    else cast (congrArg (ResidueVector D) (hz i h)).symm (p.2.2 ⟨i, h, h'⟩)
  left_inv c := by
    funext i
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']
  right_inv p := by
    obtain ⟨a, b, f⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hxy.symm]
    · funext z
      simp [z.2.1, z.2.2]

theorem nondegenerate_split_family (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (q : ι → ℕ)
    [∀ z, NeZero (q z)] {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (hx : q x = n₁)
    (hz : ∀ z, z ≠ x → q z = n₂) (hIndexJ : E.jointlyNondegenerate X) :
    Uniform2 fun ω => (castMod2 hx (X x) ω, castMod2 (hz y hxy.symm) (X y) ω,
      fun z : OtherIndices x y => castMod2 (hz z.1 z.2.1) (X z.1) ω) :=
  Locality.nondegenerate_comp_equiv hIndexJ (splitTwoCoordinatesEquiv E.w.D q hxy hx hz)

theorem nondegenerate_addMod_fst (E : ZeroDensityData2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {n n' : ℕ} [NeZero n] [NeZero n']
    (X : SampleDomain → ResidueVector E.w.D n) (Y : SampleDomain → ResidueVector E.w.D n') (T : ν → SampleDomain → ResidueVector E.w.D n')
    (h : Uniform2 fun ω => (X ω, Y ω, fun z => T z ω)) : Uniform2 fun ω => (E.addLiftedResidues X Y ω, Y ω, fun z => T z ω) :=
  Locality.nondegenerate_comp_equiv h
    { toFun := fun p => (fun j => p.1 j + (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      invFun := fun p => (fun j => p.1 j - (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

theorem weight_level_set_mono (E : ZeroDensityData2 L) {f f' : ZeroDensityData2.DepthProfile L} (h : ∀ τ j, f τ j ≤ f' τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.weightLevelSet f τ k μ ≤ E.weightLevelSet f' τ k μ := by
  unfold ZeroDensityData2.weightLevelSet
  apply Finset.sum_le_sum
  intro j _
  have := h τ j
  split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)

theorem gather_family_split_two_coordinates (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → GaloisWeightFamily L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X X' : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (hIndexJ : E.jointlyNondegenerate X)
    (hF : ∀ z, E.SizeParams m (a z) (q z)) (hAddEq4 : X' x = E.addLiftedResidues (X x) (X y)) (hXPrimeOff : ∀ z, z ≠ x → X' z = X z) :
    E.combinedOutput a q X' = E.ℛ.evalOrZero (a x) n₁ (E.addLiftedResidues (castMod2 hx (X x)) (castMod2 (hz y hxy.symm) (X y))) ⊞₂
      E.ℛ.evalOrZero (a y) n₂ (castMod2 (hz y hxy.symm) (X y)) ⊞₂
      E.combinedOutput (fun z : OtherIndices x y => a z.1) (fun _ => n₂) (fun z => castMod2 (hz z.1 z.2.1) (X z.1)) := by
  let U := E.addLiftedResidues (castMod2 hx (X x)) (castMod2 (hz y hxy.symm) (X y))
  let Y₀ := castMod2 (hz y hxy.symm) (X y)
  let T₀ : OtherIndices x y → SampleDomain → ResidueVector E.w.D n₂ := fun z => castMod2 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (OtherIndices x y)) → GaloisWeightFamily L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := ReductionCompat2.optionModulus2 (ι := OtherIndices x y) n₁ n₂ n₂
  let localLift : ∀ o, SampleDomain → ResidueVector E.w.D (qq o) := ReductionCompat2.optionFamily U Y₀ T₀
  have hUniformTriple : Uniform2 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := nondegenerate_addMod_fst E _ _ _ (nondegenerate_split_family E hxy q X hx hz hIndexJ)
  have hJX : E.jointlyNondegenerate localLift := ReductionCompat2.nondegenerate_optionFamily _ _ _ hUniformTriple
  have hSizeParamsAll : ∀ o, E.SizeParams m (a' o) (qq o) := by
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
      ⟨(hSizeParamsAll o).1, (hSizeParamsAll o).2.1, E.g, E.width_params_exist, E.hAdmit, (hSizeParamsAll o).2.2.2.1⟩
    exact ⟨E.ℛ.outputNode (localLift o) hT (hSizeParamsAll o).2.2.2.2 (hX'.1 o), E.ℛ.fix (localLift o) hT (hSizeParamsAll o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toLocalExpansionData.isDense
  obtain ⟨𝒦, hKSpec, hmem, -⟩ := exists_flatSubcone_of_indep hX'.2 hxo
  let e : Option (Option (OtherIndices x y)) ≃ ι := splitPairIndexEquiv hxy
  have hGatherAtEq : ∀ o, E.ℛ.evalOrZero (a (e o)) (q (e o)) (X' (e o)) = E.ℛ.evalOrZero (a' o) (qq o) (localLift o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.evalOrZero (a x) (q x) (X' x) = E.ℛ.evalOrZero (a x) n₁ (E.addLiftedResidues (castMod2 hx (X x)) (castMod2 (hz y hxy.symm) (X y)))
      rw [hAddEq4, addMod_castMod]
      exact gatherAt_eq_castMod E hx (a x) _
    · show E.ℛ.evalOrZero (a y) (q y) (X' y) = E.ℛ.evalOrZero (a y) n₂ Y₀
      rw [hXPrimeOff y hxy.symm]
      exact gatherAt_eq_castMod E _ (a y) _
    · show E.ℛ.evalOrZero (a z.1) (q z.1) (X' z.1) = E.ℛ.evalOrZero (a z.1) n₂ (T₀ z)
      rw [hXPrimeOff z.1 z.2.1]
      exact gatherAt_eq_castMod E _ (a z.1) _
  calc E.combinedOutput a q X' = coneSum Finset.univ (fun i => E.ℛ.evalOrZero (a i) (q i) (X' i)) := rfl
    _ = coneSum (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.evalOrZero (a i) (q i) (X' i)) := by
      rw [Finset.map_univ_equiv]
    _ = coneSum Finset.univ (fun o => E.ℛ.evalOrZero (a (e o)) (q (e o)) (X' (e o))) :=
      DigitPartitionGeometry.cone_sum_map hKSpec e.toEmbedding (fun o _ => by
        show E.ℛ.evalOrZero (a (e o)) (q (e o)) (X' (e o)) ∈ 𝒦
        rw [hGatherAtEq o]
        exact hmem o)
    _ = coneSum Finset.univ (fun o => E.ℛ.evalOrZero (a' o) (qq o) (localLift o)) := by
      congr 1
      funext o
      exact hGatherAtEq o
    _ = _ := ReductionCompat2.sum_option_option_eq_box_split hKSpec _ hmem

end ZetaTheory.ZeroDensityData2.PairTransvection

end
