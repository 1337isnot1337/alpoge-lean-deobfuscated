/- Reading edition
Combines the X′ and U coordinates into a nondegenerate family and obtains a flat subcone
containing all gathered U terms and the weighted X′ partition sum.
-/

module

public import P.Zeta.G.GatheredUTails
public import P.Zeta.P.PairExtensionGatherAndReduction
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

abbrev CombinedCoordType (F : E.DescentStepData) : Fin F.S.r ⊕ Fin F.S.r → Type :=
  Sum.elim (fun j => ResidueVector E.w.D (F.S.N j)) (fun _ => ResidueVector E.w.D F.S.sizeBound3)

instance instFintypeCombinedCoordType (F : E.DescentStepData) (α : Fin F.S.r ⊕ Fin F.S.r) : Fintype (CombinedCoordType F α) :=
  match α with
  | .inl j => inferInstanceAs (Fintype (ResidueVector E.w.D (F.S.N j)))
  | .inr _ => inferInstanceAs (Fintype (ResidueVector E.w.D F.S.sizeBound3))

def combinedCoord (F : E.DescentStepData) : ∀ α, SampleDomain → CombinedCoordType F α
  | .inl j => F.X.X' j
  | .inr i => fun ω => F.X.U ω i

theorem nondegenerate_combined_coords (F : E.DescentStepData) : Uniform2 fun ω α => combinedCoord F α ω := by
  have h3 := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  obtain ⟨hA, hPairNondeg, hIndep42⟩ := nondegenerate_pair_iff.1 h3
  obtain ⟨_, hU, _⟩ := nondegenerate_pair_iff.1 hPairNondeg
  have hIndependence2 : AuxiliaryTheory.PrimeCoordinates.Indep (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U :=
    AuxiliaryTheory.PrimeCoordinates.Indep.mono hIndep42 (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)
  have h2 : Uniform2 (pair2 (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U) := nondegenerate_pair_iff.2 ⟨hA, hU, hIndependence2⟩
  have h := Locality.nondegenerate_comp_equiv h2 (Equiv.sumPiEquivProdPi (CombinedCoordType F)).symm
  convert h using 1
  funext ω α
  cases α <;> rfl

theorem flat (hH : Quantitative2.BandApproximantExists L) : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    ∃ 𝒦 : Set E.w.W.M.F, FlatSubcone 𝒦 ∧ (∀ i < F.S.r, gatheredUTerm F i ∈ 𝒦) ∧ F.profileTower ∈ 𝒦 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hU := nondegenerate_combined_coords F
  obtain ⟨hUSpec, hIndep42⟩ := nondegenerate_family_iff.1 hU
  have hL := hIndep42.1
  have hm' : 1 ≤ F.m' := F.hOneLeM6.trans F.mLeN
  have hT : ∀ i : ℕ, ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e i) := fun i =>
    PairExtension.shift_chain_of_integer_lifts E ⟨hm', F.hMPrimeLeN, F.hMPrimeLeZ, Auxiliary28.AdjacentStep.profile_on_grid F i, F.hUpperAdmissible⟩
  let x : Fin F.S.r ⊕ Fin F.S.r → E.w.W.M.F :=
    Sum.elim (fun j => partitionValue E.w.W (F.X.X' j)) (fun i => E.ℛ.evalOrZero (F.e i) F.S.sizeBound3 (fun ω => F.X.U ω i))
  have hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (combinedCoord F α) (x α) := by
    rintro (j | i)
    · exact ⟨polar_partitionElement (hL (Sum.inl j)), partitionElement_fixedByStabilizer (hL (Sum.inl j))⟩
    · exact ⟨E.ℛ.outputNode (fun ω => F.X.U ω i) (hT i) F.hUpperAdmissible (hUSpec (Sum.inr i)),
        E.ℛ.fix (fun ω => F.X.U ω i) (hT i) F.hUpperAdmissible (hUSpec (Sum.inr i))⟩
  have : E.w.W.IsDense := Ext.isDense E.w.toExt
  obtain ⟨𝒦, hFamilySpec, hmem, -⟩ := exists_flatSubcone_of_indep (W := E.w.W) hIndep42 hx
  refine ⟨𝒦, hFamilySpec, fun i hi => ?_, ?_⟩
  · unfold gatheredUTerm
    rw [dif_pos hi]
    exact hmem (Sum.inr ⟨i, hi⟩)
  · unfold ZeroDensityData2.DescentStepData.profileTower
    exact hFamilySpec.finsetBoxSum_mem fun j _ => hFamilySpec.smul _ _ (hmem (Sum.inl j))

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms

end
