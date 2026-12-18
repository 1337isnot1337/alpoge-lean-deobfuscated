/- Reading edition
Indexes a distinguished input and a finite family by an option type, then extracts any
chosen gathered summand while retaining the sum over the remaining indices.
-/

module
public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameGathering
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2.CopyFrameShift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def optionModulus3 {M : ℕ} (noneSize someSize : ℕ) : Option (Fin M) → ℕ
  | none => noneSize
  | some _ => someSize

instance instNeZeroOptionModulus2 {M noneSize someSize : ℕ} [NeZero noneSize] [NeZero someSize] :
    ∀ i : Option (Fin M), NeZero (optionModulus3 (M := M) noneSize someSize i)
  | none => ‹_›
  | some _ => ‹_›

def optionInputFamily {D : Type} {M noneSize someSize : ℕ} (U : SampleDomain → ResidueVector D noneSize) (T : Fin M → SampleDomain → ResidueVector D someSize) :
    ∀ i : Option (Fin M), SampleDomain → ResidueVector D (optionModulus3 noneSize someSize i)
  | none => U
  | some k => T k

def prodEquivPiOption (D : Type) (M noneSize someSize : ℕ) :
    (ResidueVector D noneSize × (Fin M → ResidueVector D someSize)) ≃ ∀ i : Option (Fin M), ResidueVector D (optionModulus3 noneSize someSize i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

theorem gather_box_sum_extract_term {E : ZeroDensityData2 L} (F : E.CopyFrame) {m m' : ℕ} {a b : GaloisWeightFamily L}
    (ha : E.SizeParams m a F.q) (hb : E.SizeParams m' b F.q₁) (X₀ : SampleDomain → ResidueVector E.w.D F.q)
    (hIndepPair18 : Uniform2 (fun ω => (X₀ ω, fun k => F.coords3 k ω))) (j : Fin F.M) :
    E.ℛ.evalOrZero a F.q X₀ ⊞₂ coneSum Finset.univ (fun k => E.ℛ.evalOrZero b F.q₁ (F.coords3 k)) =
      (E.ℛ.evalOrZero a F.q X₀ ⊞₂ E.ℛ.evalOrZero b F.q₁ (F.coords3 j)) ⊞₂
        coneSum (Finset.univ.erase j) (fun k => E.ℛ.evalOrZero b F.q₁ (F.coords3 k)) := by
  classical
  haveI := F.hq
  haveI := F.hq₁
  haveI : E.w.W.IsDense := E.w.toLocalExpansionData.isDense
  let a' : Option (Fin F.M) → GaloisWeightFamily L := fun i => match i with
    | none => a
    | some _ => b
  let indexedMap : ∀ i, SampleDomain → ResidueVector E.w.D (optionModulus3 F.q F.q₁ i) := optionInputFamily X₀ F.coords3
  have hIndexedMapNondegenerate : Uniform2 fun ω i => indexedMap i ω := by
    have h' := nondegenerate_comp_equiv hIndepPair18 (prodEquivPiOption E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := nondegenerate_family_iff.1 hIndexedMapNondegenerate
  have hx : ∀ i, InFixedPolar (E.ℛ.evalOrZero (a' i) (optionModulus3 F.q F.q₁ i) (indexedMap i)) ∧
      Invariant2 (indexedMap i) (E.ℛ.evalOrZero (a' i) (optionModulus3 F.q F.q₁ i) (indexedMap i)) := by
    intro i
    rcases i with _ | k
    · have hT : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨ha.1, ha.2.1, E.g, E.width_params_exist, E.hAdmit, ha.2.2.2.1⟩
      exact ⟨E.ℛ.outputNode X₀ hT ha.2.2.2.2 (hX'.1 none), E.ℛ.fix X₀ hT ha.2.2.2.2 (hX'.1 none)⟩
    · have hT : ShiftChainCondition E.w E.sc E.depth6 E.B m' b := ⟨hb.1, hb.2.1, E.g, E.width_params_exist, E.hAdmit, hb.2.2.2.1⟩
      exact ⟨E.ℛ.outputNode (F.coords3 k) hT hb.2.2.2.2 (hX'.1 (some k)),
        E.ℛ.fix (F.coords3 k) hT hb.2.2.2.2 (hX'.1 (some k))⟩
  obtain ⟨𝒦, hFamilySpec, hmem, -⟩ := exists_flatSubcone_of_indep hX'.2 hx
  have ha0 : E.ℛ.evalOrZero a F.q X₀ ∈ 𝒦 := hmem none
  have hBMem : ∀ k, E.ℛ.evalOrZero b F.q₁ (F.coords3 k) ∈ 𝒦 := fun k => hmem (some k)
  have hj : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hsplit : coneSum Finset.univ (fun k => E.ℛ.evalOrZero b F.q₁ (F.coords3 k)) =
      E.ℛ.evalOrZero b F.q₁ (F.coords3 j) ⊞₂ coneSum (Finset.univ.erase j) (fun k => E.ℛ.evalOrZero b F.q₁ (F.coords3 k)) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact finset_box_sum_insert_of_flat hFamilySpec hj (fun i _ => hBMem i)
  rw [hsplit]
  exact (FlatSubcone.box_assoc2 hFamilySpec ha0 (hBMem j) (ZeroEstimates.boxSum_mem hFamilySpec _ (fun i _ => hBMem i))).symm

end ZetaTheory.ZeroDensityData2.CopyFrameGathering

end
