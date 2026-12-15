/- Reading edition
Defines partial shifting of an option-indexed sample family on a finite subset and bounds
the distance induced on the projected gathered sum when adding one more shifted
coordinate.
-/

module

public import P.Zeta.R.ResidueFamilyShearTransform
public import P.Zeta.S.SelectedCoordinateShearsAndFlatCones
public import P.Zeta.D.DominatedProfileSignedShiftStability
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.ZeroEstimates.C.ConeProfileTruncationSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StepwiseShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2.ShearTransform

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def partialShift3 (E : ZeroDensityData2 L) {μ : Type} [DecidableEq μ] {q : Option μ → ℕ} (S : Finset μ)
    (V : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) : ∀ i, SampleDomain → ResidueVector E.w.D (q i)
  | none => V none
  | some k => if k ∈ S then E.addLiftedResidues (V (some k)) (V none) else V (some k)

theorem dist_partial_shift_insert_le (E : ZeroDensityData2 L) {μ : Type} [Fintype μ] [DecidableEq μ] {m r e : ℕ} {s : GaloisWeightFamily L}
    {q : Option μ → ℕ} [∀ i, NeZero (q i)] (V : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (hc : 1 ≤ E.depth6)
    (hnone : q none = E.P ^ e) (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2)
    (hcard : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T) (hConstantCase2 : ∀ i, E.SizeParams m s (q i))
    (hQGood2 : ∀ i, E.AdmissibleModulus m r (q i)) (hV : E.jointlyNondegenerate V) (S : Finset μ) (k : μ) (hk : k ∉ S)
    (hBaseChange14 : prob (fun o => E.w.galoisIntegerLift 1 (E.addLiftedResidues (V (some k)) (V none)) o ≠
      E.w.galoisIntegerLift 1 (V (some k)) o + E.w.galoisIntegerLift 1 (V none) o) ≤ E.sc.τ / 8) :
    dist (E.S.reduce2 (E.combinedOutput (fun _ => s) q (partialShift3 E (insert k S) V)))
      (E.S.reduce2 (E.combinedOutput (fun _ => s) q (partialShift3 E S V))) ≤ E.sc.e * E.sc.T ^ 2 := by
  have hTransformValid : ∀ T : Finset μ, E.jointlyNondegenerate (partialShift3 E T V) := by
    intro T
    have h := Locality.nondegenerate_comp_equiv hV (SelectedCoordinateShears.addBaseOnEquiv E.w.D T q)
    have he : (fun o i => partialShift3 E T V i o) =
        fun o => SelectedCoordinateShears.addBaseOnEquiv E.w.D T q (fun i => V i o) := by
      funext o i
      cases i with
      | none => rfl
      | some j =>
        by_cases hj : j ∈ T
        · simp only [partialShift3, SelectedCoordinateShears.addBaseOnEquiv, SelectedCoordinateShears.addBaseOn, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
          rfl
        · simp only [partialShift3, SelectedCoordinateShears.addBaseOnEquiv, SelectedCoordinateShears.addBaseOn, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
    unfold ZeroDensityData2.jointlyNondegenerate
    rw [he]
    exact h
  have hSomeKNeNone : (some k : Option μ) ≠ none := Option.some_ne_none k
  have hsplit : ∀ T : Finset μ, E.combinedOutput (fun _ => s) q (partialShift3 E T V) =
      (E.ℛ.evalOrZero s (q (some k)) (partialShift3 E T V (some k)) ⊞₂ E.ℛ.evalOrZero s (q none) (V none)) ⊞₂
        coneSum ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.evalOrZero s (q i) (partialShift3 E T V i)) := by
    intro T
    unfold ZeroDensityData2.combinedOutput
    exact (SelectedCoordinateShears.gather_family_has_common_flat_cone E (fun _ => s) q (partialShift3 E T V) hConstantCase2 (hTransformValid T)).eq_box_pair_erase
      (Finset.mem_univ _) (Finset.mem_univ _) hSomeKNeNone
  have hErasedSum : coneSum ((Finset.univ.erase (some k)).erase none)
        (fun i => E.ℛ.evalOrZero s (q i) (partialShift3 E (insert k S) V i)) =
      coneSum ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.evalOrZero s (q i) (partialShift3 E S V i)) := by
    apply MixedLift.finsetBoxSum_congr
    intro i hi
    rcases i with _ | j
    · simp at hi
    · have hjk : j ≠ k := by
        rintro rfl
        simp at hi
      have h1 : partialShift3 E (insert k S) V (some j) = partialShift3 E S V (some j) := by
        by_cases hj : j ∈ S <;> simp [partialShift3, hj, hjk]
      rw [h1]
  have hInsertAtSomeK : partialShift3 E (insert k S) V (some k) = E.addLiftedResidues (V (some k)) (V none) := by
    simp [partialShift3]
  have hUnchangedAtSomeK : partialShift3 E S V (some k) = V (some k) := by
    simp [partialShift3, hk]
  rw [hsplit (insert k S), hsplit S, hErasedSum, hInsertAtSomeK, hUnchangedAtSomeK]
  refine (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _).trans ?_
  refine (ZeroEstimates.dist_add_right_le _ _ _).trans ?_
  have hXY : Uniform2 (pair2 (V (some k)) (V none)) :=
    ZeroEstimates.Field.Quantitative2.LowerBound.CoordinatePairs.nondegenerate_pair_of_ne3 V hV hSomeKNeNone
  have hX' : Uniform2 (E.addLiftedResidues (V (some k)) (V none)) :=
    (hXY.pair_add_function_of_snd (fun y j => (((y j).val : ℕ) : ZMod (q (some k))))).toPaired
  have ht := PairExtension.shift_chain_of_integer_lifts E (hConstantCase2 (some k))
  exact E.ℛ.dist_shift_box_add_of_profile_le hc ht ht (fun _ _ _ => le_rfl) (hConstantCase2 (some k)).2.2.2.2 (hConstantCase2 none).2.2.2.2
    (hConstantCase2 (some k)).2.2.2.2 hXY hX' 1 (Or.inl rfl) (by simpa only [one_mul] using hBaseChange14)

end ZetaTheory.ZeroDensityData2.StepwiseShift

end
