/- Reading edition
Shows the reduced partition element of a box variable equals the sum of the reduced
partition elements of its lower restriction and sheared upper part.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.ZeroEstimates.I.IndependenceTransferUnderDeterminedMaps
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

theorem reduce_partition_split {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]
    (e : PairDecomposition Pl Rest σ) {N : σ → ℕ} [∀ α, NeZero (N α)] (P : Nat.Primes) (v : ℤ) (Z : SampleDomain → Box N)
    (hDataZ : Uniform2 Z) :
    w.A.restrictValue P (partitionValue w.A.toEquivariantModel (restrictLower e Z)) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel (shearedUpper e v Z)) =
      w.A.restrictValue P (partitionValue w.A.toEquivariantModel Z) := by
  classical
  have hLeftNonzeroExcluded : ∀ (π : Pl) (i : Fin 2), i ≠ 0 → ¬ e.IsUpperIndex (e (Sum.inl (π, i))) := by
    rintro π i hi ⟨π', h⟩
    have h' := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hi h'.2.symm
  have hRightExcluded : ∀ j : Rest, ¬ e.IsUpperIndex (e (Sum.inr j)) := by
    rintro j ⟨π', h⟩
    exact Sum.inl_ne_inr (e.injective h)
  have hOutside3 : ∀ x : Pl ⊕ Rest, ¬ e.IsUpperIndex (lowerIndex e x) := by
    rintro (π | j)
    · exact hLeftNonzeroExcluded π 1 (by decide)
    · exact hRightExcluded j
  have hY : Uniform2 ((e.shearMatrix v) ∘ Z) := AuxiliaryTheory.PrimeCoordinates.Uniform2.comp hDataZ (e.shear_matrix_balanced v)
  have hT := ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := fun α o => (e.shearMatrix v) (Z o) α)).1 hY).2
  have hMaskedInput := ZeroEstimates.indep_families_of_coordinatewise hT
    (A := fun α o => if e.IsUpperIndex α then (0 : ZMod (N α)) else (e.shearMatrix v) (Z o) α)
    (B := fun α o => if e.IsUpperIndex α then (e.shearMatrix v) (Z o) α else (0 : ZMod (N α)))
    (fun α o o' h => by simp only [h])
    (fun α o o' h => by simp only [h])
    (fun α => by
      by_cases hα : e.IsUpperIndex α
      · simp only [hα, if_true]
        exact ZeroEstimates.indep_const_unit 0 (hT.1 α)
      · simp only [hα, if_false]
        exact (ZeroEstimates.indep_const_unit 0 (hT.1 α)).symm)
  have hComponentsIndep : AuxiliaryTheory.PrimeCoordinates.Indep (restrictLower e Z) (shearedUpper e v Z) := by
    refine hMaskedInput.mono ?_ ?_
    · intro o o' h
      funext x
      have hx := congrFun h (lowerIndex e x)
      simp only [hOutside3 x, if_false] at hx
      show Z o (lowerIndex e x) = Z o' (lowerIndex e x)
      rw [← e.shear_matrix_of_not_upper v (Z o) _ (hOutside3 x), ← e.shear_matrix_of_not_upper v (Z o') _ (hOutside3 x)]
      exact hx
    · intro o o' h
      funext π
      have hx := congrFun h (e.up π)
      simp only [show e.IsUpperIndex (e.up π) from ⟨π, rfl⟩, if_true] at hx
      exact hx
  have hPairDeterminedByZ : AuxiliaryTheory.PrimeCoordinates.determinedBy (AuxiliaryTheory.PrimeCoordinates.pair2 (restrictLower e Z) (shearedUpper e v Z)) Z := by
    intro o o' h
    exact Prod.ext (show restrictLower e Z o = restrictLower e Z o' by unfold restrictLower; rw [h])
      (show shearedUpper e v Z o = shearedUpper e v Z o' by unfold shearedUpper; rw [h])
  have hZDeterminedByPair : AuxiliaryTheory.PrimeCoordinates.determinedBy Z (AuxiliaryTheory.PrimeCoordinates.pair2 (restrictLower e Z) (shearedUpper e v Z)) := by
    intro o o' h
    have h1 : restrictLower e Z o = restrictLower e Z o' := congrArg Prod.fst h
    have h2 : shearedUpper e v Z o = shearedUpper e v Z o' := congrArg Prod.snd h
    apply (e.shearMatrix v).injective
    funext α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        exact congrFun h2 π
      · rw [e.shear_matrix_of_not_upper v (Z o) _ (hLeftNonzeroExcluded π i hi), e.shear_matrix_of_not_upper v (Z o') _ (hLeftNonzeroExcluded π i hi)]
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        exact congrFun h1 (Sum.inl π)
    · rw [e.shear_matrix_of_not_upper v (Z o) _ (hRightExcluded j), e.shear_matrix_of_not_upper v (Z o') _ (hRightExcluded j)]
      exact congrFun h1 (Sum.inr j)
  rw [AuxiliaryTheory.PrimeCoordinates.reduce_partitionElement P hComponentsIndep.1, AuxiliaryTheory.PrimeCoordinates.reduce_partitionElement P hComponentsIndep.2.1, AuxiliaryTheory.PrimeCoordinates.reduce_partitionElement P hDataZ.1,
    ← (AuxiliaryTheory.PrimeCoordinates.partitionElement_pair_of_indep (W := w.A.res P) hComponentsIndep).1]
  exact AuxiliaryTheory.PrimeCoordinates.partitionElement_eq_of_refines hPairDeterminedByZ hZDeterminedByPair

end ZetaTheory.IsAdmissibleZeta
