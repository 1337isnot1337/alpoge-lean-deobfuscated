/- Reading edition
Proves that every nondegenerate map into a finite nonempty type can be extended to a
sequence of maps starting at the given map whose finite subfamilies are all jointly
nondegenerate.
-/

module
public import P.PrimeCoordinates.W.WeightedDigitPairApproximation
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
namespace ZeroEstimates.Cone.Helpers5
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem exists_nondegenerate_sequence_from {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) :
    ∃ stages : ℕ → SampleDomain → Γ, stages 0 = E ∧ WeightedDigitApproximation.NondegenerateSequence stages := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  have fr := fun I : Finset CoordSlot => EventMeasure.exists_nondegenerate_disjoint_support Γ I
  choose F J hdisj hunif hCoordinateDependence using fr
  let acc : ℕ → Finset CoordSlot := fun k => Nat.rec I₀ (fun _ A => A ∪ J A) k
  let stages : ℕ → SampleDomain → Γ := fun k => Nat.casesOn k E fun k => F (acc k)
  let Js : ℕ → Finset CoordSlot := fun k => Nat.casesOn k I₀ fun k => J (acc k)
  have hsub : ∀ k, Js k ⊆ acc k := by
    intro k
    cases k with
    | zero => exact subset_rfl
    | succ k => exact Finset.subset_union_right
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k => Finset.subset_union_left
  have hlt : ∀ i j, i < j → Disjoint (Js i) (Js j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj (acc k))
  have hd : ∀ k, DependsOn (stages k) {x | x ∈ Js k} := by
    intro k
    cases k with
    | zero => exact hI₀
    | succ k => exact hCoordinateDependence (acc k)
  have hu : ∀ k, Uniform2 (stages k) := by
    intro k
    cases k with
    | zero => exact hE
    | succ k => exact hunif (acc k)
  refine ⟨stages, rfl, ?_⟩
  intro σ _ _ i
  refine nondegenerate_family_iff.2 ⟨fun α => hu (i α),
    Locality.joint_indep_of_disjoint_supports (I := fun α => Js (i α)) (fun α => hd (i α)) ?_⟩
  intro α β hαβ
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

end ZeroEstimates.Cone.Helpers5
