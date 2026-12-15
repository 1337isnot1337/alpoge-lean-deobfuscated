/- Reading edition
Establishes independence of modular coordinates at distinct indices and constructs
additive shear renamings that translate one coordinate while preserving the other.
-/

module

public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.M.ModularAveragesAndIntervalErrorBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable {q q' : ℕ}

theorem coord_dependsOn_singleton (q l : ℕ) :
    DependsOn (coord2 q l) (({digitIndex q l} : Finset CoordSlot) : Set CoordSlot) := fun ω ω' e =>
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q)) (e _ (by simp))

def initialNodeLabel [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (SizedIndex.size (digitIndex q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (finEquivZMod q)
theorem coord_eq_digit_equiv [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : SampleDomain) :
    coord2 q l ω = initialNodeLabel h l (ω (digitIndex q l)) := rfl

theorem nondegenerate_coord [NeZero q] (h : 2 ≤ q) (l : ℕ) : Uniform2 (coord2 q l) :=
  Locality.nondegenerate_of_copySupport_card (singleton_copySupport_is_coord h l)
    ((Locality.card_singleton_coordinates h l).trans (ZMod.card q).symm)

theorem indep_coord_of_digit_index_ne {l l' : ℕ} (ne : digitIndex q l ≠ digitIndex q' l') : Indep (coord2 q l) (coord2 q' l') :=
  indep_of_disjoint_supports (coord_dependsOn_singleton q l) (coord_dependsOn_singleton q' l') (Finset.disjoint_singleton.2 ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (firstIndex : ℕ) (q' secondIndex : ℕ)

def shear (v : ℤ) (ω : SampleDomain) : SampleDomain :=
  Function.update ω (digitIndex q firstIndex) ((initialNodeLabel h firstIndex).symm (coord2 q firstIndex ω - (v * (coord2 q' secondIndex ω).val : ℤ)))

theorem coord_shear_target (v : ℤ) (ω : SampleDomain) :
    coord2 q firstIndex (shear h firstIndex q' secondIndex v ω) = coord2 q firstIndex ω - (v * (coord2 q' secondIndex ω).val : ℤ) := by
  simp [shear, coord_eq_digit_equiv h]

theorem shear_apply_of_ne (v : ℤ) (ω : SampleDomain) {n : CoordSlot} (hn : n ≠ digitIndex q firstIndex) :
    shear h firstIndex q' secondIndex v ω n = ω n := Function.update_of_ne hn _ _

theorem shear_zero (ω : SampleDomain) : shear h firstIndex q' secondIndex 0 ω = ω := by simp [shear, coord_eq_digit_equiv h]

variable {firstIndex q' secondIndex} (ne : digitIndex q firstIndex ≠ digitIndex q' secondIndex)
include ne
theorem coord_shear_source (v : ℤ) (ω : SampleDomain) : coord2 q' secondIndex (shear h firstIndex q' secondIndex v ω) = coord2 q' secondIndex ω :=
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q')) (shear_apply_of_ne h firstIndex q' secondIndex v ω (Ne.symm ne))

theorem shear_shear (v v' : ℤ) (ω : SampleDomain) :
    shear h firstIndex q' secondIndex v (shear h firstIndex q' secondIndex v' ω) = shear h firstIndex q' secondIndex (v + v') ω := by
  have hX := coord_shear_target h firstIndex q' secondIndex v' ω
  have hY := coord_shear_source h ne v' ω
  unfold shear at *
  rw [Function.update_idem, hX, hY]
  exact congrArg (fun x => Function.update ω (digitIndex q firstIndex) ((initialNodeLabel h firstIndex).symm x)) (by push_cast; ring)

def shearPerm (v : ℤ) : Equiv.Perm SampleDomain where
  toFun := shear h firstIndex q' secondIndex v
  invFun := shear h firstIndex q' secondIndex (-v)
  left_inv ω := by rw [shear_shear h ne, neg_add_cancel, shear_zero]
  right_inv ω := by rw [shear_shear h ne, add_neg_cancel, shear_zero]

theorem renaming_shear_perm (v : ℤ) : Renaming (shearPerm h ne v) {digitIndex q firstIndex, digitIndex q' secondIndex} := by
  refine ⟨fun ω => funext fun n => shear_apply_of_ne h firstIndex q' secondIndex v ω fun e => n.2 (by simp [e]),
    fun ω ω' e => ?_⟩
  have hCoordQEq := coord_dependsOn_singleton q firstIndex fun n hn => congrFun e ⟨n, by simp_all⟩
  have hCoordQPrimeEq := coord_dependsOn_singleton q' secondIndex fun n hn => congrFun e ⟨n, by simp_all⟩
  refine funext fun ⟨n, hn⟩ => show shear h firstIndex q' secondIndex v ω n = shear h firstIndex q' secondIndex v ω' n from ?_
  by_cases hx : n = digitIndex q firstIndex
  · subst hx; simp [shear, hCoordQEq, hCoordQPrimeEq]
  · simp only [shear_apply_of_ne h firstIndex q' secondIndex v _ hx, congrFun e ⟨n, hn⟩]

def shearRenaming (v : ℤ) : RenamingGroup := ⟨shearPerm h ne v, _, renaming_shear_perm h ne v⟩
theorem shear_renaming_add (v v' : ℤ) : shearRenaming h ne (v + v') = shearRenaming h ne v * shearRenaming h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (shear_shear h ne v v' ω).symm)

theorem rename_shear_target (v : ℤ) :
    rename2 (shearRenaming h ne v) (coord2 q firstIndex) = fun ω => coord2 q firstIndex ω + (v * (coord2 q' secondIndex ω).val : ℤ) :=
  funext fun ω => (coord_shear_target h firstIndex q' secondIndex (-v) ω).trans (by push_cast; ring)

theorem rename_shear_source (v : ℤ) : rename2 (shearRenaming h ne v) (coord2 q' secondIndex) = coord2 q' secondIndex :=
  funext fun ω => coord_shear_source h ne (-v) ω

end Shift

end AuxiliaryTheory.PrimeCoordinates.FiniteProbability
