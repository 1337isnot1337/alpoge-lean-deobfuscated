/- Reading edition
Proves uniformity and independence of distinct modular coordinates and constructs additive
renamings that shear one coordinate while fixing the other.
-/

module

public import P.PrimeCoordinates.L.LocalProbabilityAndIndependentCouplings
public import P.PrimeCoordinates.F.FiniteIntervalAveragesAndEntropyBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable {q q' : ℕ}

theorem coord_dependsOn_singleton (q l : ℕ) : DependsOn (coord2 q l) (({digitIndex q l} : Finset CoordSlot) : Set CoordSlot) :=
  fun ω ω' h => by simp only [coord2, h (digitIndex q l) (by simp)]

def initialNodeLabel [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (SizedIndex.size (digitIndex q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (finEquivZMod q)
theorem coord_eq_digit_equiv [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : SampleDomain) : coord2 q l ω = initialNodeLabel h l (ω (digitIndex q l)) := rfl

theorem nondegenerate_coord [NeZero q] (h : 2 ≤ q) (l : ℕ) : Uniform2 (coord2 q l) :=
  (nondegenerate_coord_family h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (uniform_fibers_equiv (Equiv.funUnique Unit _))

theorem indep_coord_of_digit_index_ne {l l' : ℕ} (ne : digitIndex q l ≠ digitIndex q' l') : Indep (coord2 q l) (coord2 q' l') :=
  indep_of_disjoint_supports (coord_dependsOn_singleton q l) (coord_dependsOn_singleton q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (hXLoc : ℕ) (q' hYAux2 : ℕ)

def shiftAux (v : ℤ) (ω : SampleDomain) : SampleDomain :=
  Function.update ω (digitIndex q hXLoc) ((initialNodeLabel h hXLoc).symm (coord2 q hXLoc ω - (v * (coord2 q' hYAux2 ω).val : ℤ)))

theorem coord_shear_target (v : ℤ) (ω : SampleDomain) :
    coord2 q hXLoc (shiftAux h hXLoc q' hYAux2 v ω) = coord2 q hXLoc ω - (v * (coord2 q' hYAux2 ω).val : ℤ) := by
  rw [coord_eq_digit_equiv h, shiftAux, Function.update_self, Equiv.apply_symm_apply]
theorem shear_apply_of_ne (v : ℤ) (ω : SampleDomain) {n : CoordSlot} (hn : n ≠ digitIndex q hXLoc) : shiftAux h hXLoc q' hYAux2 v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem shiftAux_zero (ω : SampleDomain) : shiftAux h hXLoc q' hYAux2 0 ω = ω := by
  simp [shiftAux, coord_eq_digit_equiv h]

variable {hXLoc q' hYAux2} (ne : digitIndex q hXLoc ≠ digitIndex q' hYAux2)
include ne
theorem coord_shear_source (v : ℤ) (ω : SampleDomain) : coord2 q' hYAux2 (shiftAux h hXLoc q' hYAux2 v ω) = coord2 q' hYAux2 ω := by
  rw [coord2, shear_apply_of_ne _ _ _ _ _ _ ne.symm, coord2]
theorem shiftAux_add (v v' : ℤ) (ω : SampleDomain) :
    shiftAux h hXLoc q' hYAux2 v (shiftAux h hXLoc q' hYAux2 v' ω) = shiftAux h hXLoc q' hYAux2 (v + v') ω := by
  rw [shiftAux, coord_shear_target, coord_shear_source h ne, shiftAux, Function.update_idem, shiftAux]
  congr 2
  push_cast
  ring

def shearPerm (v : ℤ) : Equiv.Perm SampleDomain where
  toFun := shiftAux h hXLoc q' hYAux2 v
  invFun := shiftAux h hXLoc q' hYAux2 (-v)
  left_inv ω := by rw [shiftAux_add h ne, neg_add_cancel, shiftAux_zero]
  right_inv ω := by rw [shiftAux_add h ne, add_neg_cancel, shiftAux_zero]

theorem renaming_shear_perm (v : ℤ) : Renaming (shearPerm h ne v) {digitIndex q hXLoc, digitIndex q' hYAux2} := by
  refine ⟨fun ω => funext fun n => shear_apply_of_ne _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have hOmegaX : ω (digitIndex q hXLoc) = ω' (digitIndex q hXLoc) := congrFun e ⟨digitIndex q hXLoc, by simp⟩
  have hOmegaY : ω (digitIndex q' hYAux2) = ω' (digitIndex q' hYAux2) := congrFun e ⟨digitIndex q' hYAux2, by simp⟩
  change shiftAux h hXLoc q' hYAux2 v ω n = shiftAux h hXLoc q' hYAux2 v ω' n
  by_cases hn : n.1 = digitIndex q hXLoc
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [shiftAux, Function.update_self, coord2, hOmegaX, hOmegaY]
  · rw [shear_apply_of_ne _ _ _ _ _ _ hn, shear_apply_of_ne _ _ _ _ _ _ hn]
    exact congrFun e n

def shearRenaming (v : ℤ) : RenamingGroup := ⟨shearPerm h ne v, _, renaming_shear_perm h ne v⟩
theorem shear_renaming_add (v v' : ℤ) : shearRenaming h ne (v + v') = shearRenaming h ne v * shearRenaming h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (shiftAux_add h ne v v' ω).symm)
theorem rename_shear_target (v : ℤ) :
    rename2 (shearRenaming h ne v) (coord2 q hXLoc) = fun ω => coord2 q hXLoc ω + (v * (coord2 q' hYAux2 ω).val : ℤ) :=
  funext fun ω => (coord_shear_target h hXLoc q' hYAux2 (-v) ω).trans (by push_cast; ring)
theorem rename_shear_source (v : ℤ) : rename2 (shearRenaming h ne v) (coord2 q' hYAux2) = coord2 q' hYAux2 :=
  funext fun ω => coord_shear_source h ne (-v) ω
end Shift

end AuxiliaryTheory.PrimeCoordinates.FiniteProbability
