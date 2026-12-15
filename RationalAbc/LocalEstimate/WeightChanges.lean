import RationalAbc.LocalEstimate.WeightPairs
import RationalAbc.LocalEstimate.FrameChanges

/-!
# Changes of coordinates preserving weights

Archive P.M18057. A shear at a preserves a grading if its direction
after deleting coordinate a is supported on coordinates of weight k(a).
On every other weight space the shear acts as the identity. Multiplying
one coordinate by a unit preserves every grading because it preserves
which coordinates vanish.

Transpositions need not preserve a given grading. Their role in the
last argument is to realize any two distinct coordinate vectors as
the first two members of a frame.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter
namespace LinearSystems.Coordinates.GaussianGrid

variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : BlockFrame p m}

theorem mem_weightSpace_iff {c : ℤ} {v : BlockVector p m} : v ∈ weightSpace p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem mem_frameImage_iff {N : BlockSubmodule p m} {v : BlockVector p m} : v ∈ BlockFrame.image g N ↔ g.1.symm v ∈ N := Submodule.mem_map_equiv _

theorem frameImage_eq {N N' : BlockSubmodule p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : BlockFrame.image g N = N' :=
  Submodule.ext fun v => by rw [mem_frameImage_iff, ← h, LinearEquiv.apply_symm_apply]

theorem frameImage_span (g : BlockFrame p m) (v : BlockVector p m) : BlockFrame.image g (vectorSpan v) = vectorSpan (g.1 v) := by
  rw [BlockFrame.image, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem frameVector_identity (l : ℕ) : frameVector (1 : BlockFrame p m) l = basisVector l := rfl
theorem BlockFrame.mul_apply_vector (g g' : BlockFrame p m) (v : BlockVector p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem CarriesWeights.mul {g' : BlockFrame p m} {k'' : ℕ →₀ ℤ} (h : CarriesWeights g k' k'') (h' : CarriesWeights g' k k') : CarriesWeights (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, BlockFrame.image, BlockFrame.image, BlockFrame.image, ← Submodule.map_comp] <;> rfl
theorem gradedBy_of_le_weightSpace {N : BlockSubmodule p m} {c : ℤ} (h : N ≤ weightSpace p m k c) : GradedBy k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem shear_pivot_vector (a : ℕ) (u : BlockVector p m) : (BlockFrame.shear a u).1 (basisVector a) = basisVector a + u.erase a := by
  rw [BlockFrame.shear_apply, basisVector, Finsupp.single_eq_same, one_smul]
theorem shear_fixes_of_zero {a : ℕ} (u : BlockVector p m) {v : BlockVector p m} (h : v a = 0) : (BlockFrame.shear a u).1 v = v := by
  rw [BlockFrame.shear_apply, h, zero_smul, add_zero]
theorem shear_fixes_other_basis {a l : ℕ} (u : BlockVector p m) (h : l ≠ a) : (BlockFrame.shear a u).1 (basisVector l) = basisVector l :=
  shear_fixes_of_zero u (Finsupp.single_eq_of_ne h.symm)
theorem shear_pivot_coordinate (a : ℕ) (u v : BlockVector p m) : (BlockFrame.shear a u).1 v a = v a := by simp [BlockFrame.shear_apply]
theorem shear_preserves_weights {a : ℕ} {u : BlockVector p m} (h : u.erase a ∈ weightSpace p m k (k a)) : CarriesWeights (BlockFrame.shear a u) k k := fun c =>
  frameImage_eq fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [BlockFrame.shear_apply, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [shear_fixes_of_zero u ((shear_pivot_coordinate a u v).symm.trans (mem_weightSpace_iff.1 H a ne))] at H
      · rwa [shear_fixes_of_zero u (mem_weightSpace_iff.1 H a ne)]

def scaleCoordinate (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : BlockFrame p m :=
  FiniteFrames.rankOneChange (Finsupp.lapply b) ((u.1 - 1) • basisVector b) (by simp [basisVector])
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem scaleCoordinate_apply (v : BlockVector p m) : (scaleCoordinate b u).1 v = v + v b • (u.1 - 1) • basisVector b := FiniteFrames.rankOneChange_apply _ _ v
theorem scaleCoordinate_pivot (v : BlockVector p m) : (scaleCoordinate b u).1 v b = u * v b := by
  simp [scaleCoordinate_apply, basisVector, sub_mul, mul_comm (v b)]
theorem scaleCoordinate_other (h : l ≠ b) (v : BlockVector p m) : (scaleCoordinate b u).1 v l = v l := by
  simp [scaleCoordinate_apply, basisVector, Finsupp.single_eq_of_ne h]
theorem scaleCoordinate_basis : (scaleCoordinate b u).1 (basisVector b) = u.1 • basisVector b := by
  rw [scaleCoordinate_apply, basisVector, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem scaleCoordinate_other_basis (h : l ≠ b) : (scaleCoordinate b u).1 (basisVector l) = basisVector l := by
  rw [scaleCoordinate_apply, basisVector, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem scaleCoordinate_zero_iff (v : BlockVector p m) (l : ℕ) : (scaleCoordinate b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [scaleCoordinate_pivot, Units.mul_right_eq_zero]
  · rw [scaleCoordinate_other u h]
theorem scaleCoordinate_preserves_weights (b : ℕ) (k : ℕ →₀ ℤ) : CarriesWeights (scaleCoordinate b u) k k := fun _ =>
  frameImage_eq fun v => by simp only [mem_weightSpace_iff, scaleCoordinate_zero_iff]

def transposeCoordinates (p m a b : ℕ) : BlockFrame p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem transposeCoordinates_basis (a b l : ℕ) : (transposeCoordinates p m a b).1 (basisVector l) = basisVector (Equiv.swap a b l) := Finsupp.domLCongr_single ..

theorem exists_frame_two_coordinates (h : a ≠ b) : ∃ g : BlockFrame p m, frameVector g 0 = basisVector a ∧ frameVector g 1 = basisVector b := by
  refine ⟨transposeCoordinates p m 0 a * transposeCoordinates p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [frameVector, BlockFrame.mul_apply_vector, transposeCoordinates_basis, Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, transposeCoordinates_basis,
      Equiv.swap_apply_left]
  · rw [frameVector, BlockFrame.mul_apply_vector, transposeCoordinates_basis, Equiv.swap_apply_left, transposeCoordinates_basis, Equiv.swap_apply_self]

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
