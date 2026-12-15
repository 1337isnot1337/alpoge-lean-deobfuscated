import RationalAbc.LocalEstimate.ResolutionFiltrations

/-!
# Changing complementary upper spaces

Archive P.M92882. Keep all the lower cuts of an integer resolution,
but replace the upper cuts by an antitone chain of complements.
The new upper cuts have the same lengths as the old ones. In
particular, the successive differences still have finite second
moment and give a second resolution.

If the two resolutions agree below every threshold, the product
of the old projection at a with the new one at b vanishes for b < a.
The last five theorems describe operators whose columns are obtained
by projecting each original column onto the new one with the same
label. These statements assume the specified column formulas. The
construction of operators with prescribed columns is in
`IntegerResolution.assemble`.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter Topology
open scoped BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.IntegerResolution
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} (G : IntegerResolution M) {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem proj_mul_eq_zero_of_image_le {s : Set ℤ} (h : operatorImage f ≤ operatorImage (G.projectOnto s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (operatorImage_le_iff_mul (G.projectOnto_idempotent s)).1 h, ← mul_assoc, IntegerResolution.projectOnto, G.mul_diagonal, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem proj_mul_eq_zero_of_image_le_below {c a : ℤ} (h : operatorImage f ≤ G.below c) (ha : c ≤ a) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_image_le G (h.trans (G.below_eq_image c).le) (by simpa using ha)

theorem proj_mul_eq_zero_of_image_le_atLeast {c a : ℤ} (h : operatorImage f ≤ G.atLeast c) (ha : a < c) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_image_le G (h.trans (G.atLeast_eq_image c).le) (by simpa using ha)

theorem diagonal_stabilizes_atLeast (φ : ℤ → K) (j : ℤ) : Stabilizes (G.diagonal φ) (G.atLeast j) :=
  (G.mapEnd_atLeast _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.diagonal_mul]
    exact (SubmoduleModel.Sub.mapEnd_smul_le _ _ _).trans (G.image_le_atLeast hl))

theorem below_reflected (i : ℤ) : G.reflected.below i = G.atLeast (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.image_le_atLeast (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [IntegerResolution.reflected]))

theorem reflected_proj (i : ℤ) : G.reflected.π (-i - 1) = G.π i := by simp [IntegerResolution.reflected]

theorem reflected_diagonal (φ : ℤ → K) : G.reflected.diagonal φ = G.diagonal fun i => φ (-i - 1) := G.ext_columns fun i => by
  rw [G.diagonal_mul, ← reflected_proj, G.reflected.diagonal_mul]

theorem length_atLeast_sub (i : ℤ) : ValuedSpace.subspaceLength (G.atLeast i) - ValuedSpace.subspaceLength (G.atLeast (i + 1)) = ValuedSpace.subspaceLength (operatorImage (G.π i)) := by
  have := ValuedSpace.operatorRank_add_orthogonal (G.idem i) (G.projectOnto_idempotent (Set.Ici (i + 1)))
    (proj_mul_eq_zero_of_image_le G le_rfl (by simp)) (by rw [G.projectOnto_mul_proj, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.projectOnto_difference i)] at this
  rw [G.atLeast_eq_image, G.atLeast_eq_image, length_operatorImage, length_operatorImage, length_operatorImage, this, add_sub_cancel_right]

/-- Complementarity forces the new chain to have exactly the original length profile. -/
theorem exists_of_same_below {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.below i)) :
    ∃ G' : IntegerResolution M, (∀ i, G'.atLeast i = P i) ∧ ∀ i, G'.below i = G.below i := by
  have sameLength : ∀ i, ValuedSpace.subspaceLength (P i) = ValuedSpace.subspaceLength (G.atLeast i) := fun i => by
    linarith [ValuedSpace.length_add_of_isCompl (c i), ValuedSpace.length_add_of_isCompl (G.isCompl_atLeast_below i)]
  refine IntegerResolution.exists_of_cut_pairs anti G.monotone_below c ?_ ?_ (by simpa only [sameLength, length_atLeast_sub] using G.sq)
  · have lim := CompleteValuedLattice.tendsto_val_iSup (a := fun i => G.atLeast (-i)) fun i j h => G.antitone_atLeast (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.atLeast, G.iSup_atLeast] at lim
    exact ValuedSpace.eq_of_le_of_length_ge le_top
      (le_of_tendsto' lim fun i => (sameLength (-i)).ge.trans (ValuedSpace.length_mono (le_iSup P (-i))))
  · have lim := CompleteValuedLattice.tendsto_val_iInf G.antitone_atLeast
    rw [G.iInf_atLeast, CompleteValuedLattice.val_bot] at lim
    exact CompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto' lim fun i => (ValuedSpace.length_mono (iInf_le P i)).trans (sameLength i).le)

section Pair
variable {G} {G' : IntegerResolution M} (h : ∀ i, G'.below i = G.below i)
include h


variable {u w : M.toSubmoduleModel.endomorphismAlgebra} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem change_left_inv (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.ext_columns fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, diagonal_id h, one_mul]

theorem map_atLeast_change (i : ℤ) : (G.atLeast i).mapEnd u = G'.atLeast i := by
  rw [G.mapEnd_atLeast]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ operatorImage_mul_le _ _) ?_
  rw [hu]
  exact (congrArg operatorImage (diagonal_id (fun i => (h i).symm) l)).ge.trans (operatorImage_mul_le _ _)

theorem change_triangular {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, triangular h hab, zero_mul]

theorem change_diagonal (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, diagonal_id h]

omit hu in
theorem reverse_change_triangular (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := mul_eq_zero G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, triangular (fun i => (h i).symm) hab, mul_zero]
  · rw [G.orthogonal a d hd, zero_mul, zero_mul]
end Pair

end LinearSystems.Coordinates.GaussianGrid.IntegerResolution
end RationalAbcReading.LocalGeometry
end
