import RationalAbc.LocalEstimate.SectionTransfer
import RationalAbc.LocalEstimate.ResolutionFiltrations

/-!
# The error in reading a scalar on a weight window

Compare the diagonal action on a sum of vectors with multiplying
each summand by a prescribed scalar. Outside [−T,T) we pay for
the tails. At weight i inside the window, a summand either projects
to zero, projects into the boundary, or already has the right scalar.
The length bound sums two tails and the intersections of each upper
cut with its boundary. We assume the boundary inclusions for all i.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightWindow
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} (G : IntegerResolution M)

-- Project 11 · P.M39329 · lines 15–16
theorem slot_mem {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ slotSubspace A := Iff.rfl
theorem slot_mono {A B : M.Sub Unit} (h : A ≤ B) : slotSubspace A ≤ slotSubspace B := fun _ hw => h hw

-- Project 11 · P.M39429 · lines 15–41
theorem map_high {f : M.toSubmoduleModel.endomorphismAlgebra} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, operatorImage (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ slotSubspace (G.atLeast i)) : f.1 w ∈ slotSubspace S :=
  (G.mapEnd_atLeast f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem map_low {f : M.toSubmoduleModel.endomorphismAlgebra} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, operatorImage (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ slotSubspace (G.below i)) : f.1 w ∈ slotSubspace S :=
  (G.mapEnd_below f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem zero_image (S : M.Sub Unit) : operatorImage (0 : M.toSubmoduleModel.endomorphismAlgebra) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem image_high {i l : ℤ} (h : i ≤ l) : operatorImage (G.π l) ≤ G.atLeast i := le_iSup₂ (f := fun l (_ : l ≥ i) => operatorImage (G.π l)) l h
theorem image_low {i l : ℤ} (h : l < i) : operatorImage (G.π l) ≤ G.below i := le_iSup₂ (f := fun l (_ : l < i) => operatorImage (G.π l)) l h

theorem proj_high (i : ℤ) (w : M.W) : (G.π i).1 w ∈ slotSubspace (G.atLeast i) := image_high G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem proj_annihilates {i : ℤ} {w : M.W} (hw : w ∈ slotSubspace (G.atLeast (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ slotSubspace S :=
  map_high G (fun l hl => by rw [G.orthogonal i l (by omega)]; exact zero_image S) hw

theorem proj_intermediate {i : ℤ} {S : M.Sub Unit} (h₁ : G.below i ≤ S) (h₂ : S ≤ G.below (i + 1)) {w : M.W}
    (hw : w ∈ slotSubspace S) : (G.π i).1 w ∈ slotSubspace S := by
  have : (1 - G.π i).1 w ∈ slotSubspace S := map_low G (fun l hl => by
    rcases eq_or_ne i l with rfl | ne
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact zero_image S
    · rw [sub_mul, one_mul, G.orthogonal i l ne, sub_zero]; exact (image_low G (by omega)).trans h₁) (slot_mono h₂ hw)
  simpa using sub_mem hw this

-- Project 11 · P.M39429 · lines 43–62
theorem partial_columns (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.orthogonal i l h

theorem outside_window (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ slotSubspace (G.atLeast T ⊔ G.below (-T)) := by
  have : (fun _ => w) ∈ (G.atLeast T ⊔ G.below T).1 := by rw [(G.isCompl_atLeast_below T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, h⟩ := Submodule.mem_sup.1 (show (fun _ => w) ∈ (G.atLeast T).1 ⊔ (G.below T).1 from this)
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (map_high G (fun l hl => ?_) (slot_mem.1 hu))
    (map_low G (fun l hl => ?_) (slot_mem.1 hv))
  · rw [sub_mul, one_mul, partial_columns, ite_eq_right (by simp; omega), sub_zero]
    exact (image_high G hl).trans le_sup_left
  · rw [sub_mul, one_mul, partial_columns]
    split_ifs with h
    · rw [sub_self]; exact zero_image _
    · rw [sub_zero]
      exact (image_low G (by simp at h; omega)).trans le_sup_right

-- Project 11 · P.M39429 · lines 64–88
def errorSpace (boundary : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.atLeast T ⊔ G.below (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.atLeast i ⊓ boundary i

variable {boundary : ℤ → M.Sub Unit} {T : ℤ}

theorem mem_errorSpace {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ slotSubspace (boundary i)) : w ∈ slotSubspace (errorSpace G boundary T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ slotSubspace (errorSpace G boundary T) := slot_mono le_sup_left (outside_window G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ slotSubspace (errorSpace G boundary T) := sum_mem fun i hi =>
    slot_mono ((Finset.le_sup (f := fun i => G.atLeast i ⊓ boundary i) hi).trans le_sup_right) ⟨proj_high G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem diagonal_error (h₁ : ∀ i, G.below i ≤ boundary i) (h₂ : ∀ i, boundary i ≤ G.below (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ slotSubspace (G.atLeast (i + 1)) ∨ f j ∈ slotSubspace (boundary i) ∨ b j = c i) :
    (G.diagonal c).1 (∑ j, f j) - ∑ j, b j • f j ∈ slotSubspace (errorSpace G boundary T) := by
  refine mem_errorSpace G fun i hi => ?_
  have e : (G.π i).1 ((G.diagonal c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.mul_diagonal c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (proj_annihilates G hj _)
  · exact Submodule.smul_mem _ _ (proj_intermediate G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

-- Project 11 · P.M39429 · lines 90–96
theorem length_finsetSup {J : Type} (s : Finset J) (A : J → M.Sub Unit) : subspaceLength (s.sup A) ≤ ∑ j ∈ s, subspaceLength (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact dim_bot.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (length_sup_le _ _).trans (add_le_add le_rfl ih)

theorem length_errorSpace : subspaceLength (errorSpace G boundary T) ≤ subspaceLength (G.atLeast T) + subspaceLength (G.below (-T)) + ∑ i ∈ Finset.Ico (-T) T, subspaceLength (G.atLeast i ⊓ boundary i) :=
  (length_sup_le _ _).trans (add_le_add (length_sup_le _ _) (length_finsetSup _ _))

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightWindow
