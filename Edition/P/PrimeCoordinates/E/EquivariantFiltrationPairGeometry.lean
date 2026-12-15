/- Reading edition
Studies pairs of filtration families indexed by vectors and admissible forms, equivariant
under finitary GL. Derives opposition, Gram values, compatibility symmetry and limits of
averaged coordinate classes from realizing group actions.
-/

module

public import P.PrimeCoordinates.S.SwapSymmetricSequencesAndTheirCenters
public import P.PrimeCoordinates.F.FinitaryGLOnFiniteSequences
import P.PrimeCoordinates.F.FrameMatricesForProjectiveForms
import P.PrimeCoordinates.P.PartialBoxSumsAndRunningMeans
import P.Auxiliary.O.OrthogonalBoxCommutation
import P.Filtrations.O.OppositePairBoxCompatibility
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K}
structure EquivariantFiltrationPair (a : GroupAction2 (finitaryGL p) M) where
  F : CoordSpace p → M.F
  H : CoordDual p → M.F
  F_equivariant2 : ∀ (g : finitaryGL p) d, d ≠ 0 → a.toFiltration3 g (F d) = F (g.1 d)
  H_equivariant : ∀ (g : finitaryGL p) φ, IsAdmissibleForm p φ → a.toFiltration3 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul_weight : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul_weight : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).mean2 = 0
  of_equiv2 : Filtration2.IsOpposite (F (e p 0)) (H (coordForm2 p 0))
  gram_F_F_eq_zero : pairing2 (F (e p 0)) (F (e p 1)) = 0
  gram_F_H_eq_zero : pairing2 (F (e p 0)) (H (coordForm2 p 1)) = 0
  gram_H_H_eq_zero : pairing2 (H (coordForm2 p 0)) (H (coordForm2 p 1)) = 0
  F_add_box_eq : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  H_add_box_eq : H (coordForm2 p 0 + coordForm2 p 1) ⊞₂ H (coordForm2 p 1) = H (coordForm2 p 0) ⊞₂ H (coordForm2 p 1)
structure VectorFiltrationSystem (a : GroupAction2 (finitaryGL p) M) where
  F : CoordSpace p → M.F
  F_equivariant2 : ∀ (g : finitaryGL p) d, d ≠ 0 → a.toFiltration3 g (F d) = F (g.1 d)
  F_smul_weight : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).mean2 = 0
  gram_F_F_eq_zero : pairing2 (F (e p 0)) (F (e p 1)) = 0
  F_add_box_eq : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
namespace EquivariantFiltrationPair
abbrev f (X : EquivariantFiltrationPair a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : EquivariantFiltrationPair a) (i : ℕ) : M.F := X.H (coordForm2 p i)
abbrev cancelsAt (X : EquivariantFiltrationPair a) (i : ℕ) (z : M.F) : Prop := Filtration2.CancelsOnSteps (X.f i) (X.h i) z
def Eqv (X Y : EquivariantFiltrationPair a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def Compatible3 (X Y : EquivariantFiltrationPair a) : Prop :=
  Y.cancelsAt 0 (X.f 0) ∧ Y.cancelsAt 0 (X.h 0) ∧ Y.cancelsAt 0 (X.f 1) ∧ Y.cancelsAt 0 (X.h 1)
def coordinateSetoid (X : EquivariantFiltrationPair a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (projectiveVector s) ⊞₂ X.H
    (projectiveForm2 s))
abbrev pairing4 (X Y : EquivariantFiltrationPair a) : ℝ := pairing2 (X.f 0) (Y.f 0)
def V (X : EquivariantFiltrationPair a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : EquivariantFiltrationPair a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : EquivariantFiltrationPair a}

section PairingTheory
open FrameGeometry
variable {u v : CoordSpace p} {φ ψ : CoordDual p}
private theorem action_f (X : EquivariantFiltrationPair a) (g : finitaryGL p) (i : ℕ) : a.toFiltration3 g (X.f i) = X.F (g.1 (e p i)) :=
  X.F_equivariant2 g _ (e_ne_zero2 i)

private theorem action_h (X : EquivariantFiltrationPair a) (g : finitaryGL p) (i : ℕ) : a.toFiltration3 g (X.h i) = X.H (dualAction g (coordForm2 p
    i)) :=
  X.H_equivariant g _ (admissible_coordForm i)

private structure IsTransportedPair (a : GroupAction2 (finitaryGL p) M) (g : finitaryGL p) (u v : CoordSpace p) (φ ψ : CoordDual p) : Prop where
  f₀ : ∀ X : EquivariantFiltrationPair a, X.F u = a.toFiltration3 g (X.f 0)
  f₁ : ∀ X : EquivariantFiltrationPair a, X.F v = a.toFiltration3 g (X.f 1)
  h₀ : ∀ X : EquivariantFiltrationPair a, X.H φ = a.toFiltration3 g (X.h 0)
  h₁ : ∀ X : EquivariantFiltrationPair a, X.H ψ = a.toFiltration3 g (X.h 1)
private theorem exists_action_realizing_frame (a : GroupAction2 (finitaryGL p) M) (h : Frame2 u v φ ψ) : ∃ g, IsTransportedPair a g u v φ ψ := by
  have h₁ := inv_ne_zero h.hPhiNe5
  have h₂ := inv_ne_zero h.hPsiNe
  obtain ⟨g, hgSpec, g1, hFrameSpec, hTorsionCompat⟩ := Frame2.exists_finitaryGL_of_normalized (u := u) (v := v) (φ := (φ u)⁻¹ • φ) (ψ := (ψ v)⁻¹ •
    ψ)
    ⟨h.integrableShift.smul h₁, h.integrablePt.smul h₂, by simp [h.hPhiNe5], by simp [h.hPsiNe], by simp [h.eq₁], by simp
      [h.eq₂]⟩
    (by simp [h.hPhiNe5]) (by simp [h.hPsiNe])
  exact ⟨g, ⟨fun X => by rw [action_f, hgSpec], fun X => by rw [action_f, g1],
    fun X => by rw [action_h, hFrameSpec, X.H_smul_weight _ _ h₁], fun X => by rw [action_h, hTorsionCompat, X.H_smul_weight _ _ h₂]⟩⟩

private theorem gram_action (g : finitaryGL p) (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y :=
  gram_mapFiltration _ _ x y

private theorem exists_action_realizing_vector (a : GroupAction2 (finitaryGL p) M) (hu : u ≠ 0) : ∃ g, ∀ X : EquivariantFiltrationPair a, X.F u = a.toFiltration3 g
    (X.f 0) := by
  obtain ⟨v, φ, ψ, fr⟩ := exists_frame_of_vector_ne_zero hu
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  exact ⟨g, hg.f₀⟩

private theorem exists_action_realizing_form (a : GroupAction2 (finitaryGL p) M) (hφ : IsAdmissibleForm p φ) :
    ∃ g, ∀ X : EquivariantFiltrationPair a, X.H φ = a.toFiltration3 g (X.h 0) := by
  obtain ⟨u, v, ψ, fr⟩ := exists_frame_of_admissible_form hφ
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  exact ⟨g, hg.h₀⟩

private theorem exists_action_realizing_pair (a : GroupAction2 (finitaryGL p) M) (hφ : IsAdmissibleForm p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : EquivariantFiltrationPair a, X.F u = a.toFiltration3 g (X.f 0) ∧ X.H φ = a.toFiltration3 g (X.h 0) := by
  obtain ⟨v, ψ, fr⟩ := exists_frame_of_eval_ne_zero hφ h
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  exact ⟨g, fun X => ⟨hg.f₀ X, hg.h₀ X⟩⟩

end PairingTheory
open FrameGeometry

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, hg⟩ := exists_action_realizing_vector a hd
  rw [hg X, hg Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : IsAdmissibleForm p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, hg⟩ := exists_action_realizing_form a hφ
  rw [hg X, hg Y, h.2]

theorem filtration_compatible (X : EquivariantFiltrationPair a) {d φ} (hφ : IsAdmissibleForm p φ) (h : φ d ≠ 0) : Filtration2.IsOpposite (X.F d) (X.H φ) := by
  obtain ⟨g, hg⟩ := exists_action_realizing_pair a hφ h
  rw [(hg X).1, (hg X).2]
  exact (isoTransfer_equiv _ _).mpr X.of_equiv2

theorem degree_norm_embed (X : EquivariantFiltrationPair a) {d} (hd : d ≠ 0) : (X.F d).mean2 = 0 := by
  obtain ⟨g, hg⟩ := exists_action_realizing_vector a hd
  rw [hg X]
  exact (firstMoment_mapFiltration _ _ _).trans X.mean

theorem firstMoment_H_eq_zero (X : EquivariantFiltrationPair a) {φ} (hφ : IsAdmissibleForm p φ) : (X.H φ).mean2 = 0 := by
  obtain ⟨g, hg⟩ := exists_action_realizing_form a hφ
  rw [hg X]
  exact (firstMoment_mapFiltration _ _ _).trans (by rw [X.of_equiv2.mean2, X.mean, neg_zero])

theorem norm_from_zero_filtration_eq (X : EquivariantFiltrationPair a) {d} (hd : d ≠ 0) : norm2 (X.F d) = norm2 (X.f 0) := by
  obtain ⟨g, hg⟩ := exists_action_realizing_vector a hd
  rw [hg X]
  exact norm_mapFiltration _ _ _

theorem norm_H_eq (X : EquivariantFiltrationPair a) {φ} (hφ : IsAdmissibleForm p φ) : norm2 (X.H φ) = norm2 (X.f 0) := by
  obtain ⟨g, hg⟩ := exists_action_realizing_form a hφ
  rw [hg X]
  exact (norm_mapFiltration _ _ _).trans X.of_equiv2.norm_eq2

private theorem coordForm_basis_ne_zero (j : ℕ) : coordForm2 p j (e p j) ≠ 0 := (frameMatrix_coord (Nat.succ_ne_self j).symm).hPhiNe5

private theorem f_h_opposite (X : EquivariantFiltrationPair a) (j : ℕ) : Filtration2.IsOpposite (X.f j) (X.h j) := X.filtration_compatible (admissible_coordForm j)
    (coordForm_basis_ne_zero j)

private theorem gram_distinct_basis_zero (X : EquivariantFiltrationPair a) {i j : ℕ} (h : i ≠ j) :
    pairing2 (X.F (e p i)) (X.F (e p j)) = 0 ∧ pairing2 (X.H (coordForm2 p i)) (X.H (coordForm2 p j)) = 0 := by
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a (frameMatrix_coord (p := p) h)
  rw [hg.f₀ X, hg.f₁ X, hg.h₀ X, hg.h₁ X, gram_action, gram_action]
  exact ⟨X.gram_F_F_eq_zero, X.gram_H_H_eq_zero⟩

private theorem gram_f_one_h_zero (X : EquivariantFiltrationPair a) : pairing2 (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a (frameMatrix_coord one_ne_zero)
  rw [f, h, hg.f₀ X, hg.h₁ X, gram_action]
  exact X.gram_F_H_eq_zero

theorem compatible_refl (X : EquivariantFiltrationPair a) : Compatible3 X X :=
  ⟨X.of_equiv2.compatible_left, X.of_equiv2.compatible_right,
    (X.of_equiv2.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_comm, X.gram_F_F_eq_zero, gram_f_one_h_zero, add_zero]),
    (X.of_equiv2.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_comm, X.gram_F_H_eq_zero, inner_comm, X.gram_H_H_eq_zero, add_zero])⟩

private theorem Compatible3.cancelsOnSteps_frame (h : Compatible3 X Y) {u v φ ψ} (fr : Frame2 u v φ ψ) :
    Filtration2.CancelsOnSteps (Y.F u) (Y.H φ) (X.F u) ∧ Filtration2.CancelsOnSteps (Y.F u) (Y.H φ) (X.H φ) ∧
      Filtration2.CancelsOnSteps (Y.F u) (Y.H φ) (X.F v) ∧ Filtration2.CancelsOnSteps (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  rw [hg.f₀ X, hg.f₀ Y, hg.h₀ X, hg.h₀ Y, hg.f₁ X, hg.h₁ X]
  exact ⟨(mapFiltration_cancelsOnSteps_iff _ _).2 h.1, (mapFiltration_cancelsOnSteps_iff _ _).2 h.2.1, (mapFiltration_cancelsOnSteps_iff _ _).2 h.2.2.1, (mapFiltration_cancelsOnSteps_iff
    _ _).2 h.2.2.2⟩

theorem Compatible3.symm (h : Compatible3 X Y) : Compatible3 Y X := by
  have h' := h.cancelsOnSteps_frame (frameMatrix_coord (p := p) (one_ne_zero (α := ℕ)))
  have k := cancelsOnSteps_swap_opposite_pairs X.of_equiv2 Y.of_equiv2 h.1 h.2.1
  have k' := cancelsOnSteps_swap_opposite_pairs X.of_equiv2 (f_h_opposite Y 1) h'.2.2.1 h'.2.2.2
  exact ⟨k.1, k.2, k'.1, k'.2⟩

theorem Compatible3.congr {X' Y'} (h : Compatible3 X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Compatible3 X' Y' := by
  have f1 : X'.f 1 = X.f 1 := (hX.F (e_ne_zero2 1)).symm
  have h1 : X'.h 1 = X.h 1 := (hX.H (admissible_coordForm 1)).symm
  rw [Compatible3, cancelsAt, cancelsAt, cancelsAt, cancelsAt, ← hX.1, ← hX.2, ← hY.1, ← hY.2, f1, h1]
  exact h

theorem Compatible3.cancelsOnSteps_F (h : Compatible3 X Y) {d φ v} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) (hWitness : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : Filtration2.CancelsOnSteps (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨ψ, fr⟩ := exists_frame_second_form hφ hd hWitness hf
    exact (h.cancelsOnSteps_frame fr).2.2.1
  · obtain ⟨w, ψ, fr⟩ := exists_frame_of_eval_ne_zero hφ hd
    rw [X.F_smul_weight c d (by rintro rfl; exact hWitness (zero_smul _ d))]
    exact (h.cancelsOnSteps_frame fr).1

theorem Compatible3.cancelsOnSteps_H (h : Compatible3 X Y) {d φ ψ} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) (hψ : IsAdmissibleForm p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : Filtration2.CancelsOnSteps (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨v, fr⟩ := exists_frame_second_vector hφ hd hψ hf
    exact (h.cancelsOnSteps_frame fr).2.2.2
  · obtain ⟨w, ψ, fr⟩ := exists_frame_of_eval_ne_zero hφ hd
    rw [X.H_smul_weight c φ (by rintro rfl; exact hψ.1 (zero_smul _ φ))]
    exact (h.cancelsOnSteps_frame fr).2.1

theorem partialBoxSum_norm_sq (X : EquivariantFiltrationPair a) (ι : ℕ ↪ ℕ) (n) :
    norm2 (partialBoxSum (fun i => X.f (ι i)) n) ^ 2 = norm2 (X.f 0) ^ 2 * n ∧
      norm2 (partialBoxSum (fun i => X.h (ι i)) n) ^ 2 = norm2 (X.f 0) ^ 2 * n := by
  have hi : ∀ {i k : ℕ}, i < k → ι k ≠ ι i := fun h => ι.injective.ne h.ne'
  exact ⟨norm_partialBoxSum_sq (x' := fun i => X.h (ι i)) (fun i => f_h_opposite X _) (fun i => X.norm_from_zero_filtration_eq (e_ne_zero2
    _))
      (fun i k hk => ⟨(f_h_opposite X _).admissible_of_choice ((compatible_refl X).cancelsOnSteps_F (admissible_coordForm _) (coordForm_basis_ne_zero _) (e_ne_zero2
        _)
        (.inl (frameMatrix_coord (hi hk)).eq₁)), (gram_distinct_basis_zero X (hi hk)).1⟩) n,
    norm_partialBoxSum_sq (x' := fun i => X.f (ι i)) (fun i => (f_h_opposite X _).symm) (fun i => X.norm_H_eq
      (admissible_coordForm _))
      (fun i k hk => ⟨(f_h_opposite X _).symm.admissible_of_choice ((compatible_refl X).cancelsOnSteps_H (admissible_coordForm _) (coordForm_basis_ne_zero _)
        (admissible_coordForm _) (.inl (frameMatrix_coord (hi hk).symm).eq₁)).symm, (gram_distinct_basis_zero X (hi hk)).2⟩) n⟩

private theorem cross_gram_nonpos (X Y : EquivariantFiltrationPair a) : (pairing2 (X.f 1) (Y.f 0) ≤ 0 ∧ pairing2 (X.f 1) (Y.h 0) ≤ 0) ∧
    pairing2 (X.h 1) (Y.f 0) ≤ 0 ∧ pairing2 (X.h 1) (Y.h 0) ≤ 0 := by
  have mv := fun i : ℕ => exists_action_realizing_frame a (frameMatrix_coord (p := p) (j := succEmbedding i) (Nat.succ_ne_zero i).symm)
  have b := partialBoxSum_norm_sq X succEmbedding
  have go := fun (x : ℕ → M.F) ξ (hb : ∀ n : ℕ, norm2 (partialBoxSum x n) ^ 2 = norm2 (X.f 0) ^ 2 * n)
    (he : ∀ i, pairing2 (x i) ξ = pairing2 (x 0) ξ) => inner_lower_bound_nonpos_of_growth (fun n => (hb n).le) (fun i => (he
      i).ge)
  refine ⟨⟨go (X.f ∘ succEmbedding) _ (fun n => (b n).1) fun i => ?_, go (X.f ∘ succEmbedding) _ (fun n => (b n).1) fun
    i => ?_⟩,
    go (X.h ∘ succEmbedding) _ (fun n => (b n).2) fun i => ?_, go (X.h ∘ succEmbedding) _ (fun n => (b n).2) fun i =>
      ?_⟩ <;>
    obtain ⟨g, hg⟩ := mv i
  exacts [(congrArg₂ pairing2 (hg.f₁ X) (hg.f₀ Y)).trans (gram_action g _ _),
    (congrArg₂ pairing2 (hg.f₁ X) (hg.h₀ Y)).trans (gram_action g _ _),
    (congrArg₂ pairing2 (hg.h₁ X) (hg.f₀ Y)).trans (gram_action g _ _),
    (congrArg₂ pairing2 (hg.h₁ X) (hg.h₀ Y)).trans (gram_action g _ _)]

private structure FrameGramIdentities (X Y : EquivariantFiltrationPair a) (u v : CoordSpace p) (φ ψ : CoordDual p) : Prop where
  liftedProductPower : pairing2 (X.F u) (Y.F u) = pairing4 X Y
  gramFH2 : pairing2 (X.F u) (Y.H φ) = -pairing4 X Y
  HF : pairing2 (X.H φ) (Y.F u) = -pairing4 X Y
  HH : pairing2 (X.H φ) (Y.H φ) = pairing4 X Y
  gramFF : pairing2 (X.F v) (Y.F u) = 0
  gramVPhi : pairing2 (X.F v) (Y.H φ) = 0
  gramHF : pairing2 (X.H ψ) (Y.F u) = 0
  gramHH : pairing2 (X.H ψ) (Y.H φ) = 0
private theorem Compatible3.of_free2 (h : Compatible3 X Y) {u v φ ψ} (fr : Frame2 u v φ ψ) : FrameGramIdentities X Y u v φ ψ := by
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  have k1_2 := (X.of_equiv2.compatible_iff_inner_add_eq_zero _).1 h.symm.1
  have k2 := (Y.of_equiv2.compatible_iff_inner_add_eq_zero _).1 h.1
  have hLower8 := (Y.of_equiv2.compatible_iff_inner_add_eq_zero _).1 h.2.1
  have hFirstInnerAddZero := (Y.of_equiv2.compatible_iff_inner_add_eq_zero _).1 h.2.2.1
  have hSecondInnerAddZero := (Y.of_equiv2.compatible_iff_inner_add_eq_zero _).1 h.2.2.2
  have n := cross_gram_nonpos X Y
  rw [inner_comm (Y.f 0), inner_comm (Y.f 0)] at k1_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg.f₀ X, hg.f₀ Y, hg.f₁ X, hg.h₀ X, hg.h₀ Y, hg.h₁ X, gram_action, pairing4] <;> linarith

theorem Compatible3.gram_F_F_same (h : Compatible3 X Y) {d} (hd : d ≠ 0) : pairing2 (X.F d) (Y.F d) = pairing4 X Y := by
  obtain ⟨v, φ, ψ, fr⟩ := exists_frame_of_vector_ne_zero hd
  exact (h.of_free2 fr).liftedProductPower

theorem Compatible3.gram_H_H_same (h : Compatible3 X Y) {φ} (hφ : IsAdmissibleForm p φ) : pairing2 (X.H φ) (Y.H φ) = pairing4 X Y := by
  obtain ⟨u, v, ψ, fr⟩ := exists_frame_of_admissible_form hφ
  exact (h.of_free2 fr).HH

theorem Compatible3.gram_F_H_of_ne_zero (h : Compatible3 X Y) {d φ} (hφ : IsAdmissibleForm p φ) (hd : d ≠ 0) :
    pairing2 (X.F d) (Y.H φ) = if φ d = 0 then 0 else -pairing4 X Y := by
  split_ifs with h0
  · obtain ⟨u, ψ, fr⟩ := exists_frame_of_mem_ker hφ hd h0
    exact (h.of_free2 fr).gramVPhi
  · obtain ⟨v, ψ, fr⟩ := exists_frame_of_eval_ne_zero hφ h0
    exact (h.of_free2 fr).gramFH2

theorem Compatible3.gram_F_F_of_linearIndependent (h : Compatible3 X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    pairing2 (X.F u) (Y.F v) = 0 := by
  obtain ⟨φ, ψ, fr, -⟩ := exists_normalized_frame_forms huv
  exact (h.of_free2 fr.symm).gramFF

theorem Compatible3.gram_H_H_of_linearIndependent (h : Compatible3 X Y) {φ ψ} (hφ : IsAdmissibleForm p φ) (hψ : IsAdmissibleForm p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : pairing2 (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨u, v, fr, -⟩ := exists_normalized_frame_vectors hφ hψ huv
  exact (h.of_free2 fr.symm).gramHH

private theorem toFiltration_box2 (g : finitaryGL p) (x y : M.F) : a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y :=
  isoTransfer_add _ _ x y

private theorem F_add_box_of_independent (X : EquivariantFiltrationPair a) {u v : CoordSpace p} (h : LinearIndependent (ZMod p) ![u, v]) :
    X.F (u + v) ⊞₂ X.F v = X.F u ⊞₂ X.F v := by
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := exists_normalized_frame_forms h
  obtain ⟨g, rfl, rfl, -⟩ := fr.exists_finitaryGL_of_normalized h₁ h₂
  rw [← map_add, ← X.F_equivariant2 g _ (by simpa [projectiveVector] using projective_vector_ne_zero ((1 : ZMod p) : OnePoint (ZMod
    p))), ← action_f, ← action_f,
    ← toFiltration_box2, ← toFiltration_box2, X.F_add_box_eq]

private theorem H_add_box_of_independent (X : EquivariantFiltrationPair a) {φ ψ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hψ : IsAdmissibleForm p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : X.H (φ + ψ) ⊞₂ X.H ψ = X.H φ ⊞₂ X.H ψ := by
  obtain ⟨u, v, fr, h₁, h₂⟩ := exists_normalized_frame_vectors hφ hψ h
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.exists_finitaryGL_of_normalized h₁ h₂
  rw [← LinearMap.add_comp, ← X.H_equivariant g _ (by simpa [projectiveForm2, add_comm] using
    (admissible_projectiveForm ((-1 : ZMod p) : OnePoint           (ZMod p))).smul (neg_ne_zero.2 (one_ne_zero (α :=
      ZMod p)))),
    ← action_h, ← action_h, ← toFiltration_box2, ← toFiltration_box2, X.H_add_box_eq]

theorem box_F_eq_of_span_eq (X : EquivariantFiltrationPair a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' :=
  span_add_sup_span_eq (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => box_comm _ _)
    (fun c u v hc => by simp only [X.F_smul_weight c u hc]) (fun _ _ _ _ h => X.F_add_box_of_independent h) trivial trivial
      h hs

theorem box_H_eq_of_span_eq (X : EquivariantFiltrationPair a) {u v u' v'} (hu : IsAdmissibleForm p u) (hWitness : IsAdmissibleForm p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' :=
  span_add_sup_span_eq (P := finitelySupportedDual p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => box_comm _ _)
    (fun c u v hc => by simp only [X.H_smul_weight c u hc])
    (fun _ hu _ hWitness h => X.H_add_box_of_independent ⟨fun h0 => h.ne_zero 0 (by simpa using h0), hu⟩
      ⟨fun h0 => h.ne_zero 1 (by simpa using h0), hWitness⟩ h) hu.2 hWitness.2 h hs

private theorem frame_box_opposite_and_cancels (X : EquivariantFiltrationPair a) {u v φ ψ} (fr : Frame2 u v φ ψ) :
    Filtration2.IsOpposite (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, Filtration2.CancelsOnSteps (X.F u) (X.H φ) z → Filtration2.CancelsOnSteps (X.F
      v) (X.H ψ) z →
      Filtration2.CancelsOnSteps (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have k := (compatible_refl X).cancelsOnSteps_frame fr
  have o := X.filtration_compatible fr.integrableShift fr.hPhiNe5
  have o' := X.filtration_compatible fr.integrablePt fr.hPsiNe
  rw [box_comm (X.F u), box_comm (X.H φ)]
  exact ⟨o.box o' k.2.2.1 k.2.2.2, fun z hz hz' => o.cancels_on_steps_box o' k.2.2.1 k.2.2.2 hz hz'⟩

theorem opposite_V (X : EquivariantFiltrationPair a) : Filtration2.IsOpposite X.V X.V' :=
  (frame_box_opposite_and_cancels X (frameMatrix_coord zero_ne_one)).1

theorem gram_indicator_zero_of_cellSplit (X : EquivariantFiltrationPair a) {χ : CoordDual p} (hχ : χ = 0 ∨ IsAdmissibleForm p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (X.F v) (X.H ψ) S) {v ψ} (hWitness : χ v =
      0)
    (hψ : IsAdmissibleForm p ψ) (h' : ψ v ≠ 0) : pairing2 (Filtration2.indicator2 S) (X.F v) = 0 ∧ pairing2 (Filtration2.indicator2 S) (X.H ψ) = 0 :=
      by
  obtain ⟨N, hN⟩ := exists_doubling_element hχ hψ h'
  have c : ∀ n ≥ N, pairing2 (Filtration2.indicator2 S) (X.F (e p n)) = pairing2 (Filtration2.indicator2 S) (X.F v) ∧
      pairing2 (Filtration2.indicator2 S) (X.H (coordForm2 p n)) = -pairing2 (Filtration2.indicator2 S) (X.F v) := by
    intro n hn
    obtain ⟨hChiProp, ψ', hψ', hv', hn'⟩ := hN n hn
    have k1_2 := h _ _ hChiProp hψ' hn'
    have k2 := h _ _ hWitness hψ' hv'
    have hLower8 := h _ _ hChiProp (admissible_coordForm n) (coordForm_basis_ne_zero n)
    unfold Filtration2.IsCellSplit at k1_2 k2 hLower8
    constructor <;> linarith
  let ι : ℕ ↪ ℕ := ⟨fun i => i + N, add_left_injective N⟩
  have b := partialBoxSum_norm_sq X ι
  have l1 := inner_lower_bound_nonpos_of_growth (x := X.f ∘ ι) (ξ := Filtration2.indicator2 S) (t := pairing2 (Filtration2.indicator2 S) (X.F v))
    (fun k => (b k).1.le) fun i => by rw [inner_comm ((X.f ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).1.ge
  have hNegGramSpec := inner_lower_bound_nonpos_of_growth (x := X.h ∘ ι) (ξ := Filtration2.indicator2 S) (t := -pairing2 (Filtration2.indicator2 S) (X.F v))
    (fun k => (b k).2.le) fun i => by rw [inner_comm ((X.h ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).2.ge
  have k := h v ψ hWitness hψ h'
  unfold Filtration2.IsCellSplit at k
  constructor <;> linarith

theorem opposite_projective_midpoints (X : EquivariantFiltrationPair a) {s t} (h : s ≠ t) : Filtration2.IsOpposite (X.coordinateSetoid s) (X.coordinateSetoid t) := by
  have fr := frameMatrix_projective h
  have k := (compatible_refl X).cancelsOnSteps_frame fr
  have o := (X.filtration_compatible fr.integrableShift fr.hPhiNe5).box (X.filtration_compatible fr.integrablePt fr.hPsiNe).symm k.2.2.2 k.2.2.1
  rw [box_comm (X.H (projectiveForm2 s))] at o
  exact o.smul _

private theorem Compatible3.gram_mixed_frame_boxes (h : Compatible3 X Y) {u v φ ψ} (fr : Frame2 u v φ ψ) :
    pairing2 (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * pairing4 X Y ∧ pairing2 (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2
      * pairing4 X Y) := by
  have P : ∀ {x y z : M.F}, Filtration2.IsOpposite x y → Filtration2.CancelsOnSteps y x z → Orthogonal2 x y z := fun o k => o.admissible_of_choice k.symm
  have hZeroEqXOppositeMap := (X.filtration_compatible fr.integrablePt fr.hPsiNe).symm
  have hZeroEqYOppositeMap := (Y.filtration_compatible fr.integrablePt fr.hPsiNe).symm
  have hZeroEqYReverseMap := (Y.filtration_compatible fr.integrableShift fr.hPhiNe5).symm
  have a1 := (compatible_refl X).cancelsOnSteps_frame fr.symm
  have a2 := h.symm.cancelsOnSteps_frame fr.symm
  have a3 := h.cancelsOnSteps_frame fr.symm
  have hYSymmFrameCancels := (compatible_refl Y).cancelsOnSteps_frame fr.symm
  have hFrameCancels := h.cancelsOnSteps_frame fr
  have hYFrameCancels := (compatible_refl Y).cancelsOnSteps_frame fr
  have t := h.of_free2 fr
  have t' := h.of_free2 fr.symm
  rw [Orthogonal2.gram_add_add hZeroEqXOppositeMap hZeroEqYOppositeMap (P hZeroEqXOppositeMap a1.2.2.1) (P hZeroEqXOppositeMap a2.2.2.1) (P hZeroEqXOppositeMap a2.2.1) (P hZeroEqYOppositeMap a3.2.2.1) (P hZeroEqYOppositeMap
    hYSymmFrameCancels.2.2.1)
      (P hZeroEqYOppositeMap a3.2.1),
    Orthogonal2.gram_add_add hZeroEqXOppositeMap hZeroEqYReverseMap (P hZeroEqXOppositeMap a1.2.2.1) (P hZeroEqXOppositeMap a2.1) (P hZeroEqXOppositeMap a2.2.2.2) (P hZeroEqYReverseMap hFrameCancels.1) (P hZeroEqYReverseMap hYFrameCancels.2.2.1)
      (P hZeroEqYReverseMap hFrameCancels.2.2.2)]
  constructor <;> linarith [t.liftedProductPower, t.gramHF, t'.gramVPhi, t'.HH, t'.gramFF, t'.HF, t.gramFH2, t.gramHH]

private theorem exists_box_decomposition (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : EquivariantFiltrationPair a,
    X.V = X.F (projectiveVector s) ⊞₂ X.F (projectiveVector t) ∧ X.V' = X.H (projectiveForm2 t) ⊞₂ X.H (projectiveForm2 s) := by
  have i := (frameMatrix_coord (p := p) zero_ne_one).linear_independent_of_cover
  have i' := (frameMatrix_coord (p := p) zero_ne_one).indep'
  induction s using OnePoint.rec with
  | infty => exact ⟨(0 : ZMod p), OnePoint.infty_ne_coe 0, fun X =>
      ⟨X.box_F_eq_of_span_eq i ((span_projectiveVector_infty 0).trans (by rw [Set.pair_comm])),
        (X.box_H_eq_of_span_eq (admissible_coordForm 0) (admissible_coordForm 1) i' (span_projectiveForm_infty 0)).trans (box_comm _ _)⟩⟩
  | coe c => exact ⟨OnePoint.infty, OnePoint.coe_ne_infty c, fun X =>
      ⟨X.box_F_eq_of_span_eq i (span_projectiveVector_infty c), X.box_H_eq_of_span_eq (admissible_coordForm 0) (admissible_coordForm 1) i' (span_projectiveForm_infty c)⟩⟩

theorem Compatible3.gram_projective_midpoints (h : Compatible3 X Y) (s t) [Decidable (s = t)] :
    pairing2 (X.coordinateSetoid s) (Y.coordinateSetoid t) = if s = t then pairing4 X Y / 2 else -pairing4 X Y / 2 := by
  rw [coordinateSetoid, coordinateSetoid, inner_smul_smul]
  split_ifs with hst
  · subst hst
    obtain ⟨t', ht', -⟩ := exists_box_decomposition (a := a) s
    rw [(h.gram_mixed_frame_boxes (frameMatrix_projective ht')).1]
    push_cast
    ring
  · rw [(h.gram_mixed_frame_boxes (frameMatrix_projective hst)).2]
    push_cast
    ring

theorem Compatible3.cancels_projective_midpoints (h : Compatible3 X Y) {s t} (hst : s ≠ t) :
    Filtration2.CancelsOnSteps (Y.coordinateSetoid s) (Y.coordinateSetoid t) (X.coordinateSetoid s) ∧ Filtration2.CancelsOnSteps (Y.coordinateSetoid s) (Y.coordinateSetoid t) (X.coordinateSetoid t) := by
  classical
  have o := Y.opposite_projective_midpoints hst
  refine ⟨(o.compatible_iff_inner_add_eq_zero _).2 ?_, (o.compatible_iff_inner_add_eq_zero _).2 ?_⟩ <;> rw [h.gram_projective_midpoints, h.gram_projective_midpoints] <;>
    simp [hst, Ne.symm hst] <;> ring

theorem Compatible3.cancels_plane_projective_values (h : Compatible3 X Y) (s) : Filtration2.CancelsOnSteps Y.V Y.V' (X.coordinateSetoid s) ∧
    Filtration2.CancelsOnSteps Y.V Y.V' (X.F (projectiveVector s)) ∧ Filtration2.CancelsOnSteps Y.V Y.V' (X.H (projectiveForm2 s)) := by
  obtain ⟨t, hst, hV⟩ := exists_box_decomposition (a := a) s
  have fr := frameMatrix_projective hst
  have k := h.cancelsOnSteps_frame fr
  have k' := h.cancelsOnSteps_frame fr.symm
  obtain ⟨o, ok⟩ := frame_box_opposite_and_cancels Y fr
  rw [(hV Y).1, (hV Y).2]
  have hFirstCompat := ok _ k.1 k'.2.2.1
  have hSecondCompat := ok _ k.2.2.2 k'.2.1
  exact ⟨o.compatible_smul (o.compatible_box hFirstCompat hSecondCompat) _, hFirstCompat, hSecondCompat⟩

private theorem half_smul_box_self (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  have e := smul_box_smul_same (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e, smul_smul]
  norm_num

theorem midpoint_box_half_plane (X : EquivariantFiltrationPair a) (s) : X.coordinateSetoid s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (projectiveVector s) ∧
    X.coordinateSetoid s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (projectiveForm2 s) := by
  obtain ⟨t, hst, hV⟩ := exists_box_decomposition (a := a) s
  have fr := frameMatrix_projective hst
  have k := (compatible_refl X).cancelsOnSteps_frame fr
  have k' := (compatible_refl X).cancelsOnSteps_frame fr.symm
  have o := X.filtration_compatible fr.integrableShift fr.hPhiNe5
  have o' := (X.filtration_compatible fr.integrablePt fr.hPsiNe).symm
  rw [(hV X).1, (hV X).2, coordinateSetoid, ← smul_box, ← smul_box,
    Orthogonal2.box_box_cancel_opposite o' (o'.admissible_of_choice k'.2.2.1.symm) (o'.admissible_of_choice k'.2.2.1.symm), box_comm (X.F _) (X.H _),
    box_comm (X.H (projectiveForm2 t)), Orthogonal2.box_box_cancel_opposite o (o.admissible_of_choice k.2.2.2) (o.admissible_of_choice k.2.2.2), half_smul_box_self,
    half_smul_box_self]
  exact ⟨rfl, rfl⟩

theorem Eqv.coordinateSetoid (h : Eqv X Y) (s) : X.coordinateSetoid s = Y.coordinateSetoid s := by
  rw [EquivariantFiltrationPair.coordinateSetoid, EquivariantFiltrationPair.coordinateSetoid, h.F (projective_vector_ne_zero s), h.H (admissible_projectiveForm s)]

private theorem toFiltration_smul3 (g : finitaryGL p) (t : ℝ≥0) (x : M.F) : a.toFiltration3 g (t • x) = t • a.toFiltration3 g x :=
  isoTransfer_smul _ _ t x

private theorem swap_coords_zero_and_infty (X : EquivariantFiltrationPair a) (m : ℕ) :
    a.toFiltration3 (swapCoords p 1 (m + 1)) (X.coordinateSetoid (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h (m + 1) ⊞₂ X.f 0) ∧
      a.toFiltration3 (swapCoords p 1 (m + 1)) (X.coordinateSetoid OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f (m + 1) ⊞₂ X.h 0) :=
        by
  have s0 : (swapCoords p 1 (m + 1)).1 (e p 0) = e p 0 := by
    simp [swapCoords, ofFinitaryPerm, e, Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have s1 : (swapCoords p 1 (m + 1)).1 (e p 1) = e p (m + 1) := by simp [swapCoords, ofFinitaryPerm, e]
  have t0 : dualAction (swapCoords p 1 (m + 1)) (coordForm2 p 0) = coordForm2 p 0 := by
    ext v
    simp [swapCoords, ofFinitaryPerm, coordForm2, Finsupp.single_apply, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have t1 : dualAction (swapCoords p 1 (m + 1)) (coordForm2 p 1) = coordForm2 p (m + 1) := by
    ext v
    simp [swapCoords, ofFinitaryPerm, coordForm2, Finsupp.single_apply, Equiv.swap_apply_eq_iff]
  have v0 : X.F (projectiveVector ((0 : ZMod p) : OnePoint (ZMod p))) = X.f 0 := by simp [projectiveVector]
  have hHZeroEqHOne : X.H (projectiveForm2 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
    rw [show projectiveForm2 ((0 : ZMod p) : OnePoint (ZMod p)) = (-1 : ZMod p) • coordForm2 p 1 by simp [projectiveForm2]]
    exact X.H_smul_weight _ _ (neg_ne_zero.mpr one_ne_zero)
  have hFInftyEqFOne : X.F (projectiveVector (OnePoint.infty : OnePoint (ZMod p))) = X.f 1 := rfl
  have hHInftyEqHZero : X.H (projectiveForm2 (OnePoint.infty : OnePoint (ZMod p))) = X.h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [coordinateSetoid, toFiltration_smul3, toFiltration_box2, v0, hHZeroEqHOne, action_f, action_h, s0, t1, box_comm]
  · rw [coordinateSetoid, toFiltration_smul3, toFiltration_box2, hFInftyEqFOne, hHInftyEqHZero, action_f, action_h, s1, t0]

theorem tendsto_swap_midpoint_averages (X : EquivariantFiltrationPair a) (n : ℕ) :
    Tendsto (runningMean fun l => a.toFiltration3 (swapCoords p 1 (l + n + 1)) (X.coordinateSetoid (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (runningMean fun l => a.toFiltration3 (swapCoords p 1 (l + n + 1)) (X.coordinateSetoid OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l => l + n + 1, fun i j h => by simpa using h⟩
  have hIotaNeZero : ∀ l, ι l ≠ 0 := fun l => Nat.succ_ne_zero _
  simp only [swap_coords_zero_and_infty]
  have b := partialBoxSum_norm_sq X ι
  exact ⟨tendsto_geodesicMean_smul_box_const X.of_equiv2 (fun i => X.of_equiv2.admissible_of_choice ((compatible_refl X).cancelsOnSteps_H (admissible_coordForm 0)
    (coordForm_basis_ne_zero 0)
      (admissible_coordForm _) (.inl (frameMatrix_coord (hIotaNeZero i)).eq₁))) (fun k => (b k).2) _,
    tendsto_geodesicMean_smul_box_const X.of_equiv2.symm (fun i => X.of_equiv2.symm.admissible_of_choice ((compatible_refl X).cancelsOnSteps_F (admissible_coordForm
      0)
      (coordForm_basis_ne_zero 0) (e_ne_zero2 _) (.inl (frameMatrix_coord (hIotaNeZero i).symm).eq₁)).symm) (fun k => (b k).1) _⟩

end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates
