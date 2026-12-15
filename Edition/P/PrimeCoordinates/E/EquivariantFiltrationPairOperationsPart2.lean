/- Reading edition
Builds scaling, box sums, duality, reindexing and transport for equivariant filtration
pairs, develops a sum-based order closed under limits, and shows duality permutes
projective coordinates through a fixed GL2 element.
-/

module
public import P.PrimeCoordinates.E.EquivariantFiltrationPairGeometry
import P.PrimeCoordinates.C.CompatiblePairOrthogonalityAndLimits
import P.Filtrations.O.OppositePairBoxCompatibility
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace PairCompatibility
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : FiniteRankModel.{0} K}
variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} {c : GroupAction2 (finitaryGL p) P}
structure FiltrationPairAxioms (a : GroupAction2 (finitaryGL p) M) (F : CoordSpace p → M.F) (H : CoordDual p → M.F) : Prop where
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
def FiltrationPairAxioms.final_consequence {F H} (h : FiltrationPairAxioms a F H) : EquivariantFiltrationPair a := { h with F := F, H := H }
def EquivariantDimensionMap.CancelsOnSteps (d : EquivariantDimensionMap a b) (X : EquivariantFiltrationPair a) : Prop := Filtration2.IsOpposite (d.toFiltration3 (X.f 0)) (d.toFiltration3 (X.h 0))
def EquivariantDimensionMap.AffineCompatible (d : EquivariantDimensionMap a b) (X : EquivariantFiltrationPair a) (Y : EquivariantFiltrationPair b) : Prop :=
  Y.f 0 = d.toFiltration3 (X.f 0) ∧ Y.h 0 = d.toFiltration3 (X.h 0)
namespace EquivariantFiltrationPair
variable {X Y Z : EquivariantFiltrationPair a}
private theorem ext_of_F_H (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X; cases Y; simp only [EquivariantFiltrationPair.mk.injEq]; exact ⟨funext hF, funext hH⟩
theorem smul_axioms (t : ℝ≥0) (X : EquivariantFiltrationPair a) : FiltrationPairAxioms a (fun d => t • X.F d) fun φ => t • X.H φ
    where
  F_equivariant2 g d hd := by rw [transfer_smul, X.F_equivariant2 g d hd]
  H_equivariant g φ hφ := by rw [transfer_smul, X.H_equivariant g φ hφ]
  F_smul_weight c d hc := by rw [X.F_smul_weight c d hc]
  H_smul_weight c φ hc := by rw [X.H_smul_weight c φ hc]
  mean := by rw [Filtration2.degree_smul, X.mean, mul_zero]
  of_equiv2 := X.of_equiv2.smul t
  gram_F_F_eq_zero := by rw [inner_smul_smul, X.gram_F_F_eq_zero, mul_zero]
  gram_F_H_eq_zero := by rw [inner_smul_smul, X.gram_F_H_eq_zero, mul_zero]
  gram_H_H_eq_zero := by rw [inner_smul_smul, X.gram_H_H_eq_zero, mul_zero]
  F_add_box_eq := by rw [← smul_box, ← smul_box, X.F_add_box_eq]
  H_add_box_eq := by rw [← smul_box, ← smul_box, X.H_add_box_eq]
def smul (t : ℝ≥0) (X : EquivariantFiltrationPair a) : EquivariantFiltrationPair a := (smul_axioms t X).final_consequence
instance : SMul ℝ≥0 (EquivariantFiltrationPair a) := ⟨smul⟩
@[simp] theorem smul_F (t : ℝ≥0) (X : EquivariantFiltrationPair a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smul_H (t : ℝ≥0) (X : EquivariantFiltrationPair a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem box_axioms (h : Compatible3 X Y) : FiltrationPairAxioms a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H
    φ where
  F_equivariant2 g d hd := by rw [transfer_add_of_inner_eq, X.F_equivariant2 g d hd, Y.F_equivariant2 g d hd]
  H_equivariant g φ hφ := by rw [transfer_add_of_inner_eq, X.H_equivariant g φ hφ, Y.H_equivariant g φ hφ]
  F_smul_weight c d hc := by rw [X.F_smul_weight c d hc, Y.F_smul_weight c d hc]
  H_smul_weight c φ hc := by rw [X.H_smul_weight c φ hc, Y.H_smul_weight c φ hc]
  mean := by rw [Filtration2.degree_box, X.mean, Y.mean, add_zero]
  of_equiv2 := Y.of_equiv2.box X.of_equiv2 h.1 h.2.1
  gram_F_F_eq_zero := gram_box_box_eq_zero X.of_equiv2 Y.of_equiv2 h.1 (cancelsOnSteps_correction X.compatible_refl 0 1) (cancelsOnSteps_correction h.symm 0 1)
    (cancelsOnSteps_correction h 0 1) (cancelsOnSteps_correction Y.compatible_refl 0 1) X.gram_F_F_eq_zero (gram_f_f_eq_zero_of_ne h zero_ne_one) (gram_f_f_eq_zero_of_ne h.symm
        zero_ne_one) Y.gram_F_F_eq_zero
  gram_F_H_eq_zero := gram_box_box_eq_zero X.of_equiv2 Y.of_equiv2 h.1 (cancelsAt_h_of_compatible X.compatible_refl 0 1) (cancelsAt_h_of_compatible h.symm 0 1)
    (cancelsAt_h_of_compatible h 0 1) (cancelsAt_h_of_compatible Y.compatible_refl 0 1) X.gram_F_H_eq_zero (gram_f_h_eq_zero_of_ne h zero_ne_one) (gram_f_h_eq_zero_of_ne h.symm
        zero_ne_one) Y.gram_F_H_eq_zero
  gram_H_H_eq_zero := gram_box_box_eq_zero X.of_equiv2.symm Y.of_equiv2.symm h.2.1.symm (cancelsAt_h_of_compatible X.compatible_refl 0 1).symm
    (cancelsAt_h_of_compatible h.symm 0 1).symm (cancelsAt_h_of_compatible h 0 1).symm (cancelsAt_h_of_compatible Y.compatible_refl 0 1).symm X.gram_H_H_eq_zero
    (gram_h_h_eq_zero_of_ne h zero_ne_one) (gram_h_h_eq_zero_of_ne h.symm zero_ne_one) Y.gram_H_H_eq_zero
  F_add_box_eq := by
    rw [box_interchange_F_F h (admissible_coordForm 0) (u := e p 0 + e p 1) (by simp) (e_ne_zero2 1) (by simp),
        X.F_add_box_eq,
      Y.F_add_box_eq, ← box_interchange_F_F h (admissible_coordForm 0) (coordForm_e_ne_zero 0) (e_ne_zero2 1) (by simp)]
  H_add_box_eq := by
    rw [box_interchange_H_H h admissible_coordForm_zero_add_one (u := e p 0) (by simp) (admissible_coordForm 1) (by simp),
        X.H_add_box_eq,
      Y.H_add_box_eq, ← box_interchange_H_H h (admissible_coordForm 0) (coordForm_e_ne_zero 0) (admissible_coordForm 1) (by simp)]
def box (X Y : EquivariantFiltrationPair a) (h : Compatible3 X Y) : EquivariantFiltrationPair a := (box_axioms h).final_consequence
@[simp] theorem box_F (h : Compatible3 X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem box_H (h : Compatible3 X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def IsCompatibleSum (X Y Z : EquivariantFiltrationPair a) : Prop := Compatible3 X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : EquivariantFiltrationPair a) : Prop := ∃ Y, IsCompatibleSum X Y Z
theorem is_sum_box (h : Compatible3 X Y) : IsCompatibleSum X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem dual_axioms (X : EquivariantFiltrationPair a) :
    FiltrationPairAxioms (a.comp (tau2 p)) (fun d => X.H (vectorToForm d))
      fun φ => open Classical in if IsAdmissibleForm p φ then X.F (formToVector φ) else 0 where
  F_equivariant2 g d hd := by
    rw [GroupAction2.induced_comp, X.H_equivariant _ _ (admissible_vectorToForm hd)]; exact congrArg X.H (dualAction_tau_vectorToForm g d)
  H_equivariant g φ hφ := by
    rw [if_pos hφ, if_pos (hφ.dualAction g), GroupAction2.induced_comp, X.F_equivariant2 _ _ (formToVector_ne_zero hφ), tau_apply_formToVector g hφ]
  F_smul_weight c d hc := by rw [vectorToForm_smul, X.H_smul_weight c _ hc]
  H_smul_weight c φ hc := by
    by_cases hφ : IsAdmissibleForm p φ
    · rw [if_pos (hφ.smul hc), if_pos hφ, formToVector_smul hc hφ, X.F_smul_weight c _ hc]
    · rw [if_neg (mt (admissible_smul_iff2 hc).1 hφ), if_neg hφ]
  mean := by rw [vectorToForm_e]; exact X.firstMoment_H_eq_zero (admissible_coordForm 0)
  of_equiv2 := by rw [vectorToForm_e, if_pos (admissible_coordForm 0), formToVector_coordForm]; exact X.of_equiv2.symm
  gram_F_F_eq_zero := by rw [vectorToForm_e, vectorToForm_e]; exact X.gram_H_H_eq_zero
  gram_F_H_eq_zero := by rw [vectorToForm_e, if_pos (admissible_coordForm 1), formToVector_coordForm,
            inner_comm];  exact gram_f_h_eq_zero_of_ne X.compatible_refl one_ne_zero
  gram_H_H_eq_zero := by rw [if_pos (admissible_coordForm 0), if_pos (admissible_coordForm 1), formToVector_coordForm,
      formToVector_coordForm];  exact X.gram_F_F_eq_zero
  F_add_box_eq := by rw [vectorToForm_e_zero_add_e_one, vectorToForm_e, vectorToForm_e]; exact X.H_add_box_eq
  H_add_box_eq := by
    rw [if_pos admissible_coordForm_zero_add_one, if_pos (admissible_coordForm 1), if_pos (admissible_coordForm 0),
        formToVector_coordForm_zero_add_one, formToVector_coordForm,
      formToVector_coordForm]
    exact X.F_add_box_eq
def dualValuation (X : EquivariantFiltrationPair a) : EquivariantFiltrationPair (a.comp (tau2 p)) := (dual_axioms X).final_consequence
theorem dual_F (X : EquivariantFiltrationPair a) (d) : X.dualValuation.F d = X.H (vectorToForm d) := rfl
theorem dual_H (X : EquivariantFiltrationPair a) {φ} (h : IsAdmissibleForm p φ) : X.dualValuation.H φ = X.F (formToVector φ) := if_pos h
private theorem dual_H_of_not_admissible (X : EquivariantFiltrationPair a) {φ} (h : ¬IsAdmissibleForm p φ) : X.dualValuation.H φ = 0 := if_neg h
@[simp] theorem dual_f (X : EquivariantFiltrationPair a) (i) : X.dualValuation.f i = X.h i := congrArg X.H (vectorToForm_e i)
@[simp] theorem dual_h (X : EquivariantFiltrationPair a) (i) : X.dualValuation.h i = X.f i :=
  (dual_H X (admissible_coordForm i)).trans (congrArg X.F (formToVector_coordForm i))
theorem reindex_axioms (X : EquivariantFiltrationPair a) (ι : ℕ ↪ ℕ) :
    FiltrationPairAxioms (a.comp (reindexHom p ι)) (fun d => X.F (embedVector ι d)) fun φ => X.H (embedForm ι φ) := by
  obtain ⟨g, hWitness, hφ⟩ := exists_renaming_transport (p := p) ι
  exact
  { F_equivariant2 := fun g d hd => by
      rw [GroupAction2.induced_comp, X.F_equivariant2 _ _ ((map_ne_zero_iff _ (up_injective ι)).2 hd), reindexHom_embedVector]
    H_equivariant := fun g φ hφ => by rw [GroupAction2.induced_comp,
            X.H_equivariant _ _ (hφ.embedForm ι)]; exact congrArg X.H (dualAction_reindexHom_embedForm ι g φ)
    F_smul_weight := fun c d hc => by rw [map_smul, X.F_smul_weight c _ hc]
    H_smul_weight := fun c φ hc => by rw [embedForm_smul, X.H_smul_weight c _ hc]
    mean := by rw [embedVector_e]; exact X.degree_norm_embed (e_ne_zero2 _)
    of_equiv2 := by rw [embedVector_e, embedForm_coordForm]; exact isOpposite_f_h X _
    gram_F_F_eq_zero := by rw [embedVector_e, embedVector_e]; exact gram_f_f_eq_zero_of_ne X.compatible_refl (ι.injective.ne zero_ne_one)
    gram_F_H_eq_zero := by rw [embedVector_e, embedForm_coordForm]; exact gram_f_h_eq_zero_of_ne X.compatible_refl (ι.injective.ne zero_ne_one)
    gram_H_H_eq_zero := by rw [embedForm_coordForm, embedForm_coordForm]; exact gram_h_h_eq_zero_of_ne X.compatible_refl (ι.injective.ne zero_ne_one)
    F_add_box_eq := by
      rw [← hWitness _ (by simp), ← hWitness (e p 1) (by simp), ← hWitness (e p 0) (by simp),
          ← X.F_equivariant2 g _ e_zero_add_e_one_ne_zero,
        ← X.F_equivariant2 g _ (e_ne_zero2 1), ← X.F_equivariant2 g _ (e_ne_zero2 0), ← transfer_add_of_inner_eq, ← transfer_add_of_inner_eq, X.F_add_box_eq]
    H_add_box_eq := by
      rw [← hφ _ (by simp), ← hφ (coordForm2 p 1) (by simp), ← hφ (coordForm2 p 0) (by simp),
        ← X.H_equivariant g _ admissible_coordForm_zero_add_one, ← X.H_equivariant g _ (admissible_coordForm 1),
            ← X.H_equivariant g _ (admissible_coordForm 0), ← transfer_add_of_inner_eq,
        ← transfer_add_of_inner_eq, X.H_add_box_eq] }
def upper_companion (X : EquivariantFiltrationPair a) (ι : ℕ ↪ ℕ) : EquivariantFiltrationPair (a.comp (reindexHom p ι)) := (reindex_axioms X ι).final_consequence
@[simp] theorem reindex_f (X : EquivariantFiltrationPair a) (ι i) : (X.upper_companion ι).f i = X.f (ι i) := congrArg X.F (embedVector_e ι i)
@[simp] theorem reindex_h (X : EquivariantFiltrationPair a) (ι i) : (X.upper_companion ι).h i = X.h (ι i)
    := congrArg X.H (embedForm_coordForm ι i)
theorem map_axioms (d : EquivariantDimensionMap a b) (h : d.CancelsOnSteps X) :
    FiltrationPairAxioms b (fun v => d.toFiltration3 (X.F v)) fun φ => d.toFiltration3 (X.H φ) := by
  have k := fun {z} (hz : X.cancelsAt 0 z) => map_cancellation_and_gram d.toDimensionPreservingMap h hz
  exact
  { F_equivariant2 := fun g v hWitness => by rw [← d.toFiltration_equivariant, X.F_equivariant2 g v hWitness]
    H_equivariant := fun g φ hφ => by rw    [← d.toFiltration_equivariant, X.H_equivariant g φ hφ]
    F_smul_weight := fun c v hc => by       rw [X.F_smul_weight c v hc]
    H_smul_weight := fun c φ hc => by       rw [X.H_smul_weight c φ hc]
    mean := (firstMoment_toFiltration d.toDimensionPreservingMap      _).trans X.mean
    of_equiv2 := h
    gram_F_F_eq_zero := (inner_comm _ _).trans    ((k (cancelsOnSteps_correction X.compatible_refl 0 1)).2.1.trans ((inner_comm _ _).trans
        X.gram_F_F_eq_zero))
    gram_F_H_eq_zero := (inner_comm _ _).trans    ((k (cancelsAt_h_of_compatible X.compatible_refl 0 1)).2.1.trans ((inner_comm _ _).trans
        X.gram_F_H_eq_zero))
    gram_H_H_eq_zero := (inner_comm _ _).trans    ((k (cancelsAt_h_of_compatible X.compatible_refl 0 1)).2.2.trans ((inner_comm _ _).trans
        X.gram_H_H_eq_zero))
    F_add_box_eq := by
      rw [box_comm, ← map_box_F_of_cancels          d h (admissible_coordForm 0) (v := e p 0 + e p 1) (by simp)
        (X.compatible_refl.cancelsOnSteps_F            (admissible_coordForm 0) (by simp) (e_ne_zero2 1) (.inl (by simp))),
            box_comm (d.toFiltration3 _),
        ← map_box_F_of_cancels d h (admissible_coordForm        0) (coordForm_e_ne_zero 0) (cancelsOnSteps_correction X.compatible_refl 0 1),
            box_comm _ (X.F _),
        X.F_add_box_eq, box_comm]
    H_add_box_eq := by
      rw [box_comm, ← map_box_H_of_cancels          d h admissible_coordForm_zero_add_one (v := e p 0) (by simp)
        (X.compatible_refl.cancelsOnSteps_H            admissible_coordForm_zero_add_one (by simp) (admissible_coordForm 1) (.inl (by simp))),
        box_comm (d.toFiltration3 _),
            ← map_box_H_of_cancels d h             (admissible_coordForm 0) (coordForm_e_ne_zero 0) (cancelsAt_h_of_compatible X.compatible_refl 0 1),
        box_comm _ (X.H _), X.H_add_box_eq, box_comm] }
def map (X : EquivariantFiltrationPair a) (d : EquivariantDimensionMap a b) (h : d.CancelsOnSteps X) : EquivariantFiltrationPair b := (map_axioms d h).final_consequence
theorem pushforward_preserves_opposites (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : i.pushforward2.CancelsOnSteps X :=
  (isoTransfer_equiv i.hom (i.size2 Unit)).2 X.of_equiv2
def transfer3 (X : EquivariantFiltrationPair a) (i : EquivariantEmbedding a b) : EquivariantFiltrationPair b := X.map i.pushforward2 (pushforward_preserves_opposites i X)
@[simp] theorem transfer_F (X : EquivariantFiltrationPair a) (i : EquivariantEmbedding a b) (v) : (X.transfer3 i).F v = i.toFiltration3 (X.F v) := rfl
@[simp] theorem transfer_H (X : EquivariantFiltrationPair a) (i : EquivariantEmbedding a b) (φ) : (X.transfer3 i).H φ = i.toFiltration3 (X.H φ) := rfl
theorem affine_compatible_map (d : EquivariantDimensionMap a b) (h : d.CancelsOnSteps X) : d.AffineCompatible X (X.map d h) := ⟨rfl, rfl⟩
theorem affine_compatible_transfer (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : i.pushforward2.AffineCompatible X (X.transfer3 i) := ⟨rfl, rfl⟩
theorem transfer_smul3 (i : EquivariantEmbedding a b) (t : ℝ≥0) (X : EquivariantFiltrationPair a) : (t • X).transfer3 i = t • X.transfer3 i :=
  ext_of_F_H (fun _ => isoTransfer_smul i.hom (i.size2 Unit) t _) fun _ => isoTransfer_smul i.hom (i.size2 Unit) t _
theorem transfer_dual (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : X.dualValuation.transfer3 (i.upper_companion (tau2 p)) = (X.transfer3 i).dualValuation
    := by
  refine ext_of_F_H (fun _ => rfl) fun φ => ?_
  by_cases hφ : IsAdmissibleForm p φ
  · rw [transfer_H, dual_H _ hφ, dual_H _ hφ, transfer_F]; rfl
  · rw [transfer_H, dual_H_of_not_admissible _ hφ, dual_H_of_not_admissible _ hφ]; exact isoTransfer_zero _ _
theorem dual_smul (t : ℝ≥0) (X : EquivariantFiltrationPair a) : (t • X).dualValuation = t • X.dualValuation := by
  refine ext_of_F_H (fun _ => rfl) fun φ => ?_
  by_cases hφ : IsAdmissibleForm p φ
  · rw [smul_H, dual_H _ hφ, dual_H _ hφ]; rfl
  · rw [smul_H, dual_H_of_not_admissible _ hφ, dual_H_of_not_admissible _ hφ, MetricCone.smul_zero2]
theorem reindex_smul (t : ℝ≥0) (X : EquivariantFiltrationPair a) (ι) : (t • X).upper_companion ι = t • X.upper_companion ι := rfl
theorem Compatible3.smul (h : Compatible3 X Y) (s t : ℝ≥0) : Compatible3 (s • X) (t • Y) :=
  have k := fun {z} (hz : Y.cancelsAt 0 z) => Y.of_equiv2.compatible_smul_pair (Y.of_equiv2.compatible_smul hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem IsCompatibleSum.box_eqv (h : IsCompatibleSum X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem IsCompatibleSum.f_eq_box (h : IsCompatibleSum X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.box_eqv.F (e_ne_zero2 i)
private theorem IsCompatibleSum.h_eq_box (h : IsCompatibleSum X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i
    := h.box_eqv.H (admissible_coordForm i)
private theorem IsCompatibleSum.recover_right_coordinates (h : IsCompatibleSum X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f
    i :=
  ⟨by rw [h.f_eq_box, box_comm (X.f i), (isOpposite_f_h X i).box_opposite_cancel (cancelsOnSteps_correction h.1.symm i i)],
    by rw [h.h_eq_box, box_comm (X.h i), (isOpposite_f_h X i).symm.box_opposite_cancel (cancelsAt_h_of_compatible h.1.symm i i).symm]⟩
theorem IsCompatibleSum.realizations_compatible {W} (h : IsCompatibleSum X Y Z) (hX : Compatible3 X W) (hY : Compatible3 Y W) : Compatible3 Z W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.f_eq_box]; exact W.of_equiv2.compatible_box hX.1 hY.1
  · rw [h.h_eq_box]; exact W.of_equiv2.compatible_box hX.2.1 hY.2.1
  · rw [h.f_eq_box]; exact W.of_equiv2.compatible_box hX.2.2.1 hY.2.2.1
  · rw [h.h_eq_box]; exact W.of_equiv2.compatible_box hX.2.2.2 hY.2.2.2
theorem IsCompatibleSum.compatible_right_of_sum {W} (h : IsCompatibleSum X Y Z) (hX : Compatible3 X W) (hDataZ : Compatible3 Z W) : Compatible3 Y W
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.recover_right_coordinates 0).1]; exact W.of_equiv2.compatible_box hDataZ.1 hX.2.1
  · rw [(h.recover_right_coordinates 0).2]; exact W.of_equiv2.compatible_box hDataZ.2.1 hX.1
  · rw [(h.recover_right_coordinates 1).1]; exact W.of_equiv2.compatible_box hDataZ.2.2.1 hX.2.2.2
  · rw [(h.recover_right_coordinates 1).2]; exact W.of_equiv2.compatible_box hDataZ.2.2.2 hX.2.2.1
theorem IsCompatibleSum.symm (h : IsCompatibleSum X Y Z) : IsCompatibleSum Y X Z := ⟨h.1.symm, by rw [h.2.1, box_comm],
    by rw [h.2.2, box_comm]⟩
theorem IsCompatibleSum.F (h : IsCompatibleSum X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.box_eqv.F hd
theorem IsCompatibleSum.H (h : IsCompatibleSum X Y Z) {φ} (hφ : IsAdmissibleForm p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.box_eqv.H hφ
theorem IsCompatibleSum.coordinateSetoid (h : IsCompatibleSum X Y Z) (s) : Z.coordinateSetoid s = X.coordinateSetoid s ⊞₂ Y.coordinateSetoid s := by
  rw [EquivariantFiltrationPair.coordinateSetoid, EquivariantFiltrationPair.coordinateSetoid, EquivariantFiltrationPair.coordinateSetoid, h.F (projective_vector_ne_zero s), h.H (admissible_projectiveForm s),
    box_interchange_F_H h.1 (projective_vector_ne_zero s) (admissible_projectiveForm s) (projectiveForm_vector_eq_zero_iff.2 rfl), smul_box]
theorem IsCompatibleSum.pairing4 {W} (h : IsCompatibleSum X Y Z) (hX : Compatible3 X W) (hY : Compatible3 Y W) :
    pairing4 Z W = pairing4 X W + pairing4 Y W := by
  show pairing2 (Z.f 0) (W.f 0) = pairing2 (X.f 0) (W.f 0) + pairing2 (Y.f 0) (W.f 0)
  rw [h.2.1, inner_comm, W.of_equiv2.inner_box_of_compatible hX.1 hY.1, inner_comm, inner_comm (W.f 0)]
theorem IsCompatibleSum.cancel_left2 (h : IsCompatibleSum X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0
    := h.recover_right_coordinates 0
theorem IsCompatibleSum.smul (h : IsCompatibleSum X Y Z) (t : ℝ≥0) : IsCompatibleSum (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, by show t • Z.f 0 = _; rw [h.2.1, smul_box]; rfl,
    by show t • Z.h 0 = _; rw [h.2.2, smul_box]; rfl⟩
theorem is_sum_smul_add (X : EquivariantFiltrationPair a) (s t : ℝ≥0) : IsCompatibleSum (s • X) (t • X) ((s + t) • X) :=
  ⟨X.compatible_refl.smul s t, (smul_box_smul_same s t _).symm, (smul_box_smul_same s t _).symm⟩
theorem smul_projective_coordinate (t : ℝ≥0) (X : EquivariantFiltrationPair a) (s) : (t • X).coordinateSetoid s = t • X.coordinateSetoid s := by
  unfold EquivariantFiltrationPair.coordinateSetoid
  rw [smul_F, smul_H, ← smul_box, _root_.smul_smul, _root_.smul_smul, mul_comm]
theorem smul_smul2 (s t : ℝ≥0) (X : EquivariantFiltrationPair a) : s • t • X = (s * t) • X :=
  ext_of_F_H (fun _ => _root_.smul_smul _ _ _) fun _ => _root_.smul_smul _ _ _
theorem one_smul3 (X : EquivariantFiltrationPair a) : (1 : ℝ≥0) • X = X :=
  ext_of_F_H (fun _ => _root_.one_smul _ _) fun _ => _root_.one_smul _ _
theorem Le.realizations_compatible (h : Le X Y) : Compatible3 X Y :=
  h.elim fun _ hW => (hW.realizations_compatible X.compatible_refl hW.1.symm).symm
theorem Le.refl2 (X : EquivariantFiltrationPair a) : Le X X := by
  have := is_sum_smul_add X 1 0
  rw [add_zero, EquivariantFiltrationPair.one_smul3] at this
  exact ⟨_, this⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : Compatible3 X Z) : Le X Z := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  have hBX : Compatible3 B X := hB.compatible_right_of_sum (hA.realizations_compatible X.compatible_refl hA.1.symm) hc.symm
  have hAB : Compatible3 A B := hA.compatible_right_of_sum hBX.symm hB.1
  refine ⟨A.box B hAB, ((is_sum_box hAB).realizations_compatible hA.1.symm hBX).symm, ?_, ?_⟩
  · show Z.f 0 = X.f 0 ⊞₂ (A.f 0 ⊞₂ B.f 0)
    rw [hB.2.1, hA.2.1, B.of_equiv2.box_add_assoc hBX.symm.1 hAB.1]
  · show Z.h 0 = X.h 0 ⊞₂ (A.h 0 ⊞₂ B.h 0)
    rw [hB.2.2, hA.2.2, B.of_equiv2.symm.box_add_assoc hBX.symm.2.1.symm hAB.2.1.symm]
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) :=
  h.elim fun W hW => ⟨t • W, hW.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hW => ⟨hW.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, hW.2.1, hX.1], by rw [← hY.2, hW.2.2,
    hX.2]⟩
theorem le_smul (X : EquivariantFiltrationPair a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) := by
  have := is_sum_smul_add X s (t - s)
  rw [add_tsub_cancel_of_le h] at this
  exact ⟨_, this⟩
theorem Compatible3.dualValuation (h : Compatible3 X Y) : Compatible3 X.dualValuation Y.dualValuation := by
  rw [Compatible3, cancelsAt, cancelsAt, cancelsAt, cancelsAt]
  simp only [dual_f, dual_h]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem Compatible3.upper_companion (h : Compatible3 X Y) (ι) : Compatible3 (X.upper_companion ι) (Y.upper_companion ι) := by
  rw [Compatible3, cancelsAt, cancelsAt, cancelsAt, cancelsAt]
  simp only [reindex_f, reindex_h]
  exact ⟨cancelsOnSteps_correction h _ _, cancelsAt_h_of_compatible h _ _, cancelsOnSteps_correction h _ _, cancelsAt_h_of_compatible h _ _⟩
theorem Le.dualValuation (h : Le X Y) : Le X.dualValuation Y.dualValuation :=
  h.elim fun W hW => ⟨W.dualValuation, hW.1.dualValuation, by rw [dual_f, dual_f, dual_f]; exact hW.2.2,
    by rw [dual_h, dual_h, dual_h]; exact hW.2.1⟩
private theorem transfer_compatible_iff_aux (i : EquivariantEmbedding a b) : Compatible3 (X.transfer3 i) (Y.transfer3 i) ↔ Compatible3 X Y := by
  simp only [Compatible3, cancelsAt, f, h, transfer_F, transfer_H, EquivariantEmbedding.toFiltration3, mapFiltration_cancelsOnSteps_iff]
theorem Le.transfer3 (h : Le X Y) (i : EquivariantEmbedding a b) : Le (X.transfer3 i) (Y.transfer3 i) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W.transfer3 i, (transfer_compatible_iff_aux i).2 hW.1,
      by show i.toFiltration3 (Y.f 0) = i.toFiltration3 (X.f 0) ⊞₂ i.toFiltration3 (W.f 0); rw [hW.2.1]; exact isoTransfer_add _ _ _ _,
    by show i.toFiltration3 (Y.h 0) = i.toFiltration3 (X.h 0) ⊞₂ i.toFiltration3 (W.h 0); rw [hW.2.2]; exact isoTransfer_add _ _ _ _⟩
theorem transfer_compatible_iff (i : EquivariantEmbedding a b) : Compatible3 (X.transfer3 i) (Y.transfer3 i) ↔ Compatible3 X Y := transfer_compatible_iff_aux i
theorem transfer_projective_coordinate (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) (s) : (X.transfer3 i).coordinateSetoid s = i.toFiltration3 (X.coordinateSetoid s) := by
  unfold EquivariantFiltrationPair.coordinateSetoid
  simp only [transfer_F, transfer_H, EquivariantEmbedding.toFiltration3, isoTransfer_smul, isoTransfer_add]
private def quarterTurn2 : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])
private theorem vectorToForm_projectiveVector_eq_smul (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ vectorToForm (projectiveVector s) = c • projectiveForm2 (quarterTurn2 (p := p) • s) := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    simp [quarterTurn2, Matrix.GeneralLinearGroup.mkOfDetNeZero, projectiveVector, projectiveForm2, vectorToForm_e]
  | coe t =>
    by_cases ht : t = 0
    · subst ht
      refine ⟨1, one_ne_zero, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [quarterTurn2, Matrix.GeneralLinearGroup.mkOfDetNeZero, projectiveVector, projectiveForm2, vectorToForm_e]
    · refine ⟨-t, neg_ne_zero.2 ht, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp only [quarterTurn2, Matrix.GeneralLinearGroup.mkOfDetNeZero, projectiveVector, projectiveForm2]
      simp [ht, vectorToForm_add, vectorToForm_smul, vectorToForm_e, smul_sub, _root_.smul_smul, div_eq_mul_inv]
private theorem quarterTurn_smul_smul (s : OnePoint (ZMod p)) : quarterTurn2 (p := p) • quarterTurn2 (p := p) • s = s
    := by
  rw [_root_.smul_smul]
  induction s using OnePoint.rec <;>
    simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, quarterTurn2,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]
private theorem formToVector_projectiveForm_eq_smul (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ formToVector (projectiveForm2 s) = c • projectiveVector (quarterTurn2 (p := p) • s) := by
  obtain ⟨c, hc, h⟩ := vectorToForm_projectiveVector_eq_smul (quarterTurn2 (p := p) • s)
  rw [quarterTurn_smul_smul] at h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← formToVector_vectorToForm (projective_vector_ne_zero (quarterTurn2 • s)), h, formToVector_smul hc (admissible_projectiveForm s),
      inv_smul_smul₀ hc]
theorem exists_gl_dual_coordinates : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (X : EquivariantFiltrationPair a) s, X.dualValuation.coordinateSetoid s = X.coordinateSetoid (γ • s) := by
  refine ⟨quarterTurn2, fun X s => ?_⟩
  obtain ⟨c, hc, hF⟩ := vectorToForm_projectiveVector_eq_smul (p := p) s
  obtain ⟨c', hc', hH⟩ := formToVector_projectiveForm_eq_smul (p := p) s
  unfold EquivariantFiltrationPair.coordinateSetoid
  rw [dual_F, dual_H X (admissible_projectiveForm s), hF, hH, X.H_smul_weight c _ hc, X.F_smul_weight c' _ hc', box_comm]
private theorem limUnder_axioms (X : ℕ → EquivariantFiltrationPair a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0)
    atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    FiltrationPairAxioms a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X
        n).H φ := by
  have hTendstoNonzero := fun {v : CoordSpace p} (hWitness : v ≠ 0) =>
    tendsto_nhds_limUnder ⟨_, (tendsto_F_of_tendsto_f_zero hx hWitness).choose_spec.1⟩
  have hTendstoPhi := fun {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) =>
    tendsto_nhds_limUnder ⟨_, (tendsto_H_of_tendsto_h_zero hx' hφ).choose_spec.1⟩
  exact
  { F_equivariant2 := fun g d hd => tendsto_nhds_unique (((continuous_toFiltration a g).tendsto _).comp (hTendstoNonzero hd))
      ((hTendstoNonzero (by simpa using hd)).congr fun n => ((X n).F_equivariant2 g d hd).symm)
    H_equivariant := fun g φ hφ => tendsto_nhds_unique (((continuous_toFiltration a g).tendsto _).comp (hTendstoPhi hφ))
      ((hTendstoPhi (hφ.dualAction g)).congr fun n => ((X n).H_equivariant g φ hφ).symm)
    F_smul_weight := fun c d hc => congrArg (limUnder atTop) (funext fun n => (X n).F_smul_weight c d hc)
    H_smul_weight := fun c φ hc => congrArg (limUnder atTop) (funext fun n => (X n).H_smul_weight c φ hc)
    mean := by
      rw [← Filtration2.inner_indicator_top]
      exact gram_eq_zero_of_tendsto tendsto_const_nhds (hTendstoNonzero (e_ne_zero2 0)) fun n => (Filtration2.inner_indicator_top _).trans
          (X n).mean
    of_equiv2 := tendsto_nhds_unique (tendsto_translated_box_error_zero (hTendstoNonzero (e_ne_zero2 0)) (hTendstoPhi (admissible_coordForm 0)))
      (tendsto_const_nhds.congr fun n => Eq.symm (X n).of_equiv2)
    gram_F_F_eq_zero := gram_eq_zero_of_tendsto (hTendstoNonzero (e_ne_zero2 0)) (hTendstoNonzero (e_ne_zero2 1)) fun n => (X n).gram_F_F_eq_zero
    gram_F_H_eq_zero := gram_eq_zero_of_tendsto (hTendstoNonzero (e_ne_zero2 0)) (hTendstoPhi (admissible_coordForm 1)) fun n => (X n).gram_F_H_eq_zero
    gram_H_H_eq_zero := gram_eq_zero_of_tendsto (hTendstoPhi (admissible_coordForm 0)) (hTendstoPhi (admissible_coordForm 1)) fun n => (X n).gram_H_H_eq_zero
    F_add_box_eq := tendsto_nhds_unique (tendsto_translated_box_error_zero (hTendstoNonzero e_zero_add_e_one_ne_zero) (hTendstoNonzero (e_ne_zero2 1)))
      ((tendsto_translated_box_error_zero (hTendstoNonzero (e_ne_zero2 0)) (hTendstoNonzero (e_ne_zero2 1))).congr fun n => (X n).F_add_box_eq.symm)
    H_add_box_eq := tendsto_nhds_unique (tendsto_translated_box_error_zero (hTendstoPhi admissible_coordForm_zero_add_one) (hTendstoPhi (admissible_coordForm 1)))
      ((tendsto_translated_box_error_zero (hTendstoPhi (admissible_coordForm 0)) (hTendstoPhi (admissible_coordForm 1))).congr fun n => (X n).H_add_box_eq.symm)
          }
theorem exists_limit_of_cauchy (X : ℕ → EquivariantFiltrationPair a) (hc : ∀ m n,
    Compatible3 (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : EquivariantFiltrationPair a,
        Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (Y.h 0)) ∧
      ∀ W, (∀ n, Compatible3 (X n) W) → Compatible3 Y W := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 h ε hε).imp fun N hN m hm n hn => by
      rw [dist_h_eq_dist_f_of_compatible (hc m n)]; exact hN m hm n hn)
  have hf := tendsto_nhds_limUnder ⟨x, hx⟩
  have hh := tendsto_nhds_limUnder ⟨x', hx'⟩
  exact ⟨(limUnder_axioms X hx hx').final_consequence, hf, hh, fun W hW => compatible_of_tendsto hf hh hW⟩
theorem Le.of_tendsto {X Y : ℕ → EquivariantFiltrationPair a} {X' Y' : EquivariantFiltrationPair a} (h : ∀ n, Le (X n) (Y n))
    (hXBound9 : ∀ m n, Compatible3 (X m) (X n)) (hXY : ∀ m n, Compatible3 (X m) (Y n)) (hPairwiseY : ∀ m n,
        Compatible3 (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝
        (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hTendstoFst := (tendsto_translated_box_error_zero hY.1 hX.2).congr fun n => ((hD n).cancel_left2.1).symm
  have hTendstoSnd := (tendsto_translated_box_error_zero hY.2 hX.1).congr fun n => ((hD n).cancel_left2.2).symm
  set L := (limUnder_axioms D hTendstoFst hTendstoSnd).final_consequence
  have hLfZero : L.f 0 = Y'.f 0 ⊞₂ X'.h 0 := hTendstoFst.limUnder_eq
  have hLhZero : L.h 0 = Y'.h 0 ⊞₂ X'.f 0 := hTendstoSnd.limUnder_eq
  have hYX : Compatible3 Y' X' :=
    compatible_of_tendsto hY.1 hY.2 fun n => (compatible_of_tendsto hX.1 hX.2 fun m => hXY m n).symm
  refine ⟨L, compatible_of_tendsto hX.1 hX.2 fun n => (compatible_of_tendsto (hLfZero ▸ hTendstoFst) (hLhZero ▸ hTendstoSnd) fun m =>
    (hD m).compatible_right_of_sum (hXBound9 m n) (hXY n m).symm).symm, ?_, ?_⟩
  · rw [hLfZero, box_comm, X'.of_equiv2.symm.box_opposite_cancel hYX.1.symm]
  · rw [hLhZero, box_comm, X'.of_equiv2.box_opposite_cancel hYX.2.1]
theorem exists_pair_of_opposite_families (Q : VectorFiltrationSystem a) (Q' : VectorFiltrationSystem (a.comp (tau2 p))) (h : Filtration2.IsOpposite (Q.F (e p 0)) (Q'.F
    (e p 0)))
    (h' : pairing2 (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : EquivariantFiltrationPair a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, IsAdmissibleForm p φ → X.H φ = Q'.F (formToVector φ) := by
  classical
  have m : FiltrationPairAxioms a Q.F fun φ => if IsAdmissibleForm p φ then Q'.F (formToVector φ) else 0 :=
  { F_equivariant2 := Q.F_equivariant2, F_smul_weight := Q.F_smul_weight, mean := Q.mean, gram_F_F_eq_zero := Q.gram_F_F_eq_zero, F_add_box_eq := Q.F_add_box_eq
    H_equivariant := fun g φ hφ => by
      rw [if_pos hφ, if_pos (hφ.dualAction g), ← tau_apply_formToVector g hφ, ← Q'.F_equivariant2 _ _ (formToVector_ne_zero hφ),
          GroupAction2.induced_comp,
        tau_tau]
    H_smul_weight := fun c φ hc => by
      by_cases hφ : IsAdmissibleForm p φ
      · rw [if_pos (hφ.smul hc), if_pos hφ, formToVector_smul hc hφ, Q'.F_smul_weight c _ hc]
      · rw [if_neg (mt (admissible_smul_iff2 hc).1 hφ), if_neg hφ]
    of_equiv2 := by rw [if_pos (admissible_coordForm 0), formToVector_coordForm]; exact h
    gram_F_H_eq_zero := by rw [if_pos (admissible_coordForm 1), formToVector_coordForm]; exact h'
    gram_H_H_eq_zero := by rw [if_pos (admissible_coordForm 0), if_pos (admissible_coordForm 1), formToVector_coordForm,
        formToVector_coordForm];  exact Q'.gram_F_F_eq_zero
    H_add_box_eq := by
      rw [if_pos admissible_coordForm_zero_add_one, if_pos (admissible_coordForm 1), if_pos (admissible_coordForm 0),
          formToVector_coordForm_zero_add_one,
        formToVector_coordForm, formToVector_coordForm]
      exact Q'.F_add_box_eq }
  exact ⟨m.final_consequence, fun _ => rfl, fun φ hφ => if_pos hφ⟩
end EquivariantFiltrationPair
namespace EquivariantDimensionMap.AffineCompatible
open EquivariantFiltrationPair
variable {d : EquivariantDimensionMap a b} {X Y Z : EquivariantFiltrationPair a} {X' Y' Z' : EquivariantFiltrationPair b}
theorem eval_pairing_cancels (h : d.AffineCompatible X X') : d.CancelsOnSteps X := by
  unfold EquivariantDimensionMap.CancelsOnSteps; rw [← h.1, ← h.2]; exact X'.of_equiv2
theorem F (h : d.AffineCompatible X X') {v} (hWitness : v ≠ 0) : X'.F v = d.toFiltration3 (X.F v) :=
  (show Eqv X' (X.map d h.eval_pairing_cancels) from h).F hWitness
theorem H (h : d.AffineCompatible X X') {φ} (hφ : IsAdmissibleForm p φ) : X'.H φ = d.toFiltration3 (X.H φ) :=
  (show Eqv X' (X.map d h.eval_pairing_cancels) from h).H hφ
theorem coordinateSetoid (h : d.AffineCompatible X X') (s) : X'.coordinateSetoid s = d.toFiltration3 (X.coordinateSetoid s) := by
  have z : ∀ {N : FiniteRankModel.{0} K} {b : GroupAction2 (finitaryGL p) N} (W : EquivariantFiltrationPair b),
      pairing2 (W.F (projectiveVector s)) (W.H (projectiveForm2 s)) = 0 :=
    fun W => by rw [W.compatible_refl.gram_F_H_of_ne_zero (admissible_projectiveForm s) (projective_vector_ne_zero s),
        if_pos (projectiveForm_vector_eq_zero_iff.2 rfl)]
  have e : pairing2 (d.toFiltration3 (X.F (projectiveVector s))) (d.toFiltration3 (X.H (projectiveForm2 s))) ≤ pairing2 (X.F (projectiveVector s)) (X.H (projectiveForm2
      s)) := by
    rw [← h.F (projective_vector_ne_zero s), ← h.H (admissible_projectiveForm s), z, z]
  unfold EquivariantFiltrationPair.coordinateSetoid
  rw [h.F (projective_vector_ne_zero s), h.H (admissible_projectiveForm s)]
  exact (congrArg ((1 / 2 : ℝ≥0) • ·) (toFiltration_box_of_gram_le d.toDimensionPreservingMap e)).symm.trans (toFiltration_smul d.toDimensionPreservingMap _
      _).symm
theorem trans {d' : EquivariantDimensionMap b c} {X'' : EquivariantFiltrationPair c} (h : d.AffineCompatible X X') (h' : d'.AffineCompatible X' X'') :
    (d.trans d').AffineCompatible X X'' :=
  ⟨by rw [EquivariantDimensionMap.toFiltration_trans, ← h.1, ← h'.1], by rw [EquivariantDimensionMap.toFiltration_trans, ← h.2, ← h'.2]⟩
theorem congr (h : d.AffineCompatible X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.AffineCompatible Y Y' :=
  ⟨by rw [← hY.1, ← hX.1]; exact h.1, by rw [← hY.2, ← hX.2]; exact h.2⟩
theorem realizations_compatible (h : d.AffineCompatible X X') (h' : d.AffineCompatible Y Y') (hc : Compatible3 X Y) :
    Compatible3 X' Y' ∧ pairing4 X' Y' = pairing4 X Y := by
  have k := fun {z} (hz : Y.cancelsAt 0 z) => map_cancellation_and_gram d.toDimensionPreservingMap h'.eval_pairing_cancels hz
  have f₁ : X'.f 1 = d.toFiltration3 (X.f 1) := h.F (e_ne_zero2 1)
  have h₁ : X'.h 1 = d.toFiltration3 (X.h 1) := h.H (admissible_coordForm 1)
  rw [Compatible3, cancelsAt, cancelsAt, cancelsAt, cancelsAt, pairing4, pairing4, h'.1, h'.2, h.1, h.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.AffineCompatible X X') (t : ℝ≥0) : d.AffineCompatible (t • X) (t • X') :=
  ⟨by show t • X'.f 0 = d.toFiltration3 (t • X.f 0); rw [h.1]; exact (toFiltration_smul d.toDimensionPreservingMap t _).symm,
    by show t • X'.h 0 = d.toFiltration3 (t • X.h 0); rw [h.2]; exact (toFiltration_smul d.toDimensionPreservingMap t _).symm⟩
theorem sum2 (h : d.AffineCompatible X X') (h' : d.AffineCompatible Y Y') (hs : IsCompatibleSum X Y Z) (hs' : IsCompatibleSum X' Y' Z') :
    d.AffineCompatible Z Z' := by
  have k := fun {z} (hz : Y.cancelsAt 0 z) => map_cancellation_and_gram d.toDimensionPreservingMap h'.eval_pairing_cancels hz
  exact ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1]; exact (toFiltration_box_of_gram_le d.toDimensionPreservingMap (k hs.1.1).2.1.le).symm,
    by rw [hs'.2.2, hs.2.2, h.2, h'.2]; exact (toFiltration_box_of_gram_le d.toDimensionPreservingMap (k hs.1.2.1).2.2.le).symm⟩
theorem cancel_left2 (h : d.AffineCompatible X X') (h' : d.AffineCompatible Z Z') (hs : IsCompatibleSum X Y Z) (hs' : IsCompatibleSum X' Y' Z') :
    d.AffineCompatible Y Y' := by
  have kf : X.cancelsAt 0 (Z.f 0)
      := by rw [hs.2.1]; exact X.of_equiv2.compatible_box X.of_equiv2.compatible_left hs.1.symm.1
  have hZhZero : X.cancelsAt 0 (Z.h 0)
      := by rw [hs.2.2]; exact X.of_equiv2.compatible_box X.of_equiv2.compatible_right hs.1.symm.2.1
  exact ⟨by rw [hs'.cancel_left2.1, hs.cancel_left2.1, h.2, h'.1,
      map_box_H_of_cancels d h.eval_pairing_cancels (admissible_coordForm 0) (coordForm_e_ne_zero 0) kf],
    by rw [hs'.cancel_left2.2, hs.cancel_left2.2, h.1, h'.2,
        map_box_F_of_cancels d h.eval_pairing_cancels (admissible_coordForm 0) (coordForm_e_ne_zero 0) hZhZero]⟩
theorem dualValuation (h : d.AffineCompatible X X') : (d.upper_companion (tau2 p)).AffineCompatible X.dualValuation X'.dualValuation := by
  unfold EquivariantDimensionMap.AffineCompatible
  rw [dual_f, dual_f, dual_h, dual_h, EquivariantDimensionMap.toFiltration_restrict, EquivariantDimensionMap.toFiltration_restrict]
  exact ⟨h.2, h.1⟩
theorem upper_companion (h : d.AffineCompatible X X') (ι) : (d.upper_companion (reindexHom p ι)).AffineCompatible (X.upper_companion ι) (X'.upper_companion ι) :=
  ⟨by rw [reindex_f, reindex_f, EquivariantDimensionMap.toFiltration_restrict]; exact h.F (e_ne_zero2 _),
    by rw [reindex_h, reindex_h, EquivariantDimensionMap.toFiltration_restrict]; exact h.H (admissible_coordForm _)⟩
end EquivariantDimensionMap.AffineCompatible
def VectorFiltrationSystem.HasDefectBound (Q : VectorFiltrationSystem a) (G : EquivariantFiltrationPair a) : Prop
    := G.cancelsAt 0 (Q.F (e p 0)) ∧ G.cancelsAt 0 (Q.F (e p 1))
def VectorFiltrationSystem.AvoidsZeroDirection (Q : VectorFiltrationSystem a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.toFiltration3 (swapCoords p 0 n) ξ = ξ) → pairing2 (Q.F (e p 0)) ξ ≤ 0
theorem EquivariantFiltrationPair.compatible_of_component_families {X G : EquivariantFiltrationPair a} {Q : VectorFiltrationSystem a} {Q' : VectorFiltrationSystem (a.comp (tau2 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i,
        X.h i = Q'.F (e p i)) (hQ : Q.HasDefectBound G) (hQ' : Q'.HasDefectBound G.dualValuation) :
    X.Compatible3 G :=
  ⟨by rw [h 0]; exact hQ.1, by rw [h' 0]; simpa using hQ'.1.symm, by rw [h 1]; exact hQ.2,
    by rw [h' 1]; simpa using hQ'.2.symm⟩
end AuxiliaryTheory.PrimeCoordinates
