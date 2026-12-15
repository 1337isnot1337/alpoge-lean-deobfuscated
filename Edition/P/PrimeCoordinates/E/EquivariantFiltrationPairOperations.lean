/- Reading edition
Defines operations on equivariant vector and covector filtration pairs and proves
compatibility, order, transport, and convergence properties using their basis coordinates.
-/

module

public import P.PrimeCoordinates.C.CompatibleVectorHyperplaneSystems
import P.PrimeCoordinates.C.CompatiblePairsAndLimitStability
import P.Filtrations.O.OppositeFiltrationSumCompatibility
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace PairCompatibility

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : FiniteRankModel.{0} K}
variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} {c : GroupAction2 (finitaryGL p) P}
structure FiltrationPairAxioms (a : GroupAction2 (finitaryGL p) M) (F : CoordSpace p → M.F) (H : CoordDual p → M.F) : Prop where
  F_equivariant : ∀ (g : finitaryGL p) d, d ≠ 0 → a.toFiltration3 g (F d) = F (g.1 d)
  G_equivariant : ∀ (g : finitaryGL p) φ, IsAdmissibleForm p φ → a.toFiltration3 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul_weight : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul_weight : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).mean2 = 0
  of_equiv2 : Filtration2.IsOpposite (F (e p 0)) (H (coordForm2 p 0))
  inner_zero_left3 : pairing2 (F (e p 0)) (F (e p 1)) = 0
  inner_zero_middle : pairing2 (F (e p 0)) (H (coordForm2 p 1)) = 0
  inner_zero_right3 : pairing2 (H (coordForm2 p 0)) (H (coordForm2 p 1)) = 0
  F_add_box_eq : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  G_add_box_eq : H (coordForm2 p 0 + coordForm2 p 1) ⊞₂ H (coordForm2 p 1) = H (coordForm2 p 0) ⊞₂ H (coordForm2 p 1)
def FiltrationPairAxioms.final_consequence {F H} (h : FiltrationPairAxioms a F H) : EquivariantFiltrationPair a := { h with F := F, H := H }
def EquivariantDimensionMap.CancelsOnSteps (d : EquivariantDimensionMap a b) (X : EquivariantFiltrationPair a) : Prop := Filtration2.IsOpposite (d.toFiltration3 (X.f 0)) (d.toFiltration3 (X.h 0))
def EquivariantDimensionMap.AffineCompatible (d : EquivariantDimensionMap a b) (X : EquivariantFiltrationPair a) (Y : EquivariantFiltrationPair b) : Prop :=
  Y.f 0 = d.toFiltration3 (X.f 0) ∧ Y.h 0 = d.toFiltration3 (X.h 0)
namespace EquivariantFiltrationPair
variable {X Y Z : EquivariantFiltrationPair a}
private theorem ext_of_F_H (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem smul_axioms (t : ℝ≥0) (X : EquivariantFiltrationPair a) : FiltrationPairAxioms a (fun d => t • X.F d) fun φ => t • X.H φ where
  F_equivariant g d hd := by rw [transfer_smul, X.F_equivariant g d hd]
  G_equivariant g φ hφ := by rw [transfer_smul, X.G_equivariant g φ hφ]
  F_smul_weight c d hc := by rw [X.F_smul_weight c d hc]
  H_smul_weight c φ hc := by rw [X.H_smul_weight c φ hc]
  mean := by rw [Filtration2.degree_smul, X.mean, mul_zero]
  of_equiv2 := X.of_equiv2.smul t
  inner_zero_left3 := by rw [inner_smul_smul, X.inner_zero_left3, mul_zero]
  inner_zero_middle := by rw [inner_smul_smul, X.inner_zero_middle, mul_zero]
  inner_zero_right3 := by rw [inner_smul_smul, X.inner_zero_right3, mul_zero]
  F_add_box_eq := by rw [← smul_box, ← smul_box, X.F_add_box_eq]
  G_add_box_eq := by rw [← smul_box, ← smul_box, X.G_add_box_eq]
def smul (t : ℝ≥0) (X : EquivariantFiltrationPair a) : EquivariantFiltrationPair a := (smul_axioms t X).final_consequence
instance : SMul ℝ≥0 (EquivariantFiltrationPair a) := ⟨smul⟩
@[simp] theorem smul_F (t : ℝ≥0) (X : EquivariantFiltrationPair a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smul_H (t : ℝ≥0) (X : EquivariantFiltrationPair a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem box_axioms (h : Compatible3 X Y) : FiltrationPairAxioms a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  F_equivariant g d hd := by rw [transfer_add_of_inner_eq, X.F_equivariant g d hd, Y.F_equivariant g d hd]
  G_equivariant g φ hφ := by rw [transfer_add_of_inner_eq, X.G_equivariant g φ hφ, Y.G_equivariant g φ hφ]
  F_smul_weight c d hc := by rw [X.F_smul_weight c d hc, Y.F_smul_weight c d hc]
  H_smul_weight c φ hc := by rw [X.H_smul_weight c φ hc, Y.H_smul_weight c φ hc]
  mean := by rw [Filtration2.degree_box, X.mean, Y.mean, add_zero]
  of_equiv2 := Y.of_equiv2.box X.of_equiv2 h.1 h.2.1
  inner_zero_left3 := gram_box_box_eq_zero X.of_equiv2 Y.of_equiv2 h.1 (cancelsAt_f_of_compatible X.compatible_refl 0 1) (cancelsAt_f_of_compatible h.symm 0 1) (cancelsAt_f_of_compatible h 0 1)
    (cancelsAt_f_of_compatible Y.compatible_refl 0 1) X.inner_zero_left3 (gram_f_f_eq_zero_of_ne h zero_ne_one) (gram_f_f_eq_zero_of_ne h.symm zero_ne_one) Y.inner_zero_left3
  inner_zero_middle := gram_box_box_eq_zero X.of_equiv2 Y.of_equiv2 h.1 (cancelsAt_h_of_compatible X.compatible_refl 0 1) (cancelsAt_h_of_compatible h.symm 0 1) (cancelsAt_h_of_compatible h 0 1)
    (cancelsAt_h_of_compatible Y.compatible_refl 0 1) X.inner_zero_middle (gram_f_h_eq_zero_of_ne h zero_ne_one) (gram_f_h_eq_zero_of_ne h.symm zero_ne_one) Y.inner_zero_middle
  inner_zero_right3 := gram_box_box_eq_zero X.of_equiv2.symm Y.of_equiv2.symm h.2.1.symm (cancelsAt_h_of_compatible X.compatible_refl 0 1).symm
    (cancelsAt_h_of_compatible h.symm 0 1).symm (cancelsAt_h_of_compatible h 0 1).symm (cancelsAt_h_of_compatible Y.compatible_refl 0 1).symm X.inner_zero_right3
    (gram_h_h_eq_zero_of_ne h zero_ne_one) (gram_h_h_eq_zero_of_ne h.symm zero_ne_one) Y.inner_zero_right3
  F_add_box_eq := by
    rw [box_interchange_F_F h (admissible_coordForm 0) (by simp) (e_ne_zero2 1) (by simp),
      box_interchange_F_F h (admissible_coordForm 0) (by simp) (e_ne_zero2 1) (by simp), X.F_add_box_eq, Y.F_add_box_eq]
  G_add_box_eq := by
    rw [box_interchange_H_H h (u := e p 0) admissible_coordForm_zero_add_one (by simp) (admissible_coordForm 1) (by simp),
      box_interchange_H_H h (u := e p 0) (admissible_coordForm 0) (by simp) (admissible_coordForm 1) (by simp), X.G_add_box_eq, Y.G_add_box_eq]
def box (X Y : EquivariantFiltrationPair a) (h : Compatible3 X Y) : EquivariantFiltrationPair a := (box_axioms h).final_consequence
@[simp] theorem box_F (h : Compatible3 X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem box_H (h : Compatible3 X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def IsCompatibleDecomposition (X Y Z : EquivariantFiltrationPair a) : Prop := Compatible3 X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : EquivariantFiltrationPair a) : Prop := ∃ Y, IsCompatibleDecomposition X Y Z
theorem is_sum_box (h : Compatible3 X Y) : IsCompatibleDecomposition X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem dual_axioms (X : EquivariantFiltrationPair a) :
    FiltrationPairAxioms (a.comp (tau2 p)) (fun d => X.H (vectorToForm d))
      fun φ => open Classical in if IsAdmissibleForm p φ then X.F (formToVector φ) else 0 where
  F_equivariant g d hd := by rw [GroupAction2.induced_comp, X.G_equivariant _ _ (admissible_vectorToForm hd), ← dualAction_tau_vectorToForm]
  G_equivariant g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.dualAction g), GroupAction2.induced_comp, X.F_equivariant _ _ (formToVector_ne_zero hφ), tau_apply_formToVector g hφ]
  F_smul_weight c d hc := by rw [vectorToForm_smul, X.H_smul_weight c _ hc]
  H_smul_weight c φ hc := by
    by_cases hφ : IsAdmissibleForm p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), formToVector_smul hc hφ, X.F_smul_weight c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (admissible_smul_iff2 hc).1 hφ)]
  mean := by rw [vectorToForm_e, X.firstMoment_H_eq_zero (admissible_coordForm 0)]
  of_equiv2 := by simpa only [vectorToForm_e, ite_eq_left (admissible_coordForm _), formToVector_coordForm] using X.of_equiv2.symm
  inner_zero_left3 := by simpa only [vectorToForm_e] using X.inner_zero_right3
  inner_zero_middle := by
    simpa only [vectorToForm_e, ite_eq_left (admissible_coordForm _), formToVector_coordForm] using gram_h_f_eq_zero_of_ne X.compatible_refl zero_ne_one
  inner_zero_right3 := by simpa only [ite_eq_left (admissible_coordForm _), formToVector_coordForm] using X.inner_zero_left3
  F_add_box_eq := by simpa only [vectorToForm_e_zero_add_e_one, vectorToForm_e] using X.G_add_box_eq
  G_add_box_eq := by
    simpa only [ite_eq_left (admissible_coordForm _), ite_eq_left admissible_coordForm_zero_add_one, formToVector_coordForm, formToVector_coordForm_zero_add_one] using X.F_add_box_eq
def dualValuation (X : EquivariantFiltrationPair a) : EquivariantFiltrationPair (a.comp (tau2 p)) := (dual_axioms X).final_consequence
theorem dual_F (X : EquivariantFiltrationPair a) (d) : X.dualValuation.F d = X.H (vectorToForm d) := rfl
theorem dual_H (X : EquivariantFiltrationPair a) {φ} (h : IsAdmissibleForm p φ) : X.dualValuation.H φ = X.F (formToVector φ) := ite_eq_left h
@[simp] theorem dual_f (X : EquivariantFiltrationPair a) (i) : X.dualValuation.f i = X.h i := by
  rw [f, dual_F X, vectorToForm_e]
@[simp] theorem dual_h (X : EquivariantFiltrationPair a) (i) : X.dualValuation.h i = X.f i := by
  rw [h, dual_H X (admissible_coordForm i), formToVector_coordForm]
theorem reindex_axioms (X : EquivariantFiltrationPair a) (ι : ℕ ↪ ℕ) :
    FiltrationPairAxioms (a.comp (reindexHom p ι)) (fun d => X.F (embedVector ι d)) fun φ => X.H (embedForm ι φ) := by
  obtain ⟨g, hWitness, hφ⟩ := exists_renaming_transport (p := p) ι
  have f₀ : X.F (embedVector ι (e p 0)) = a.toFiltration3 g (X.f 0) := by rw [X.F_equivariant g _ (e_ne_zero2 0), hWitness _ (by simp)]
  have f₁ : X.F (embedVector ι (e p 1)) = a.toFiltration3 g (X.f 1) := by rw [X.F_equivariant g _ (e_ne_zero2 1), hWitness _ (by simp)]
  have f₂ : X.F (embedVector ι (e p 0 + e p 1)) = a.toFiltration3 g (X.F (e p 0 + e p 1)) := by
    rw [X.F_equivariant g _ e_zero_add_e_one_ne_zero, hWitness _ (by simp)]
  have h₀ : X.H (embedForm ι (coordForm2 p 0)) = a.toFiltration3 g (X.h 0) := by rw [X.G_equivariant g _ (admissible_coordForm 0), ← hφ _ (by simp)]
  have h₁ : X.H (embedForm ι (coordForm2 p 1)) = a.toFiltration3 g (X.h 1) := by rw [X.G_equivariant g _ (admissible_coordForm 1), ← hφ _ (by simp)]
  have h₂ : X.H (embedForm ι (coordForm2 p 0 + coordForm2 p 1)) = a.toFiltration3 g (X.H (coordForm2 p 0 + coordForm2 p 1)) := by
    rw [X.G_equivariant g _ admissible_coordForm_zero_add_one, ← hφ _ (by simp)]
  exact {
    F_equivariant g d hd := by
      rw [GroupAction2.induced_comp, X.F_equivariant _ _ ((map_ne_zero_iff _ (map_injective2 ι)).2 hd), reindexHom_embedVector]
    G_equivariant g φ hφ := by rw [GroupAction2.induced_comp, X.G_equivariant _ _ (hφ.embedForm ι), ← dualAction_reindexHom_embedForm]
    F_smul_weight c d hc := by rw [LinearMap.map_smul, X.F_smul_weight c _ hc]
    H_smul_weight c φ hc := by rw [embedForm_smul, X.H_smul_weight c _ hc]
    mean := by rw [embedVector_e, X.degree_norm_embed (e_ne_zero2 _)]
    of_equiv2 := by rw [f₀, h₀]; exact (isoTransfer_equiv _ _).2 X.of_equiv2
    inner_zero_left3 := by rw [f₀, f₁]; exact (gram_mapFiltration _ _ _ _).trans X.inner_zero_left3
    inner_zero_middle := by rw [f₀, h₁]; exact (gram_mapFiltration _ _ _ _).trans X.inner_zero_middle
    inner_zero_right3 := by rw [h₀, h₁]; exact (gram_mapFiltration _ _ _ _).trans X.inner_zero_right3
    F_add_box_eq := by rw [f₀, f₁, f₂, ← transfer_add_of_inner_eq, ← transfer_add_of_inner_eq, X.F_add_box_eq]
    G_add_box_eq := by rw [h₀, h₁, h₂, ← transfer_add_of_inner_eq, ← transfer_add_of_inner_eq, X.G_add_box_eq] }
def upper_companion (X : EquivariantFiltrationPair a) (ι : ℕ ↪ ℕ) : EquivariantFiltrationPair (a.comp (reindexHom p ι)) := (reindex_axioms X ι).final_consequence
@[simp] theorem reindex_f (X : EquivariantFiltrationPair a) (ι i) : (X.upper_companion ι).f i = X.f (ι i) := congrArg X.F (embedVector_e ι i)
@[simp] theorem reindex_h (X : EquivariantFiltrationPair a) (ι i) : (X.upper_companion ι).h i = X.h (ι i) := congrArg X.H (embedForm_coordForm ι i)
theorem map_axioms (d : EquivariantDimensionMap a b) (h : d.CancelsOnSteps X) :
    FiltrationPairAxioms b (fun v => d.toFiltration3 (X.F v)) fun φ => d.toFiltration3 (X.H φ) := by
  have kf := cancelsAt_f_of_compatible X.compatible_refl 0 1
  have hZeroOne := cancelsAt_h_of_compatible X.compatible_refl 0 1
  have s₀ := admissible_coordForm (p := p) 0
  have s₁ := admissible_coordForm (p := p) 1
  have s₂ := admissible_coordForm_zero_add_one (p := p)
  exact {
    F_equivariant g v hWitness := by rw [← d.toFiltration_equivariant, X.F_equivariant g v hWitness]
    G_equivariant g φ hφ := by rw [← d.toFiltration_equivariant, X.G_equivariant g φ hφ]
    F_smul_weight c v hc := by rw [X.F_smul_weight c v hc]
    H_smul_weight c φ hc := by rw [X.H_smul_weight c φ hc]
    mean := (firstMoment_toFiltration _ _).trans X.mean
    of_equiv2 := h
    inner_zero_left3 := (inner_comm _ _).trans ((map_cancellation_and_gram _ h kf).2.1.trans ((inner_comm _ _).trans X.inner_zero_left3))
    inner_zero_middle := (inner_comm _ _).trans ((map_cancellation_and_gram _ h hZeroOne).2.1.trans ((inner_comm _ _).trans X.inner_zero_middle))
    inner_zero_right3 := (inner_comm _ _).trans ((map_cancellation_and_gram _ h hZeroOne).2.2.trans ((inner_comm _ _).trans X.inner_zero_right3))
    F_add_box_eq := by
      have k : Filtration2.CancelsOnSteps (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.compatible_refl.cancelsOnSteps_F s₀ (by simp) (e_ne_zero2 1) (.inl (by simp))
      rw [box_comm, ← map_box_F_of_cancels d h s₀ (by simp) k, box_comm, X.F_add_box_eq, box_comm,
        map_box_F_of_cancels d h s₀ (by simp) kf, box_comm]
    G_add_box_eq := by
      have k : Filtration2.CancelsOnSteps (X.f 0) (X.H (coordForm2 p 0 + coordForm2 p 1)) (X.h 1) :=
        X.compatible_refl.cancelsOnSteps_H s₂ (by simp) s₁ (.inl (by simp))
      rw [box_comm, ← map_box_H_of_cancels d h s₂ (by simp) k, box_comm, X.G_add_box_eq, box_comm,
        map_box_H_of_cancels d h s₀ (by simp) hZeroOne, box_comm] }
def map (X : EquivariantFiltrationPair a) (d : EquivariantDimensionMap a b) (h : d.CancelsOnSteps X) : EquivariantFiltrationPair b := (map_axioms d h).final_consequence
theorem pushforward_preserves_opposites (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : i.pushforward2.CancelsOnSteps X := (isoTransfer_equiv _ _).2 X.of_equiv2
def transfer3 (X : EquivariantFiltrationPair a) (i : EquivariantEmbedding a b) : EquivariantFiltrationPair b := X.map i.pushforward2 (pushforward_preserves_opposites i X)
@[simp] theorem transfer_F (X : EquivariantFiltrationPair a) (i : EquivariantEmbedding a b) (v) : (X.transfer3 i).F v = i.toFiltration3 (X.F v) := rfl
@[simp] theorem transfer_H (X : EquivariantFiltrationPair a) (i : EquivariantEmbedding a b) (φ) : (X.transfer3 i).H φ = i.toFiltration3 (X.H φ) := rfl
theorem affine_compatible_map (d : EquivariantDimensionMap a b) (h : d.CancelsOnSteps X) : d.AffineCompatible X (X.map d h) := ⟨rfl, rfl⟩
theorem affine_compatible_transfer (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : i.pushforward2.AffineCompatible X (X.transfer3 i) := ⟨rfl, rfl⟩
theorem transfer_smul3 (i : EquivariantEmbedding a b) (t : ℝ≥0) (X : EquivariantFiltrationPair a) : (t • X).transfer3 i = t • X.transfer3 i :=
  ext_of_F_H (fun _ => isoTransfer_smul i.hom (i.size2 Unit) t _) fun _ => isoTransfer_smul i.hom (i.size2 Unit) t _
theorem transfer_dual (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : X.dualValuation.transfer3 (i.upper_companion (tau2 p)) = (X.transfer3 i).dualValuation :=
  ext_of_F_H (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.toFiltration3 (IsAdmissibleForm p φ) _ _).trans (if_congr Iff.rfl rfl (isoTransfer_zero i.hom (i.size2 Unit)))
theorem dual_smul (t : ℝ≥0) (X : EquivariantFiltrationPair a) : (t • X).dualValuation = t • X.dualValuation :=
  ext_of_F_H (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (IsAdmissibleForm p φ) _ _).trans (if_congr Iff.rfl rfl (MetricCone.smul_zero2 t))).symm
theorem reindex_smul (t : ℝ≥0) (X : EquivariantFiltrationPair a) (ι) : (t • X).upper_companion ι = t • X.upper_companion ι := rfl

theorem Compatible3.smul (h : Compatible3 X Y) (s t : ℝ≥0) : Compatible3 (s • X) (t • Y) :=
  have k : ∀ {z}, Y.cancelsAt 0 z → (t • Y).cancelsAt 0 (s • z) := fun hz => Y.of_equiv2.compatible_smul_pair (Y.of_equiv2.compatible_smul hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem IsCompatibleDecomposition.box_eqv (h : IsCompatibleDecomposition X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem IsCompatibleDecomposition.f_eq_box (h : IsCompatibleDecomposition X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.box_eqv.F (e_ne_zero2 i)
private theorem IsCompatibleDecomposition.h_eq_box (h : IsCompatibleDecomposition X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.box_eqv.H (admissible_coordForm i)
private theorem IsCompatibleDecomposition.recover_right_coordinates (h : IsCompatibleDecomposition X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.f_eq_box, h.h_eq_box, box_comm (X.f i), box_comm (X.h i), (isOpposite_f_h X i).box_opposite_cancel (cancelsAt_f_of_compatible h.1.symm i i),
    (isOpposite_f_h X i).symm.box_opposite_cancel (cancelsAt_h_of_compatible h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem IsCompatibleDecomposition.realizations_compatible {W} (h : IsCompatibleDecomposition X Y Z) (hX : Compatible3 X W) (hY : Compatible3 Y W) : Compatible3 Z W := by
  rw [Compatible3, h.f_eq_box, h.h_eq_box, h.f_eq_box, h.h_eq_box]
  exact ⟨W.of_equiv2.compatible_box hX.1 hY.1, W.of_equiv2.compatible_box hX.2.1 hY.2.1, W.of_equiv2.compatible_box hX.2.2.1 hY.2.2.1,
    W.of_equiv2.compatible_box hX.2.2.2 hY.2.2.2⟩
theorem IsCompatibleDecomposition.compatible_right_of_sum {W} (h : IsCompatibleDecomposition X Y Z) (hX : Compatible3 X W) (hDataZ : Compatible3 Z W) : Compatible3 Y W := by
  rw [Compatible3, (h.recover_right_coordinates 0).1, (h.recover_right_coordinates 0).2, (h.recover_right_coordinates 1).1, (h.recover_right_coordinates 1).2]
  exact ⟨W.of_equiv2.compatible_box hDataZ.1 hX.2.1, W.of_equiv2.compatible_box hDataZ.2.1 hX.1, W.of_equiv2.compatible_box hDataZ.2.2.1 hX.2.2.2,
    W.of_equiv2.compatible_box hDataZ.2.2.2 hX.2.2.1⟩
theorem IsCompatibleDecomposition.symm (h : IsCompatibleDecomposition X Y Z) : IsCompatibleDecomposition Y X Z :=
  ⟨h.1.symm, h.2.1.trans (box_comm _ _), h.2.2.trans (box_comm _ _)⟩
theorem IsCompatibleDecomposition.F (h : IsCompatibleDecomposition X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.box_eqv.F hd
theorem IsCompatibleDecomposition.H (h : IsCompatibleDecomposition X Y Z) {φ} (hφ : IsAdmissibleForm p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.box_eqv.H hφ
theorem IsCompatibleDecomposition.coordinateSetoid (h : IsCompatibleDecomposition X Y Z) (s) : Z.coordinateSetoid s = X.coordinateSetoid s ⊞₂ Y.coordinateSetoid s := by
  rw [EquivariantFiltrationPair.coordinateSetoid, h.F (projectiveVector_ne_zero s), h.H (admissible_projectiveForm s),
    box_interchange_F_H h.1 (projectiveVector_ne_zero s) (admissible_projectiveForm s) (projectiveForm_vector_eq_zero_iff.2 rfl), smul_box]
  rfl
theorem IsCompatibleDecomposition.pairing4 {W} (h : IsCompatibleDecomposition X Y Z) (hX : Compatible3 X W) (hY : Compatible3 Y W) :
    pairing4 Z W = pairing4 X W + pairing4 Y W := by
  rw [EquivariantFiltrationPair.pairing4, h.2.1, inner_comm, W.of_equiv2.inner_box_of_compatible hX.1 hY.1, inner_comm (W.f 0), inner_comm (W.f 0)]
theorem IsCompatibleDecomposition.cancel_left2 (h : IsCompatibleDecomposition X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.recover_right_coordinates 0
theorem IsCompatibleDecomposition.smul (h : IsCompatibleDecomposition X Y Z) (t : ℝ≥0) : IsCompatibleDecomposition (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (smul_box _ _ _), (congrArg (t • ·) h.2.2).trans (smul_box _ _ _)⟩
theorem is_sum_smul_add (X : EquivariantFiltrationPair a) (s t : ℝ≥0) : IsCompatibleDecomposition (s • X) (t • X) ((s + t) • X) :=
  ⟨X.compatible_refl.smul s t, (smul_box_smul_same _ _ _).symm, (smul_box_smul_same _ _ _).symm⟩
theorem smul_projective_coordinate (t : ℝ≥0) (X : EquivariantFiltrationPair a) (s) : (t • X).coordinateSetoid s = t • X.coordinateSetoid s := by
  rw [coordinateSetoid, coordinateSetoid, smul_F, smul_H, ← smul_box, ← mul_smul, ← mul_smul, mul_comm]
theorem smul_smul2 (s t : ℝ≥0) (X : EquivariantFiltrationPair a) : s • t • X = (s * t) • X :=
  ext_of_F_H (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem one_smul3 (X : EquivariantFiltrationPair a) : (1 : ℝ≥0) • X = X :=
  ext_of_F_H (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem Le.realizations_compatible (h : Le X Y) : Compatible3 X Y :=
  have ⟨_, hs⟩ := h
  (hs.realizations_compatible X.compatible_refl hs.1.symm).symm
theorem Le.refl2 (X : EquivariantFiltrationPair a) : Le X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, one_smul3] using is_sum_smul_add X 1 0⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : Compatible3 X Z) : Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : Compatible3 X E := (hE.compatible_right_of_sum (Le.realizations_compatible ⟨D, hD⟩).symm hc.symm).symm
  have hDE : Compatible3 D E := hD.compatible_right_of_sum hXE hE.1
  refine ⟨D.box E hDE, ((is_sum_box hDE).realizations_compatible hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.of_equiv2.box_assoc_of_compatible hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.of_equiv2.symm.box_assoc_of_compatible hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem smul_le_smul_of_le (X : EquivariantFiltrationPair a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using is_sum_smul_add X s (t - s)⟩
theorem Compatible3.dualValuation (h : Compatible3 X Y) : Compatible3 X.dualValuation Y.dualValuation := by
  simp only [Compatible3, cancelsAt, dual_f, dual_h]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem Compatible3.upper_companion (h : Compatible3 X Y) (ι) : Compatible3 (X.upper_companion ι) (Y.upper_companion ι) := by
  simp only [Compatible3, cancelsAt, reindex_f, reindex_h]
  exact ⟨cancelsAt_f_of_compatible h _ _, cancelsAt_h_of_compatible h _ _, cancelsAt_f_of_compatible h _ _, cancelsAt_h_of_compatible h _ _⟩
theorem Le.dualValuation (h : Le X Y) : Le X.dualValuation Y.dualValuation :=
  h.elim fun D hD => ⟨D.dualValuation, hD.1.dualValuation, by simpa only [dual_f] using hD.2.2, by simpa only [dual_h] using hD.2.1⟩
private theorem transfer_compatible_iff_aux (i : EquivariantEmbedding a b) : Compatible3 (X.transfer3 i) (Y.transfer3 i) ↔ Compatible3 X Y :=
  have k : ∀ {z}, (Y.transfer3 i).cancelsAt 0 (i.toFiltration3 z) ↔ Y.cancelsAt 0 z := mapFiltration_cancelsOnSteps_iff i.hom (i.size2 Unit)
  and_congr k (and_congr k (and_congr k k))
theorem Le.transfer3 (h : Le X Y) (i : EquivariantEmbedding a b) : Le (X.transfer3 i) (Y.transfer3 i) :=
  h.elim fun D hD => ⟨D.transfer3 i, (transfer_compatible_iff_aux i).2 hD.1,
    (congrArg i.toFiltration3 hD.2.1).trans (isoTransfer_add i.hom (i.size2 Unit) _ _),
    (congrArg i.toFiltration3 hD.2.2).trans (isoTransfer_add i.hom (i.size2 Unit) _ _)⟩
theorem transfer_compatible_iff (i : EquivariantEmbedding a b) : Compatible3 (X.transfer3 i) (Y.transfer3 i) ↔ Compatible3 X Y := transfer_compatible_iff_aux i
theorem transfer_projective_coordinate (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) (s) : (X.transfer3 i).coordinateSetoid s = i.toFiltration3 (X.coordinateSetoid s) :=
  ((isoTransfer_smul i.hom (i.size2 Unit) _ _).trans (congrArg _ (isoTransfer_add i.hom (i.size2 Unit) _ _))).symm
theorem exists_gl_dual_coordinates : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (X : EquivariantFiltrationPair a) s, X.dualValuation.coordinateSetoid s = X.coordinateSetoid (γ • s) := by
  refine ⟨PairCompatibility.coordinateTransform p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, hCEq⟩, c', hc', ec'⟩ := projectiveVector_reflect_form_duality s
  rw [coordinateSetoid, coordinateSetoid, dual_F, dual_H X (admissible_projectiveForm s), hCEq, ec', formToVector_vectorToForm (smul_ne_zero hc' (projectiveVector_ne_zero _)),
    X.F_smul_weight c' _ hc', X.H_smul_weight c _ hc, box_comm]
private theorem limUnder_axioms (X : ℕ → EquivariantFiltrationPair a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    FiltrationPairAxioms a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have hFTendsto : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun hWitness => tendsto_nhds_limUnder ((tendsto_F_of_tendsto_f_zero hx hWitness).imp fun _ h => h.1)
  have hHTendsto : ∀ {φ}, IsAdmissibleForm p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((tendsto_H_of_tendsto_h_zero hx' hφ).imp fun _ h => h.1)
  have f₀ := hFTendsto (e_ne_zero2 0)
  have f₁ := hFTendsto (e_ne_zero2 1)
  have h₀ := hHTendsto (admissible_coordForm 0)
  have h₁ := hHTendsto (admissible_coordForm 1)
  exact {
    F_equivariant g v hWitness := by
      have := ((continuous_toFiltration a g).tendsto _).comp (hFTendsto hWitness)
      simp only [Function.comp_def, EquivariantFiltrationPair.F_equivariant _ g v hWitness] at this
      exact this.limUnder_eq.symm
    G_equivariant g φ hφ := by
      have := ((continuous_toFiltration a g).tendsto _).comp (hHTendsto hφ)
      simp only [Function.comp_def, EquivariantFiltrationPair.G_equivariant _ g φ hφ] at this
      exact this.limUnder_eq.symm
    F_smul_weight c v hc := by simp only [EquivariantFiltrationPair.F_smul_weight _ c v hc]
    H_smul_weight c φ hc := by simp only [EquivariantFiltrationPair.H_smul_weight _ c φ hc]
    mean := by
      rw [← Filtration2.inner_indicator_top]
      exact gram_eq_zero_of_tendsto tendsto_const_nhds f₀ fun n => (Filtration2.inner_indicator_top _).trans (X n).mean
    of_equiv2 := tendsto_nhds_unique (tendsto_box_add2 f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).of_equiv2)
    inner_zero_left3 := gram_eq_zero_of_tendsto f₀ f₁ fun n => (X n).inner_zero_left3
    inner_zero_middle := gram_eq_zero_of_tendsto f₀ h₁ fun n => (X n).inner_zero_middle
    inner_zero_right3 := gram_eq_zero_of_tendsto h₀ h₁ fun n => (X n).inner_zero_right3
    F_add_box_eq := tendsto_nhds_unique (tendsto_box_add2 (hFTendsto e_zero_add_e_one_ne_zero) f₁)
      ((tendsto_box_add2 f₀ f₁).congr fun n => (X n).F_add_box_eq.symm)
    G_add_box_eq := tendsto_nhds_unique (tendsto_box_add2 (hHTendsto admissible_coordForm_zero_add_one) h₁)
      ((tendsto_box_add2 h₀ h₁).congr fun n => (X n).G_add_box_eq.symm) }
theorem exists_limit_of_cauchy (X : ℕ → EquivariantFiltrationPair a) (hc : ∀ m n, Compatible3 (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : EquivariantFiltrationPair a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, Compatible3 (X n) W) → Compatible3 Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, dist_h_eq_dist_f_of_compatible (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(limUnder_axioms X hf hh).final_consequence, hf, hh, fun W hW => compatible_of_tendsto hf hh hW⟩
theorem Le.of_tendsto {X Y : ℕ → EquivariantFiltrationPair a} {X' Y' : EquivariantFiltrationPair a} (h : ∀ n, Le (X n) (Y n))
    (hXBound9 : ∀ m n, Compatible3 (X m) (X n)) (hXY : ∀ m n, Compatible3 (X m) (Y n)) (hYLe3 : ∀ m n, Compatible3 (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, Compatible3 (D m) (X n) := fun m n => (hD m).compatible_right_of_sum (hXBound9 m n) (hXY n m).symm
  have hDYCompatible : ∀ m n, Compatible3 (D m) (Y n) := fun m n => (hD m).compatible_right_of_sum (hXY m n) (hYLe3 m n)
  have hDDCompatible : ∀ m n, Compatible3 (D m) (D n) := fun m n => (hD m).compatible_right_of_sum (hDX n m).symm (hDYCompatible n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (tendsto_box_add2 hY.1 hX.2).congr fun n => (hD n).cancel_left2.1.symm
  obtain ⟨D', hf, hh, hW⟩ := exists_limit_of_cauchy D hDDCompatible conv.cauchySeq
  exact ⟨D', (hW X' fun n => (compatible_of_tendsto hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((tendsto_box_add2 hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((tendsto_box_add2 hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem exists_pair_of_opposite_families (Q : VectorFiltrationSystem a) (Q' : VectorFiltrationSystem (a.comp (tau2 p))) (h : Filtration2.IsOpposite (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : pairing2 (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : EquivariantFiltrationPair a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, IsAdmissibleForm p φ → X.H φ = Q'.F (formToVector φ) := by
  classical
  have hm : FiltrationPairAxioms a Q.F fun φ => if IsAdmissibleForm p φ then Q'.F (formToVector φ) else 0 := {
    F_equivariant := Q.F_equivariant
    G_equivariant g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.dualAction g), ← tau_apply_formToVector g hφ, ← Q'.F_equivariant _ _ (formToVector_ne_zero hφ),
        GroupAction2.induced_comp, tau_tau]
    F_smul_weight := Q.F_smul_weight
    H_smul_weight c φ hc := by
      by_cases hφ : IsAdmissibleForm p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), formToVector_smul hc hφ, Q'.F_smul_weight c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (admissible_smul_iff2 hc).1 hφ)]
    mean := Q.mean
    of_equiv2 := by simpa only [ite_eq_left (admissible_coordForm _), formToVector_coordForm] using h
    inner_zero_left3 := Q.inner_zero_left3
    inner_zero_middle := by simpa only [ite_eq_left (admissible_coordForm _), formToVector_coordForm] using h'
    inner_zero_right3 := by simpa only [ite_eq_left (admissible_coordForm _), formToVector_coordForm] using Q'.inner_zero_left3
    F_add_box_eq := Q.F_add_box_eq
    G_add_box_eq := by
      simpa only [ite_eq_left (admissible_coordForm _), ite_eq_left admissible_coordForm_zero_add_one, formToVector_coordForm, formToVector_coordForm_zero_add_one]
        using Q'.F_add_box_eq }
  exact ⟨hm.final_consequence, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end EquivariantFiltrationPair
namespace EquivariantDimensionMap.AffineCompatible
open EquivariantFiltrationPair
variable {d : EquivariantDimensionMap a b} {X Y Z : EquivariantFiltrationPair a} {X' Y' Z' : EquivariantFiltrationPair b}
theorem eval_pairing_cancels (h : d.AffineCompatible X X') : d.CancelsOnSteps X := by rw [EquivariantDimensionMap.CancelsOnSteps, ← h.1, ← h.2]; exact X'.of_equiv2
theorem F (h : d.AffineCompatible X X') {v} (hWitness : v ≠ 0) : X'.F v = d.toFiltration3 (X.F v) :=
  Eqv.F (Y := X.map d h.eval_pairing_cancels) h hWitness
theorem H (h : d.AffineCompatible X X') {φ} (hφ : IsAdmissibleForm p φ) : X'.H φ = d.toFiltration3 (X.H φ) :=
  Eqv.H (Y := X.map d h.eval_pairing_cancels) h hφ
theorem coordinateSetoid (h : d.AffineCompatible X X') (s) : X'.coordinateSetoid s = d.toFiltration3 (X.coordinateSetoid s) := by
  obtain ⟨i, hi⟩ := exists_coordForm_ne_zero (projectiveVector_ne_zero s)
  have k := X.compatible_refl.cancelsOnSteps_H (admissible_coordForm i) hi (admissible_projectiveForm s) (.inl (projectiveForm_vector_eq_zero_iff.2 rfl))
  rw [EquivariantFiltrationPair.coordinateSetoid, h.F (projectiveVector_ne_zero s), h.H (admissible_projectiveForm s), box_comm,
    ← map_box_F_of_cancels d h.eval_pairing_cancels (admissible_coordForm i) hi k, box_comm]
  exact (toFiltration_smul d.toDimensionPreservingMap _ _).symm
theorem trans {d' : EquivariantDimensionMap b c} {X'' : EquivariantFiltrationPair c} (h : d.AffineCompatible X X') (h' : d'.AffineCompatible X' X'') :
    (d.trans d').AffineCompatible X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.AffineCompatible X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.AffineCompatible Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem realizations_compatible (h : d.AffineCompatible X X') (h' : d.AffineCompatible Y Y') (hc : Compatible3 X Y) :
    Compatible3 X' Y' ∧ pairing4 X' Y' = pairing4 X Y := by
  have k : ∀ {z}, Y.cancelsAt 0 z → _ := fun hz => map_cancellation_and_gram d.toDimensionPreservingMap h'.eval_pairing_cancels hz
  have f₁ : X'.f 1 = d.toFiltration3 (X.f 1) := h.F (e_ne_zero2 1)
  have h₁ : X'.h 1 = d.toFiltration3 (X.h 1) := h.H (admissible_coordForm 1)
  rw [Compatible3, cancelsAt, cancelsAt, cancelsAt, cancelsAt, pairing4, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.AffineCompatible X X') (t : ℝ≥0) : d.AffineCompatible (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (toFiltration_smul d.toDimensionPreservingMap t _).symm,
    (congrArg (t • ·) h.2).trans (toFiltration_smul d.toDimensionPreservingMap t _).symm⟩
theorem sum2 (h : d.AffineCompatible X X') (h' : d.AffineCompatible Y Y') (hs : IsCompatibleDecomposition X Y Z) (hs' : IsCompatibleDecomposition X' Y' Z') :
    d.AffineCompatible Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, map_box_F_of_cancels d h'.eval_pairing_cancels (admissible_coordForm 0) (coordForm_e_ne_zero 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, map_box_H_of_cancels d h'.eval_pairing_cancels (admissible_coordForm 0) (coordForm_e_ne_zero 0) hs.1.2.1]⟩
theorem cancel_left2 (h : d.AffineCompatible X X') (h' : d.AffineCompatible Z Z') (hs : IsCompatibleDecomposition X Y Z) (hs' : IsCompatibleDecomposition X' Y' Z') :
    d.AffineCompatible Y Y' :=
  have hc : Compatible3 Z X := (Le.realizations_compatible ⟨Y, hs⟩).symm
  ⟨by rw [hs'.cancel_left2.1, hs.cancel_left2.1, h.2, h'.1, map_box_H_of_cancels d h.eval_pairing_cancels (admissible_coordForm 0) (coordForm_e_ne_zero 0) hc.1],
    by rw [hs'.cancel_left2.2, hs.cancel_left2.2, h.1, h'.2, map_box_F_of_cancels d h.eval_pairing_cancels (admissible_coordForm 0) (coordForm_e_ne_zero 0) hc.2.1]⟩
theorem dualValuation (h : d.AffineCompatible X X') : (d.upper_companion (tau2 p)).AffineCompatible X.dualValuation X'.dualValuation :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem upper_companion (h : d.AffineCompatible X X') (ι) : (d.upper_companion (reindexHom p ι)).AffineCompatible (X.upper_companion ι) (X'.upper_companion ι) :=
  ⟨by simpa using h.F (e_ne_zero2 _), by simpa using h.H (admissible_coordForm _)⟩
end EquivariantDimensionMap.AffineCompatible
def VectorFiltrationSystem.HasDefectBound (Q : VectorFiltrationSystem a) (G : EquivariantFiltrationPair a) : Prop := G.cancelsAt 0 (Q.F (e p 0)) ∧ G.cancelsAt 0 (Q.F (e p 1))
def VectorFiltrationSystem.AvoidsZeroDirection (Q : VectorFiltrationSystem a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.toFiltration3 (swapCoords p 0 n) ξ = ξ) → pairing2 (Q.F (e p 0)) ξ ≤ 0
theorem EquivariantFiltrationPair.compatible_of_component_families {X G : EquivariantFiltrationPair a} {Q : VectorFiltrationSystem a} {Q' : VectorFiltrationSystem (a.comp (tau2 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.HasDefectBound G) (hQ' : Q'.HasDefectBound G.dualValuation) :
    X.Compatible3 G := by
  simp only [VectorFiltrationSystem.HasDefectBound, EquivariantFiltrationPair.cancelsAt, EquivariantFiltrationPair.dual_f, EquivariantFiltrationPair.dual_h] at hQ'
  rw [EquivariantFiltrationPair.Compatible3, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end AuxiliaryTheory.PrimeCoordinates
