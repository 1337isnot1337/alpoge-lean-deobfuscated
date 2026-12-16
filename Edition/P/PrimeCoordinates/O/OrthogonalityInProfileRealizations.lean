/- Reading edition
For compatible filtration pairs, proves index cancellation, distinct-index orthogonality,
shared-summand cancellation, and V/V' transfer. Defines generator orthogonality for
profile realizations and rewrites rounded-profile box sums as profile differences.
-/

module

public import P.PrimeCoordinates.B.BoundedProfilesAndIntegralRealizations
public import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair ResidualDecomposition

theorem eq_of_norm_le_and_sq_le_gram {E : Type*} [MetricSpace E] [MetricCone E] {x y : E} (h : norm2 x ^ 2 ≤ norm2 y ^ 2)
    (h' : norm2 y ^ 2 ≤ pairing2 x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_eq_norm_sq_sub_inner x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
section CompatiblePairLemmas
variable {X Y A A' C D T : EquivariantFiltrationPair a}
theorem cancelsAt_f_of_compatible2 (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.f j) :=
  h.cancelsOnSteps_F (admissible_coordForm i) (by simp) (e_ne_zero2 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem cancelsAt_h_of_compatible2 (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.h j) :=
  h.cancelsOnSteps_H (admissible_coordForm i) (by simp) (admissible_coordForm j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem gram_h_f_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.h i) (Y.f j) = 0 := by
  rw [inner_comm, h.symm.gram_F_H_of_ne_zero (admissible_coordForm i) (e_ne_zero2 j)]
  simp [hij]
theorem gram_f_f_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.f i) (Y.f j) = 0 := by
  have h₁ := (isOpposite_f_h Y j).inner_opposite_eq_neg (cancelsAt_f_of_compatible2 h j i)
  rw [inner_comm, gram_h_f_eq_zero_of_ne h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem f_box_h_eq_of_sumCertificate (hC : IsCompatibleDecomposition A D C) (hT : IsCompatibleDecomposition A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := isOpposite_f_h D i
  have hDiagonalCompat := cancelsAt_f_of_compatible2 hC.1 i i
  have hDiagonalCancellation := cancelsAt_h_of_compatible2 hT.1 i i
  rw [f, EquivariantFiltrationPair.h, hC.F (e_ne_zero2 i), hT.H (admissible_coordForm i),
    ← o.symm.box_assoc_of_compatible (o.compatible_box hDiagonalCompat o.compatible_left).symm hDiagonalCancellation.symm, box_comm _ (A'.h i), ← o.box_assoc_of_compatible hDiagonalCancellation hDiagonalCompat,
    o.box_opposite_cancel (o.compatible_box hDiagonalCancellation hDiagonalCompat), box_comm]
theorem sumCertificate_transfer (h : IsCompatibleDecomposition X Y C) (i : EquivariantEmbedding a b) : IsCompatibleDecomposition (X.transfer3 i) (Y.transfer3 i) (C.transfer3 i) :=
  ⟨(transfer_compatible_iff i).2 h.1, (congrArg i.toFiltration3 h.2.1).trans (isoTransfer_add _ _ _ _),
    (congrArg i.toFiltration3 h.2.2).trans (isoTransfer_add _ _ _ _)⟩
theorem transfer_filtrations (X : EquivariantFiltrationPair a) (i : EquivariantEmbedding a b) : (X.transfer3 i).V = i.toFiltration3 X.V ∧ (X.transfer3 i).V' = i.toFiltration3 X.V' :=
  ⟨(isoTransfer_add _ _ _ _).symm, (isoTransfer_add _ _ _ _).symm⟩
theorem filtration_eq_of_rel {d : EquivariantDimensionMap a b} {X' : EquivariantFiltrationPair b} (h : d.MapsBasePair X X') : d.toFiltration3 X.V = X'.V ∧ d.toFiltration3 X.V' = X'.V' := by
  have hf := fun i => h.F (e_ne_zero2 i)
  have hh := fun i => h.H (admissible_coordForm i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact toFiltration_box_of_gram_le d.toDimensionPreservingMap (by rw [X.inner_zero_left3]; exact (hf 0 ▸ hf 1 ▸ X'.inner_zero_left3).le)
  · rw [V', V', EquivariantFiltrationPair.h, EquivariantFiltrationPair.h, EquivariantFiltrationPair.h, EquivariantFiltrationPair.h, hh, hh]
    exact toFiltration_box_of_gram_le d.toDimensionPreservingMap (by rw [X.inner_zero_right3]; exact (hh 0 ▸ hh 1 ▸ X'.inner_zero_right3).le)
end CompatiblePairLemmas

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
def isOrthoToGenerators (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.realize δ).cancelsAt i u ∧ pairing2 u ((B.realize δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem isOrthoToGenerators.gram_h_eq_zero (h : isOrthoToGenerators B i u) (δ) : pairing2 u ((B.realize δ).h i) = 0 := by
  rw [(isOpposite_f_h _ i).inner_opposite_eq_neg (h δ).1, (h δ).2, neg_zero]
theorem isOrthoToGenerators.box (h : isOrthoToGenerators B i u) (h' : isOrthoToGenerators B i v) : isOrthoToGenerators B i (u ⊞₂ v) := fun δ =>
  ⟨(isOpposite_f_h _ i).compatible_box (h δ).1 (h' δ).1, by
    rw [inner_comm, (isOpposite_f_h _ i).inner_box_of_compatible (h δ).1 (h' δ).1, inner_comm _ u, inner_comm _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem isOrthoToGenerators.smul (h : isOrthoToGenerators B i u) (t : ℝ≥0) : isOrthoToGenerators B i (t • u) := fun δ =>
  ⟨(isOpposite_f_h _ i).compatible_smul (h δ).1 t, by rw [inner_smul_left2, (h δ).2, mul_zero]⟩
theorem isOrthoToGenerators_f_of_ne (B : ProfileRealization X) (γ) (h : j ≠ i) : isOrthoToGenerators B i ((B.realize γ).f j) := fun δ =>
  ⟨cancelsAt_f_of_compatible2 (B.realizations_compatible γ δ) i j, gram_f_f_eq_zero_of_ne (B.realizations_compatible γ δ) h⟩
theorem isOrthoToGenerators_h_of_ne (B : ProfileRealization X) (γ) (h : j ≠ i) : isOrthoToGenerators B i ((B.realize γ).h j) := fun δ =>
  ⟨cancelsAt_h_of_compatible2 (B.realizations_compatible γ δ) i j, gram_h_f_eq_zero_of_ne (B.realizations_compatible γ δ) h⟩
theorem isOrthoToGenerators_level2_of_ne (B : ProfileRealization X) (γ γ') (h : j ≠ i) : isOrthoToGenerators B i (B.profileDiff γ γ' j) :=
  (isOrthoToGenerators_f_of_ne B γ h).box (isOrthoToGenerators_h_of_ne B γ' h)
theorem isOrthoToGenerators.profileDiff (h : isOrthoToGenerators B i u) (γ γ') :
    Filtration2.CancelsOnSteps (B.profileDiff γ γ' i) (B.profileDiff γ' γ i) u ∧ pairing2 u (B.profileDiff γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ pairing2 u (B.profileDiff δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.gram_h_eq_zero δ', add_zero, ProfileRealization.profileDiff] using inner_add_le_inner_box u ((B.realize δ).f i) ((B.realize δ').h i)
  have le := (B.profile_difference_opposite_swap γ γ' i).inner_add_inner_nonpos u
  exact ⟨(B.profile_difference_opposite_swap γ γ' i).cancelsOnSteps_of_nonneg_pairing_add (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem f_box_h_scale_eq_profileDiff (B : ProfileRealization X) (γ : BoundedProfile (p := p)) (i : ℕ) :
    (B.realize γ.roundedProfile).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.realize γ).h i = B.profileDiff γ.roundingExcess γ.roundingDeficit i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (admissible_coordForm i)
  rw [EquivariantFiltrationPair.h, ← smul_H, ← hs]
  refine f_box_h_eq_of_sumCertificate (D := B.realize (γ.roundedProfile.tsub γ.roundingExcess)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.roundingExcess.1 μ ≤ γ.roundedProfile.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem transfer_profileDiff_one_zero (B : ProfileRealization X) (γ γ') : a.toFiltration3 (swapCoords p 0 1) (B.profileDiff γ γ' 1) = B.profileDiff γ γ' 0 := by
  rw [ProfileRealization.profileDiff, action_box, F_equivariant _ _ _ (e_ne_zero2 1), G_equivariant _ _ _ (admissible_coordForm 1), swapCoords_e,
    show _ ∘ₗ _ = _ from dualAction_swapCoords_coordForm 0 1 1, Equiv.swap_apply_right, ProfileRealization.profileDiff]

end AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
