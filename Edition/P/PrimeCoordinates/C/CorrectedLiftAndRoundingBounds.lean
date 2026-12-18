/- Reading edition
Defines hat Φ with Gram and projectiveStarNorm bounds. Under IsAlgClosed K, unit masses,
affine compatibility, and sectionMassDefect ≤ 0, proves Y.S ^ 2 = γ.roundingErrorIntegral
B.m and gives a Gram bound and norm-squared identity for regular const l.
-/

module

public import P.PrimeCoordinates.R.RoundedProfileSymmetricTranslates
public import P.PrimeCoordinates.S.StepFiberNormIdentities
public import P.PrimeCoordinates.W.WeightedFamiliesInClosedCones
import P.Auxiliary.F.FiltrationInnerProductLayerCake

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ExtremalProfileBounds
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair

theorem gram_eq_zero_of_steps_and_first_moment {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} (h : ∀ t, pairing2 (Filtration2.indicator2 (x.step t)) y = 0)
    (hy : y.firstMoment = 0) : pairing2 x y = 0 := by
  simp [Filtration2.inner_eq_integral_centered_step x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} {Y : EquivariantFiltrationPair a} (Φ : EquivariantFamilyData Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem orthogonal_f_h_H_zero : PairingSumZero (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.defect_bound 0 (by norm_num)
  have h₂ := Y.isOpposite_base.inner_add_inner_nonpos Φ.H₀
  rw [sectionMassDefect] at h₁
  exact le_antisymm h₂ (by linarith)
theorem scaled_norm_hat_sq : ((p : ℝ) + 1) ^ 2 * norm2 (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.vectorStarNormSq -
    2 * p * (p + 1) * ((p + 1) * norm2 (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * norm2 (Y.f 0) ^ 2 := by
  have h : pairing2 Φ.H₀ (Y.h 0) = -pairing2 Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (orthogonal_f_h_H_zero Φ)
  rw [hat, normOf_box_sq, Φ.norm_H0_sq_eq_vectorStarNormSq, normOf_smul, inner_smul_right2, h, Y.norm_H_eq (admissible_coordForm 0), EquivariantFamilyData.g]
  push_cast
  field_simp
  ring
theorem reindex_projective_hat (s : OnePoint (ZMod p)) :
    a.toFiltration3 (reindexHom p succEmbedding (transportElement s)) (hat Φ) = Φ.H (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.G_equivariant (transportElement s) _ (e_ne_zero2 0)
  have h₂ := Y.G_equivariant (reindexHom p succEmbedding (transportElement s)) _ (admissible_coordForm 0)
  rw [transport_e0] at h₁
  rw [show _ ∘ₗ _ = _ from reindexHom_fix_coordForm_off_range succEmbedding (transportElement s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, GroupAction2.toFiltration3, isoTransfer_add, isoTransfer_smul]
  rfl

variable {d : EquivariantDimensionMap a b} {Y' : EquivariantFiltrationPair b} (hY : d.MapsBasePair Y Y')
include hY
theorem gram_hat_eq_of_cancels {u : N.F} (hu : Filtration2.CancelsOnSteps (Y'.f 0) (Y'.h 0) u) (h0 : pairing2 u (Y'.h 0) = 0) :
    pairing2 (d.toFiltration3 (hat Φ)) u = pairing2 (d.toFiltration3 Φ.H₀) u := by
  have h₁ := map_cancellation_and_gram d.toDimensionPreservingMap hY.preservesOpposite ((Y.isOpposite_base.compatible_iff_inner_add_eq_zero _).2 (orthogonal_f_h_H_zero Φ))
  have h₂ : d.toFiltration3 (hat Φ) = d.toFiltration3 Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, EquivariantDimensionMap.toFiltration3, toFiltration_box_of_gram_le, toFiltration_smul]
    · rfl
    · rw [toFiltration_smul, inner_smul_right2, inner_smul_right2, h₁.2.2]
  have h₃ : Filtration2.CancelsOnSteps (Y'.f 0) (Y'.h 0) (d.toFiltration3 Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have hCancelBase : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (box_comm _ _).trans Y'.isOpposite_base
  rw [inner_comm, h₂, PairingSumZero.inner_box_right_of_pairingSumZero (smul_box_eq_zero hCancelBase _) ((PairingSumZero.symm ((Y'.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 h₃)).smul_left2 _)
    ((PairingSumZero.symm ((Y'.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 hu)).smul_left2 _), inner_smul_right2, h0, mul_zero, add_zero, inner_comm]
theorem gram_hat_f_succ {W : EquivariantFiltrationPair b} (hW : Compatible3 W Y') (i : ℕ) :
    pairing2 (d.toFiltration3 (hat Φ)) (W.f (i + 1)) = pairing2 (d.toFiltration3 Φ.H₀) (W.f (i + 1)) :=
  gram_hat_eq_of_cancels Φ hY (hW.cancelsOnSteps_F (admissible_coordForm 0) (by simp) (e_ne_zero2 _) (.inl (by simp)))
    ((hW.gram_F_H_of_ne_zero (admissible_coordForm 0) (e_ne_zero2 _)).trans (by simp))
theorem gram_hat_h_succ {W : EquivariantFiltrationPair b} (hW : Compatible3 W Y') (i : ℕ) :
    pairing2 (d.toFiltration3 (hat Φ)) (W.h (i + 1)) = pairing2 (d.toFiltration3 Φ.H₀) (W.h (i + 1)) := by
  refine gram_hat_eq_of_cancels Φ hY (hW.cancelsOnSteps_H (admissible_coordForm 0) (by simp) (admissible_coordForm _) (.inl (by simp)))
    (hW.gram_H_H_of_linearIndependent (admissible_coordForm _) (admissible_coordForm 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem lower_bound_gram_hat_f_one : (p + 1) * norm2 (Y.f 0) ^ 2 / 2 - Φ.g ≤ pairing2 (d.toFiltration3 (hat Φ)) (Y'.f 1) := by
  rw [gram_hat_f_succ Φ hY Y'.compatible_refl 0, ← Φ.gram_H_zero_f_one, show Y'.f (0 + 1) = _ from hY.F (e_ne_zero2 1)]
  exact gram_le_gram_toFiltration _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.mass2 = 1) (hN : N.mass2 = 1)
include hM in
theorem lower_bound_projectiveStarNorm_hat_sq : (p ^ 2 + p + 1) * (Y.vectorStarNormSq - p * norm2 (Y.f 0) ^ 2) ≤
    projectiveStarNorm (symmetricTranslate (b.comp (reindexHom p succEmbedding)) (d.toFiltration3 (hat Φ))) ^ 2 := by
  have h₁ := projectiveStarNorm_le_map hM d.toDimensionPreservingMap fun s => Φ.H (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : symmetricTranslate (b.comp (reindexHom p succEmbedding)) (d.toFiltration3 (hat Φ)) =
      fun s => d.toDimensionPreservingMap.toFiltration3 (Φ.H (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [symmetricTranslate, GroupAction2.induced_comp, ← d.toFiltration_equivariant, reindex_projective_hat, EquivariantDimensionMap.toFiltration3]
  rw [h₂]
  exact (Φ.projectiveStarNorm_lower_bound.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (normOf_nonneg _) h₁ 2)

variable {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b} (hX : d.MapsBasePair X X') (B : ProfileRealization X')
  (hK : sectionMassDefect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem gram_H_zero_companion_weight_one (δ) : pairing2 (d.toFiltration3 Φ.H₀) (((B.reindex hN succEmbedding).realize δ).f 1) = 0 ∧
    pairing2 (d.toFiltration3 Φ.H₀) (((B.reindex hN succEmbedding).realize δ).h 1) = 0 := by
  have hPairingCancels := fun t => (B.reindex hN succEmbedding).eval_pairing_cancels_of_initial_vanish hN 1 ((d.toFiltration3 Φ.H₀).step t) (fun v φ hφ h0 hV => by
    have hv' : embedVector succEmbedding v ≠ 0 := fun h => hV (by rw [← embedForm_embedVector succEmbedding, h, map_zero])
    have hOppositeReindexed := X'.isOpposite_F_H (hφ.embedForm succEmbedding) (d := embedVector succEmbedding v) (by rwa [embedForm_embedVector])
    change Filtration2.IsCellSplit (X'.F (embedVector succEmbedding v)) (X'.H (embedForm succEmbedding φ)) _
    rw [hX.F hv', hX.H (hφ.embedForm succEmbedding)] at hOppositeReindexed ⊢
    exact (map_cancellation_and_gram d.toDimensionPreservingMap hOppositeReindexed (Φ.H0_cancels_of_defect_nonpos hK hφ (h0 0 one_pos) hV).1).1 t) δ (e p 1) (coordForm2 p 1)
    (admissible_coordForm 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨gram_eq_zero_of_steps_and_first_moment (fun t => (hPairingCancels t).1) (firstMoment_F_eq_zero _ (e_ne_zero2 1)),
    gram_eq_zero_of_steps_and_first_moment (fun t => (hPairingCancels t).2) (firstMoment_H_eq_zero _ (admissible_coordForm 1))⟩

include hM in
theorem independence_transfer_hat_le (d : EquivariantDimensionMap a b) (B₁ : ProfileRealization (X'.reindex succEmbedding)) (c) :
    uniformDefectBound B₁ (symmetricTranslate (b.comp (reindexHom p succEmbedding)) (d.toFiltration3 (hat Φ))) c ≤ p * ((p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - norm2 ((B₁.realize c).f 0) ^ 2) := by
  have h₁ := lower_bound_projectiveStarNorm_hat_sq Φ (d := d) hM
  rw [mix_bound_symmetric, show norm2 (d.toFiltration3 (hat Φ)) = _ from norm_toFiltration _ _, scaled_norm_hat_sq]
  rw [vectorStarNorm_sq_eq hM] at h₁ ⊢
  linarith

variable {γ : BoundedProfile (p := p)} (hγ : d.MapsBasePair Y (B.realize γ))
include hX hK hγ in
theorem offCoordinateLift_hat : OffCoordinateLift (B.reindex hN succEmbedding) (d.toFiltration3 (hat Φ)) := fun δ => by
  have h := gram_H_zero_companion_weight_one Φ hN hX B hK δ
  rw [B.reindex_realize, reindex_f, reindex_h] at h ⊢
  exact ⟨(gram_hat_f_succ Φ hγ (B.realizations_compatible δ γ) 1).trans h.1, (gram_hat_h_succ Φ hγ (B.realizations_compatible δ γ) 1).trans h.2⟩
theorem companion_weight_f_zero (δ) : ((B.reindex hN succEmbedding).realize δ).f 0 = (B.realize δ).f 1 := by rw [B.reindex_realize, reindex_f]; rfl
include hγ in
theorem roundingErrorIntegral_eq_pairing : γ.roundingErrorIntegral B.m = (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * pairing4 ((B.reindex hN succEmbedding).realize γ) ((B.reindex hN succEmbedding).realize γ.roundedProfile) +
      2 * norm2 (((B.reindex hN succEmbedding).realize γ.roundedProfile).f 0) ^ 2 := by
  have h : norm2 (((B.reindex hN succEmbedding).realize γ).f 0) = norm2 (Y.f 0) := by
    rw [companion_weight_f_zero, f, hγ.F (e_ne_zero2 1), ← Y.norm_F_eq (e_ne_zero2 1)]
    exact norm_toFiltration _ _
  rw [← B.reindex_measure hN succEmbedding, ← (B.reindex hN succEmbedding).S_sq_eq_rounding_error_integral hN, ((B.reindex hN succEmbedding).rounded_profile_extremal_witness hN γ).eq,
    scaled_coordinate_dist_sq ((B.reindex hN succEmbedding).realizations_compatible _ _), h]
  ring

include hM hN hX hK hγ
theorem S_sq_eq_roundingErrorIntegral_of_defect_nonpos : Y.S ^ 2 = γ.roundingErrorIntegral B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.S_sq_eq_rounding_error_integral hN]
    exact pow_le_pow_left₀ (normOf_nonneg _) (S_le_of_affine_compatible hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((offCoordinateLift_hat Φ hN hX B hK hγ).scaled_defect_le hN γ).trans (independence_transfer_hat_le Φ hM d (B.reindex hN succEmbedding) γ.roundedProfile)) hp
    have h₂ := mul_le_mul_of_nonneg_left (lower_bound_gram_hat_f_one Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← companion_weight_f_zero hN] at h₂
    rw [roundingErrorIntegral_eq_pairing hN B hγ]
    linarith

omit hγ in
theorem constant_weight_fiber_gram_bounds {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) (hγ : d.MapsBasePair Y (B.realize (.const l))) :
    norm2 ((B.realize (BoundedProfile.const l).roundedProfile).f 1) ^ 2 ≤ pairing2 (d.toFiltration3 Φ.H₀) ((B.realize (BoundedProfile.const l).roundedProfile).f 1) ∧
      norm2 ((B.realize (BoundedProfile.const l).roundedProfile).f 1) ^ 2 =
        (p + 1) ^ 2 * norm2 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (S_sq_eq_roundingErrorIntegral_of_defect_nonpos Φ hM hN hX B hK hγ).trans (roundingErrorIntegral_eq_pairing hN B hγ)
  have h := (offCoordinateLift_hat Φ hN hX B hK hγ).norm_sq_le_and_excess_eq_zero hN (l := l) (by rwa [B.reindex_measure])
    (E := (p + 1) * norm2 (Y.f 0) ^ 2 / 2 - Φ.g -
      pairing4 ((B.reindex hN succEmbedding).realize (.const l)) ((B.reindex hN succEmbedding).realize (BoundedProfile.const l).roundedProfile))
    (by rw [companion_weight_f_zero hN B (.const l)]; linarith [lower_bound_gram_hat_f_one Φ hγ])
    ((independence_transfer_hat_le Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [companion_weight_f_zero, gram_hat_f_succ Φ hγ (B.realizations_compatible _ _) 0] at h
  rw [companion_weight_f_zero] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end AuxiliaryTheory.PrimeCoordinates.ExtremalProfileBounds
