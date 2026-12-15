/- Reading edition
Constructs the unique second coordinate of a formal Weierstrass point with prescribed
first coordinate of zero constant term by iterating an X-adically contracting map.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

public section

namespace ArithmeticResults

open PowerSeries

variable {A : Type} [CommRing A]

private noncomputable def formalPointStep (W : WeierstrassCurve A) (t w : A⟦X⟧) : A⟦X⟧ :=
  t ^ 3 + C W.a₁ * t * w + C W.a₂ * t ^ 2 * w + C W.a₃ * w ^ 2 + C W.a₄ * t * w ^ 2 +
    C W.a₆ * w ^ 3

private lemma formalPointStep_constantCoeff_zero (W : WeierstrassCurve A) {t w : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) :
    constantCoeff (formalPointStep W t w) = 0 := by
  simp [formalPointStep, ht, hw]

private lemma formalPointStep_improves_dvd (W : WeierstrassCurve A) {t w w' : A⟦X⟧} {n : ℕ}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (h : X ^ n ∣ w - w') : X ^ (n + 1) ∣ formalPointStep W t w - formalPointStep W t w' := by
  have hg : X ∣ C W.a₁ * t + C W.a₂ * t ^ 2 + C W.a₃ * (w + w') + C W.a₄ * t * (w + w') +
      C W.a₆ * (w ^ 2 + w * w' + w' ^ 2) := by
    rw [X_dvd_iff]
    simp [ht, hw, hw']
  have he : formalPointStep W t w - formalPointStep W t w' = (w - w') * (C W.a₁ * t + C W.a₂ * t ^ 2 +
      C W.a₃ * (w + w') + C W.a₄ * t * (w + w') + C W.a₆ * (w ^ 2 + w * w' + w' ^ 2)) := by
    simp only [formalPointStep]
    ring
  rw [he, pow_succ]
  exact mul_dvd_mul h hg

private lemma eq_zero_of_forall_X_pow_dvd {φ : A⟦X⟧} (h : ∀ n : ℕ, X ^ n ∣ φ) : φ = 0 := by
  ext m
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

private lemma iterate_step_constantCoeff_zero (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) : constantCoeff ((formalPointStep W t)^[k] 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact formalPointStep_constantCoeff_zero W ht ih

private lemma X_pow_dvd_succ_iterate_sub (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ (formalPointStep W t)^[k + 1] 0 - (formalPointStep W t)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := formalPointStep_improves_dvd W ht (iterate_step_constantCoeff_zero W ht (k + 1))
      (iterate_step_constantCoeff_zero W ht k) ih
    simpa only [Function.iterate_succ_apply'] using h

private lemma X_pow_dvd_iterate_sub_of_le (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) {k m : ℕ} (hkm2 : k ≤ m) :
    X ^ k ∣ (formalPointStep W t)^[m] 0 - (formalPointStep W t)^[k] 0 := by
  induction m, hkm2 using Nat.le_induction with
  | base => simp
  | succ m hkm2 ih =>
    have hs : (formalPointStep W t)^[m + 1] 0 - (formalPointStep W t)^[k] 0 =
        ((formalPointStep W t)^[m + 1] 0 - (formalPointStep W t)^[m] 0) +
          ((formalPointStep W t)^[m] 0 - (formalPointStep W t)^[k] 0) := by ring
    rw [hs]
    exact dvd_add ((pow_dvd_pow X hkm2).trans (X_pow_dvd_succ_iterate_sub W ht m)) ih

private noncomputable def formalPointLimit (W : WeierstrassCurve A) (t : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => coeff n ((formalPointStep W t)^[n + 1] 0)

private lemma X_pow_dvd_limit_sub_iterate (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ formalPointLimit W t - (formalPointStep W t)^[k] 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := X_pow_dvd_iff.mp (X_pow_dvd_iterate_sub_of_le W ht (Nat.succ_le_of_lt hm)) m
    (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, formalPointLimit, coeff_mk, ← h, sub_self]

private lemma formalPointLimit_constantCoeff_zero (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : constantCoeff (formalPointLimit W t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, formalPointLimit, coeff_mk,
    coeff_zero_eq_constantCoeff_apply]
  exact iterate_step_constantCoeff_zero W ht 1

private lemma formalPointLimit_fixed (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : formalPointStep W t (formalPointLimit W t) = formalPointLimit W t := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_X_pow_dvd fun n => ?_
  have h₁ := formalPointStep_improves_dvd W ht (formalPointLimit_constantCoeff_zero W ht)
    (iterate_step_constantCoeff_zero W ht n) (X_pow_dvd_limit_sub_iterate W ht n)
  have h₂ := X_pow_dvd_limit_sub_iterate W ht (n + 1)
  rw [Function.iterate_succ_apply'] at h₂
  have hs : formalPointStep W t (formalPointLimit W t) - formalPointLimit W t =
      (formalPointStep W t (formalPointLimit W t) - formalPointStep W t ((formalPointStep W t)^[n] 0)) -
        (formalPointLimit W t - formalPointStep W t ((formalPointStep W t)^[n] 0)) := by ring
  rw [hs]
  exact (pow_dvd_pow X (Nat.le_succ n)).trans (dvd_sub h₁ h₂)

private lemma formalPointStep_fixed_unique (W : WeierstrassCurve A) {t w w' : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (hf : w = formalPointStep W t w) (hf' : w' = formalPointStep W t w') : w = w' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_X_pow_dvd fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h := formalPointStep_improves_dvd W ht hw hw' ih
    rwa [← hf, ← hf'] at h

theorem existsUnique_formalPoint_second : FormalSecondCoordinateUnique := by
  intro A _ W t ht
  refine ⟨formalPointLimit W t, ⟨ht, formalPointLimit_constantCoeff_zero W ht,
    (formalPointLimit_fixed W ht).symm⟩, ?_⟩
  rintro w ⟨-, hw, hf⟩
  exact formalPointStep_fixed_unique W ht hw (formalPointLimit_constantCoeff_zero W ht) hf
    (formalPointLimit_fixed W ht).symm

end ArithmeticResults
