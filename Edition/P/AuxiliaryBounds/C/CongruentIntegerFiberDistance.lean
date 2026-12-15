/- Reading edition
Bounds the squared distance between normalized centered fibers at distinct integers
congruent modulo a prime using a radius bound and an integrated Frobenius evaluation
defect.
-/

module

public import P.AuxiliaryBounds.F.FiltrationCenteringAndStepBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem fiber_dist_sq_le_of_congruent {k : ℕ} (D : Data2 A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : ℤ}
    (hst : s ≠ t) (hP : ((P : ℕ) : ℤ) ∣ s - t) (ht : D.IsAdapted ((t : ℚ), 1)) :
    dist ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((t : ℚ), 1)).center2))
        ((A.pl P).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((s : ℚ), 1)).center2)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, frobeniusEvaluationDefect P (D.supportFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : mass2 (A.M.Sub Unit) = 1 := PrimeCoordinates.mass_sub_eq_one A
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hKNeZero : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hKInvNeZero : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero hKNeZero
  have ht' : ((t : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hs' : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hz : IsIntegerStep (normalizeTrunc (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.supportFiltration.eval2 ((t : ℚ), 1))) (R₀ + 1) := boundedBy_rounded_truncation (R₀ + 1) _
  have htc := corrected_truncated_pairing_le P D.supportFiltration hst hP hz
  rw [D.supportFiltration_degree_eq_sum hs'] at htc
  have hDetNeZero : (shear6 t).det ≠ 0 := by simp [shear6, Matrix.det_fin_two]
  have hRowEq : (-(shear6 t) 0 1, (shear6 t) 0 0) = ((t : ℚ), (1 : ℚ)) := by simp [shear6]
  have hoff : D.IsAdapted (-(shear6 t) 0 1, (shear6 t) 0 0) := by rw [hRowEq]; exact ht
  have hct := LocalModels.height_bound_of_offdiag A.mass D hk (shear6 t) hDetNeZero hoff (k : ℝ≥0) (by simp) hKNeZero _ (R₀ + 1) hz
  dsimp only at hct
  rw [hRowEq, ← D.supportFiltration_eval_of_adapted ht] at hct
  have hAux := norm_centered_genericFiber_le D ht'
  have hAgreement := norm_centered_generic_fiber_eq D hs' ht'
  have hBoundedBy := D.supportFiltration_eval_boundedBy ht'
  generalize D.supportFiltration.eval2 ((t : ℚ), 1) = targetFiltration2 at hz htc hct hAux hAgreement hBoundedBy ⊢
  generalize D.supportFiltration.eval2 ((s : ℚ), 1) = sourceFiltration at htc hAgreement ⊢
  generalize hNormalizeTruncEq : normalizeTrunc (R₀ + 1) ((k : ℝ≥0)⁻¹ • targetFiltration2) = z at hz htc hct
  generalize hIntegralEq6 : (∫ a, frobeniusEvaluationDefect P (D.supportFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := A.pl P with hWitness
  have hCenteredMeanZero : ((k : ℝ≥0)⁻¹ • targetFiltration2.center2).mean2 = 0 := by rw [Filtration2.degree_smul, Filtration2.degree_truncation hm, mul_zero]
  have hDiagMeanZero : ((k : ℝ≥0)⁻¹ • sourceFiltration.center2).mean2 = 0 := by rw [Filtration2.degree_smul, Filtration2.degree_truncation hm, mul_zero]
  have hδ : dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) ≤ 1 := by
    rw [← centered_smul hKInvNeZero targetFiltration2, ← hNormalizeTruncEq]
    exact (Filtration2.dist_truncation_le hm _ _).trans (dist_normalizeTrunc_le_one (by omega) hBoundedBy (totalRadius_le_mul D hR))
  have hDistNonneg : 0 ≤ dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) := dist_nonneg
  have hr : norm2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) * k = norm2 targetFiltration2.center2 := by
    rw [normOf_smul]; push_cast; field_simp
  have hrs : norm2 ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) = norm2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) := by
    rw [normOf_smul, normOf_smul, hAgreement]
  have hr0 : 0 ≤ norm2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) := normOf_nonneg _
  have hrR : norm2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) ≤ R₀ := by
    have h2 : (D.degree2 : ℝ) ≤ k * R₀ := by exact_mod_cast totalRadius_le_mul D hR
    nlinarith
  generalize hScaledNormEq : norm2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) = r at hr hrs hr0 hrR
  have hLowerBound : (k : ℝ) * r ^ 2 - dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) * ((k : ℝ) * r) - I ≤ v.b sourceFiltration (v.nu2 z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    nlinarith [hct, htc, e]
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) n = (k : ℝ)⁻¹ * v.b sourceFiltration n := by
    intro n
    rw [← centered_smul hKInvNeZero sourceFiltration]
    show v.b (((k : ℝ≥0)⁻¹ • sourceFiltration).translate2 (-((k : ℝ≥0)⁻¹ • sourceFiltration).mean2)) n = _
    rw [v.busemann_smul_shift]
    push_cast
    rfl
  have hScaledLower : r ^ 2 - dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 z) := by
    rw [hb]
    have : r ^ 2 - dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hLowerBound (inv_nonneg.2 hKPos.le)
  have hSelfZero : v.volume3 (v.nu2 z) = 0 := (v.center_properties z z).2.1
  have hvt : v.volume3 (v.nu2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2)) = 0 := (v.center_properties ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) 0).2.1
  have hν : dist (v.nu2 z) (v.nu2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2)) ≤ dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) := by
    have := (v.center_properties z ((k : ℝ≥0)⁻¹ • targetFiltration2.center2)).1
    rwa [centered_of_first_moment_zero hCenteredMeanZero] at this
  have hDiffLe : v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 z) - v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2)) ≤
      r * dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) := by
    have h := abs_pairing_sub_le_dist_right v hDiagMeanZero hSelfZero hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 z) - v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2))| :=
          le_abs_self _
      _ ≤ r * dist (v.nu2 z) (v.nu2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2)) := h
      _ ≤ r * dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) := mul_le_mul_of_nonneg_left hν hr0
  have hApplied := (v.inner_le_busemann ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) ((k : ℝ≥0)⁻¹ • sourceFiltration.center2)).2 _ hvt
  rw [v.dist_center_origin, centered_of_first_moment_zero hCenteredMeanZero, centered_of_first_moment_zero hDiagMeanZero, hrs, hScaledNormEq] at hApplied
  have hδr : dist z.center2 ((k : ℝ≥0)⁻¹ • targetFiltration2.center2) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [hScaledLower, hDiffLe, hApplied, hδr]

end ZeroEstimates
