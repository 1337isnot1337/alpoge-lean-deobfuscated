/- Reading edition
Bounds the squared stage distance between normalized centered fibers at distinct elements
congruent modulo an ideal using a radius bound and an integrated Frobenius defect.
-/

module
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.AuxiliaryBounds.F.FrobeniusTruncatedPairingBound
public import P.AuxiliaryBounds.U.UnitMassFiltrationBounds
public import P.AuxiliaryBounds.S.SectionMassDefectLipschitzBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

theorem dist_sq_centered_fibers_le {k : ℕ} (D : Data2 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {s t : O}
    (hst : s ≠ t) (hP : s - t ∈ 𝔓) (ht : D.IsAdapted (algebraMap O 𝔽 t, 1)) :
    dist (B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 t, 1)).center2))
        (B.stageFactor.nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 (algebraMap O 𝔽 s, 1)).center2)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, B.frobeniusEvaluationDefect (D.supportFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have hm : M.mass2 = 1 := B.mass_eq_one
  have hm' : mass2 (M.Sub Unit) = 1 := B.stageFactor.mass_eq_one
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hKNeZero : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hKInvNeZero : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero hKNeZero
  have ht' : (algebraMap O 𝔽 t, (1 : 𝔽)) ≠ 0 := by simp
  have hs' : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp
  have hz : IsIntegerStep (normalizeTrunc (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.supportFiltration.eval2 (algebraMap O 𝔽 t, 1))) (R₀ + 1) :=
    boundedBy_rounded_truncation (R₀ + 1) _
  have htc := B.corrected_truncated_pairing_le D.supportFiltration hst hP hz
  rw [D.supportFiltration_degree_eq_sum hs'] at htc
  have hDetNeZero : (toF (upperShear2 t) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [toF, upperShear2, Matrix.det_fin_two]
  have hFirstRowPairEq : (-(toF (upperShear2 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1, (toF (upperShear2 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) =
      (algebraMap O 𝔽 t, (1 : 𝔽)) := by
    simp [toF, upperShear2]
  have hoff : D.IsAdapted (-(toF (upperShear2 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1,
      (toF (upperShear2 t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) := by rw [hFirstRowPairEq]; exact ht
  have hct := LocalModels.height_bound_of_offdiag hm D hk (toF (upperShear2 t)) hDetNeZero hoff (k : ℝ≥0) (by simp) hKNeZero _ (R₀ + 1) hz
  dsimp only at hct
  rw [hFirstRowPairEq, ← D.supportFiltration_eval_of_adapted ht] at hct
  have hAtT := norm_centered_genericFiber_le hm D ht'
  have hAgreement := norm_centered_generic_fiber_eq hm D hs' ht'
  have hSupportEvalBound := D.supportFiltration_eval_boundedBy ht'
  generalize D.supportFiltration.eval2 (algebraMap O 𝔽 t, 1) = baseFiltration at hz htc hct hAtT hAgreement hSupportEvalBound ⊢
  generalize D.supportFiltration.eval2 (algebraMap O 𝔽 s, 1) = sourceFiltration at htc hAgreement ⊢
  generalize hzDef : normalizeTrunc (R₀ + 1) ((k : ℝ≥0)⁻¹ • baseFiltration) = z at hz htc hct
  generalize hIntegralEq6 : (∫ a, B.frobeniusEvaluationDefect (D.supportFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := B.stageFactor with hWitness
  have hScaledCenteredMoment2 : ((k : ℝ≥0)⁻¹ • baseFiltration.center2).mean2 = 0 := by rw [Filtration2.degree_smul, Filtration2.degree_truncation hm', mul_zero]
  have hScaledCenteredMoment : ((k : ℝ≥0)⁻¹ • sourceFiltration.center2).mean2 = 0 := by rw [Filtration2.degree_smul, Filtration2.degree_truncation hm', mul_zero]
  have hδ : dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) ≤ 1 := by
    rw [← centered_smul hKInvNeZero baseFiltration, ← hzDef]
    exact (Filtration2.dist_truncation_le hm' _ _).trans (dist_normalizeTrunc_le_one hm (by omega) hSupportEvalBound (totalRadius_le_mul D hR))
  have hDistNonneg : 0 ≤ dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) := dist_nonneg
  have hr : norm2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) * k = norm2 baseFiltration.center2 := by
    rw [normOf_smul]; push_cast; field_simp
  have hrs : norm2 ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) = norm2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) := by
    rw [normOf_smul, normOf_smul, hAgreement]
  have hr0 : 0 ≤ norm2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) := normOf_nonneg _
  have hrR : norm2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) ≤ R₀ := by
    have h2 : (D.degree2 : ℝ) ≤ k * R₀ := by exact_mod_cast totalRadius_le_mul D hR
    nlinarith
  generalize hScaledNormEq : norm2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) = r at hr hrs hr0 hrR
  have hLowerBound : (k : ℝ) * r ^ 2 - dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) * ((k : ℝ) * r) - I ≤ v.b sourceFiltration (v.nu2 z) := by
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
  have hScaledLower : r ^ 2 - dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 z) := by
    rw [hb]
    have : r ^ 2 - dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) * ((k : ℝ) * r) - I) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hLowerBound (inv_nonneg.2 hKPos.le)
  have hSelfZero : v.volume3 (v.nu2 z) = 0 := (v.center_properties z z).2.1
  have hvt : v.volume3 (v.nu2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2)) = 0 := (v.center_properties ((k : ℝ≥0)⁻¹ • baseFiltration.center2) 0).2.1
  have hν : dist (v.nu2 z) (v.nu2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2)) ≤ dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) := by
    have := (v.center_properties z ((k : ℝ≥0)⁻¹ • baseFiltration.center2)).1
    rwa [centered_of_first_moment_zero hScaledCenteredMoment2] at this
  have hDiffLe : v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 z) - v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2)) ≤
      r * dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) := by
    have h := abs_pairing_sub_le_dist_right v hScaledCenteredMoment hSelfZero hvt
    rw [hrs] at h
    calc _ ≤ |v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 z) - v.b ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) (v.nu2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2))| :=
          le_abs_self _
      _ ≤ r * dist (v.nu2 z) (v.nu2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2)) := h
      _ ≤ r * dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) := mul_le_mul_of_nonneg_left hν hr0
  have hApplied := (v.inner_le_busemann ((k : ℝ≥0)⁻¹ • sourceFiltration.center2) ((k : ℝ≥0)⁻¹ • sourceFiltration.center2)).2 _ hvt
  rw [v.dist_center_origin, centered_of_first_moment_zero hScaledCenteredMoment2, centered_of_first_moment_zero hScaledCenteredMoment, hrs, hScaledNormEq] at hApplied
  have hδr : dist z.center2 ((k : ℝ≥0)⁻¹ • baseFiltration.center2) * r ≤ R₀ := by nlinarith
  have e2 : 2 * I / k = 2 * (I / k) := by ring
  rw [e2]
  nlinarith [hScaledLower, hDiffLe, hApplied, hδr]

end IntegralModelData
end ZeroEstimates.Field
