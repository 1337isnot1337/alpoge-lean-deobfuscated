/- Reading edition
At an imported height transfer site, bounds the difference of pairings against a scaled
centred direction by a Gram term plus norm-weighted distances to shifted reference points.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ImportedHeightTransferSite.pairing_diff_le_gram_add_dist {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h c p) {F z p₂ y₂ : h.W.M.F}
    (t ρ : ℝ≥0) (hρ : 0 < ρ) (hF : F.mean2 = 0) (hz : z.mean2 = 0) (hp₂ : p₂.mean2 = 0) (hy₂ : y₂.mean2 = 0) :
    S.b p₂ (S.nu2 (t • F)) - S.b y₂ (S.nu2 (t • F)) ≤
      t * (pairing2 z F + norm2 z ^ 2 / (2 * ρ)) + t * norm2 F * (dist p₂ (z ⊞₂ ρ • F) + dist y₂ (ρ • F)) := by
  have hn : S.volume3 (S.nu2 (t • F)) = 0 := (S.stageFactor.center_properties (t • F) (t • F)).2.1
  have htF : (t • F).mean2 = 0 := by rw [AuxiliaryTheory.Filtration2.degree_smul, hF, mul_zero]
  have hMomentSmul : (ρ • F).mean2 = 0 := by rw [AuxiliaryTheory.Filtration2.degree_smul, hF, mul_zero]
  have hMomentAdd : (z ⊞₂ ρ • F).mean2 = 0 := by rw [AuxiliaryTheory.Filtration2.degree_box, hz, hMomentSmul, add_zero]
  have hdn : dist (S.nu2 (t • F)) ImportedChain.o = t * norm2 F := by
    have h0 := S.stageFactor.dist_center_origin (t • F)
    rw [ZeroEstimates.centered_of_first_moment_zero htF, normOf_smul] at h0
    exact h0
  have e1 : |S.b p₂ (S.nu2 (t • F)) - S.b (z ⊞₂ ρ • F) (S.nu2 (t • F))| ≤
      dist p₂ (z ⊞₂ ρ • F) * (t * norm2 F) := by
    rw [← hdn]; exact ZeroEstimates.abs_pairing_sub_le_dist_left S.stageFactor hp₂ hMomentAdd hn
  have e2 : |S.b y₂ (S.nu2 (t • F)) - S.b (ρ • F) (S.nu2 (t • F))| ≤ dist y₂ (ρ • F) * (t * norm2 F) := by
    rw [← hdn]; exact ZeroEstimates.abs_pairing_sub_le_dist_left S.stageFactor hy₂ hMomentSmul hn
  have hBUpper : S.b (z ⊞₂ ρ • F) (S.nu2 (t • F)) ≤ norm2 (z ⊞₂ ρ • F) * (t * norm2 F) := by
    have h0 := S.stageFactor.abs_busemann_le (z ⊞₂ ρ • F) (S.nu2 (t • F))
    rw [ZeroEstimates.centered_of_first_moment_zero hMomentAdd] at h0
    rw [← hdn]
    exact (le_abs_self _).trans h0
  have hBLower : (ρ : ℝ) * (t * norm2 F ^ 2) ≤ S.b (ρ • F) (S.nu2 (t • F)) := by
    have h0 := (S.stageFactor.inner_le_busemann (ρ • F) (t • F)).1
    rw [ZeroEstimates.centered_of_first_moment_zero hMomentSmul, ZeroEstimates.centered_of_first_moment_zero htF, inner_smul_left2, inner_smul_right2, inner_self] at h0
    exact h0
  have hNormSqEq : norm2 (z ⊞₂ ρ • F) ^ 2 = norm2 z ^ 2 + (ρ : ℝ) ^ 2 * norm2 F ^ 2 + 2 * ρ * pairing2 z F := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2]
    ring
  have hRhoPos : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hNormMulLe : norm2 F * norm2 (z ⊞₂ ρ • F) ≤ ρ * norm2 F ^ 2 + pairing2 z F + norm2 z ^ 2 / (2 * ρ) := by
    have hsq := sq_nonneg ((ρ : ℝ) * norm2 F - norm2 (z ⊞₂ ρ • F))
    have hr : (ρ : ℝ) * (ρ * norm2 F ^ 2 + pairing2 z F + norm2 z ^ 2 / (2 * ρ)) =
        ρ ^ 2 * norm2 F ^ 2 + ρ * pairing2 z F + norm2 z ^ 2 / 2 := by
      field_simp
    have key : (ρ : ℝ) * (norm2 F * norm2 (z ⊞₂ ρ • F)) ≤
        (ρ : ℝ) * (ρ * norm2 F ^ 2 + pairing2 z F + norm2 z ^ 2 / (2 * ρ)) := by
      rw [hr]
      nlinarith [hsq, hNormSqEq]
    exact le_of_mul_le_mul_left key hRhoPos
  have hScaled := mul_le_mul_of_nonneg_left hNormMulLe t.2
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, hBUpper, hBLower, hScaled]

end ZetaTheory
