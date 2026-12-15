/- Reading edition
Shows the local pairing at zero-volume points is Lipschitz in the first argument,
unchanged by centering, and controls additive defects of sums by distance errors times the
point's distance to the origin.
-/

module

public import P.Zeta.H.HeightTransferPairingDifference
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairingPerturbation

variable {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}

theorem abs_pairing_sub_le_of_volume_zero (S : ImportedHeightTransferSite h c p) (y y' : h.W.M.F) {n : S.X} (hn : S.volume3 n = 0) :
    |S.b y n - S.b y' n| ≤ dist y y' * dist n ImportedChain.o := by
  have hLogSum5 : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  have key := (S.stageFactor.center_properties y y').2.2.2.2 n ImportedChain.o hn S.stageFactor.height_origin
  rw [S.stageFactor.busemann_origin, S.stageFactor.busemann_origin, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (AuxiliaryTheory.Filtration2.dist_truncation_le hLogSum5 y y') dist_nonneg)

theorem pairing_centered_eq (S : ImportedHeightTransferSite h c p) (y : h.W.M.F) {n : S.X} (hn : S.volume3 n = 0) : S.b y.center2 n = S.b y n := by
  have hLogSum5 : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  have key := (S.stageFactor.center_properties y.center2 y).2.2.2.2 n ImportedChain.o hn S.stageFactor.height_origin
  rw [S.stageFactor.busemann_origin, S.stageFactor.busemann_origin, sub_zero, sub_zero, AuxiliaryTheory.Filtration2.truncation_idempotent hLogSum5, dist_self, zero_mul] at key
  have := abs_nonpos_iff.mp key
  change S.stageFactor.b y.center2 n = S.stageFactor.b y n
  linarith

theorem pairing_add_defect_lower_bound (S : ImportedHeightTransferSite h c p) {yp yh hChainAux fa p₁ : h.W.M.F} {n : S.X} (hn : S.volume3 n = 0) :
    S.b yh n + S.b fa n - S.b (yh ⊞₂ fa) n -
        (2 * dist yp yh + 2 * dist hChainAux fa + dist p₁ (yp ⊞₂ hChainAux)) * dist n ImportedChain.o ≤
      S.b yp n + S.b hChainAux n - S.b p₁ n := by
  have e1 := abs_pairing_sub_le_of_volume_zero S yp yh hn
  have e2 := abs_pairing_sub_le_of_volume_zero S hChainAux fa hn
  have hPBoxYhFa := abs_pairing_sub_le_of_volume_zero S p₁ (yh ⊞₂ fa) hn
  have hd : dist p₁ (yh ⊞₂ fa) ≤ dist p₁ (yp ⊞₂ hChainAux) + (dist yp yh + dist hChainAux fa) := by
    have := dist_triangle p₁ (yp ⊞₂ hChainAux) (yh ⊞₂ fa)
    have := dist_box_eq_of_compatible yp hChainAux yh fa
    linarith
  have hDistNonneg2 : 0 ≤ dist n ImportedChain.o := dist_nonneg
  have hm := mul_le_mul_of_nonneg_right hd hDistNonneg2
  rw [abs_le] at e1 e2 hPBoxYhFa
  nlinarith [e1.1, e1.2, e2.1, e2.2, hPBoxYhFa.1, hPBoxYhFa.2, hm]

theorem pairing_defect_scaled_point_lower (S : ImportedHeightTransferSite h c p) {yp yh hChainAux fa F p₁ p₂ y₂ : h.W.M.F} (t ρ : ℝ≥0) (hρ : 0 < ρ)
    (h2 : yh.mean2 = 0) (h4 : fa.mean2 = 0) (hF : F.mean2 = 0) (h6 : p₂.mean2 = 0) :
    S.b yh (S.nu2 (t • F)) + S.b fa (S.nu2 (t • F)) -
        t * (pairing2 (yh ⊞₂ fa) F + norm2 (yh ⊞₂ fa) ^ 2 / (2 * ρ)) -
        (2 * dist yp yh + 2 * dist hChainAux fa + dist p₁ (yp ⊞₂ hChainAux) + dist p₂ (p₁ ⊞₂ y₂) + 2 * dist y₂ (ρ • F)) *
          (t * norm2 F) ≤
      S.b yp (S.nu2 (t • F)) + S.b hChainAux (S.nu2 (t • F)) - (S.b p₂ (S.nu2 (t • F)) - S.b y₂ (S.nu2 (t • F))) := by
  have hLogSum5 : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  have hz : (yh ⊞₂ fa).mean2 = 0 := by rw [AuxiliaryTheory.Filtration2.degree_box, h2, h4, add_zero]
  have hn : S.volume3 (S.nu2 (t • F)) = 0 := (S.stageFactor.center_properties (t • F) (t • F)).2.1
  have htF : (t • F).mean2 = 0 := by rw [AuxiliaryTheory.Filtration2.degree_smul, hF, mul_zero]
  have hMomentSmul : (ρ • F).mean2 = 0 := by rw [AuxiliaryTheory.Filtration2.degree_smul, hF, mul_zero]
  have hdn : dist (S.nu2 (t • F)) ImportedChain.o = t * norm2 F := by
    have h0 := S.stageFactor.dist_center_origin (t • F)
    rw [ZeroEstimates.centered_of_first_moment_zero htF, normOf_smul] at h0
    exact h0
  have e1 : |S.b yp (S.nu2 (t • F)) - S.b yh (S.nu2 (t • F))| ≤ dist yp yh * (t * norm2 F) := by
    rw [← hdn]; exact abs_pairing_sub_le_of_volume_zero S yp yh hn
  have e2 : |S.b hChainAux (S.nu2 (t • F)) - S.b fa (S.nu2 (t • F))| ≤ dist hChainAux fa * (t * norm2 F) := by
    rw [← hdn]; exact abs_pairing_sub_le_of_volume_zero S hChainAux fa hn
  have hYSecondEstimate := ImportedHeightTransferSite.pairing_diff_le_gram_add_dist S t ρ hρ hF hz h6 (AuxiliaryTheory.Filtration2.degree_truncation hLogSum5 y₂)
  rw [pairing_centered_eq S y₂ hn] at hYSecondEstimate
  have hy₂ : dist y₂.center2 (ρ • F) ≤ dist y₂ (ρ • F) := by
    have := AuxiliaryTheory.Filtration2.dist_truncation_le hLogSum5 y₂ (ρ • F)
    rwa [ZeroEstimates.centered_of_first_moment_zero hMomentSmul] at this
  have hd : dist p₂ ((yh ⊞₂ fa) ⊞₂ ρ • F) ≤
      dist p₂ (p₁ ⊞₂ y₂) + (dist p₁ (yp ⊞₂ hChainAux) + (dist yp yh + dist hChainAux fa) + dist y₂ (ρ • F)) := by
    have := dist_triangle p₂ (p₁ ⊞₂ y₂) ((yh ⊞₂ fa) ⊞₂ ρ • F)
    have := dist_box_eq_of_compatible p₁ y₂ (yh ⊞₂ fa) (ρ • F)
    have := dist_triangle p₁ (yp ⊞₂ hChainAux) (yh ⊞₂ fa)
    have := dist_box_eq_of_compatible yp hChainAux yh fa
    linarith
  have hDistNonneg2 : 0 ≤ (t : ℝ) * norm2 F := mul_nonneg t.2 (normOf_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hd hDistNonneg2
  have hScaledYSecondBound := mul_le_mul_of_nonneg_left hy₂ hDistNonneg2
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, hYSecondEstimate, hm, hScaledYSecondBound]

end PairingPerturbation

end ZetaTheory
