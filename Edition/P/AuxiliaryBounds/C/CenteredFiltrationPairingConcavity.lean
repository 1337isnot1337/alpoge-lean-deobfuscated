/- Reading edition
Bounds the concavity deficit of a pairing along interpolated centered filtrations using
symmetric section mass defects and establishes a lower bound under contraction.
-/

module

public import P.AuxiliaryBounds.S.SectionMassDefectLipschitzBounds
import P.AuxiliaryBounds.C.CenterMapAndZeroBusemann

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem pairing_interp_ge_sub_mass_defect {y x x' : Filtration2 𝔏} (hy : y.mean2 = 0) (hx : x.mean2 = 0) (hx' : x'.mean2 = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.nu2 x) + t * v.b y (v.nu2 x') - norm2 y * √((sectionMassDefect v x' x + sectionMassDefect v x x') / 2) ≤
      v.b y (v.nu2 (interp x x' t)) := by
  have hvol : ∀ z : Filtration2 𝔏, v.volume3 (v.nu2 z) = 0 := fun z => (v.center_properties z z).2.1
  have hmem : ∀ z : Filtration2 𝔏, v.nu2 z ∈ {n ∈ v.B | v.volume3 n = 0} := fun z => ⟨v.center_mem z, hvol z⟩
  have hp0 : v.volume3 (interp (v.nu2 x) (v.nu2 x') t) = 0 :=
    (v.volume_level_set_convex.convex _ (hmem x) _ (hmem x') t ht).2
  have hBInterpLower : (1 - t) * v.b y (v.nu2 x) + t * v.b y (v.nu2 x') ≤ v.b y (interp (v.nu2 x) (v.nu2 x') t) :=
    v.busemann_regular y _ _ t ht
  have hlip := abs_pairing_sub_le_dist_right v hy (hvol (interp x x' t)) hp0
  have hgx : dist (v.nu2 (interp x x' t)) (v.nu2 x) ≤ dist (interp x x' t) x := dist_nu_le_dist v _ x
  have hgx' : dist (v.nu2 (interp x x' t)) (v.nu2 x') ≤ dist (interp x x' t) x' := dist_nu_le_dist v _ x'
  have hTNonneg : 0 ≤ t := ht.1
  have hTLeOne : t ≤ 1 := ht.2
  have h1 : dist x (interp x x' t) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := dist_sq_interp_le x x' x ht
    rw [dist_self] at h
    nlinarith [h]
  have h2 : dist x' (interp x x' t) ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := dist_sq_interp_le x x' x' ht
    rw [dist_self, dist_comm x' x] at h
    nlinarith [h]
  have hNuInterpDistLeft : dist (v.nu2 (interp x x' t)) (v.nu2 x) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx 2
    rw [dist_comm (interp x x' t) x] at h
    linarith
  have hNuInterpDistRight : dist (v.nu2 (interp x x' t)) (v.nu2 x') ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx' 2
    rw [dist_comm (interp x x' t) x'] at h
    linarith
  have hNuInterpEstimate := dist_sq_interp_le (v.nu2 x) (v.nu2 x') (v.nu2 (interp x x' t)) ht
  have hPairEstimate := restrictedStabilizer v hx hx'
  have he := section_mass_defect_nonneg v hx' hx
  have hForwardEstimate := section_mass_defect_nonneg v hx hx'
  have hTMulOneSubNonneg : 0 ≤ t * (1 - t) := mul_nonneg hTNonneg (sub_nonneg.2 hTLeOne)
  have hA : dist (v.nu2 (interp x x' t)) (interp (v.nu2 x) (v.nu2 x') t) ^ 2 ≤
      t * (1 - t) * (dist x x' ^ 2 - dist (v.nu2 x) (v.nu2 x') ^ 2) := by
    nlinarith [hNuInterpEstimate, mul_le_mul_of_nonneg_left hNuInterpDistLeft (sub_nonneg.2 hTLeOne), mul_le_mul_of_nonneg_left hNuInterpDistRight hTNonneg]
  have hB : t * (1 - t) * (dist x x' ^ 2 - dist (v.nu2 x) (v.nu2 x') ^ 2) ≤
      t * (1 - t) * (2 * (sectionMassDefect v x' x + sectionMassDefect v x x')) :=
    mul_le_mul_of_nonneg_left (by linarith) hTMulOneSubNonneg
  have hC : t * (1 - t) * (2 * (sectionMassDefect v x' x + sectionMassDefect v x x')) ≤ (sectionMassDefect v x' x + sectionMassDefect v x x') / 2 := by
    nlinarith [mul_nonneg (add_nonneg he hForwardEstimate) (sq_nonneg (t - 1 / 2))]
  have hd : dist (v.nu2 (interp x x' t)) (interp (v.nu2 x) (v.nu2 x') t) ≤
      √((sectionMassDefect v x' x + sectionMassDefect v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hy0 : 0 ≤ norm2 y := by unfold MetricCone.norm2; exact dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hd hy0
  linarith [(abs_le.1 hlip).1, hBInterpLower, h3]

theorem mul_pairing_le_pairing_smul {y x : Filtration2 𝔏} (hy : y.mean2 = 0) (hx : x.mean2 = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.nu2 x) ≤ v.b y (v.nu2 (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := pairing_interp_ge_sub_mass_defect v hy Filtration2.first_moment_eq_zero2 hx ht'
  have hInterpZeroLeft : interp (0 : Filtration2 𝔏) x (t : ℝ) = t • x := by
    rw [geodesic_eq_smul_box _ _ ht']
    simp
  have hDefectZeroRight : sectionMassDefect v x 0 = 0 := by
    unfold sectionMassDefect
    rw [v.center_zero, v.busemann_origin]
    simp [MetricCone.pairing2, MetricCone.norm2]
  have hDefectZeroLeft : sectionMassDefect v 0 x = 0 := by
    unfold sectionMassDefect
    rw [busemann_zero_left2]
    simp [MetricCone.pairing2, MetricCone.norm2, dist_comm (0 : Filtration2 𝔏) x]
  have hBNuZero : v.b y (v.nu2 0) = 0 := by rw [v.center_zero, v.busemann_origin]
  rw [hInterpZeroLeft, hDefectZeroRight, hDefectZeroLeft, hBNuZero] at key
  simpa using key

end ZeroEstimates
