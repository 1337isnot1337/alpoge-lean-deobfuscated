/- Reading edition
For centered points with zero first moment, shows the section mass defect is nonnegative,
the pairing is Lipschitz in each argument, and pairing a point with its image gives its
squared norm.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

def sectionMassDefect (u x : Filtration2 𝔏) : ℝ := v.b u (v.nu2 x) - pairing2 u x

theorem centered_of_first_moment_zero {x : Filtration2 𝔏} (hx : x.mean2 = 0) : x.center2 = x := by
  unfold Filtration2.center2
  rw [hx, neg_zero, Filtration2.translate_zero]

theorem section_mass_defect_nonneg {u x : Filtration2 𝔏} (hu : u.mean2 = 0) (hx : x.mean2 = 0) : 0 ≤ sectionMassDefect v u x := by
  have h := (v.inner_le_busemann u x).1
  rw [centered_of_first_moment_zero hu, centered_of_first_moment_zero hx] at h
  unfold sectionMassDefect
  linarith

theorem abs_pairing_sub_le_dist_left {y y' : Filtration2 𝔏} (hy : y.mean2 = 0) (hy' : y'.mean2 = 0) {n : v.T.toMeasuredLattice.X}
    (hn : v.volume3 n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n ImportedChain.o := by
  have h := (v.center_properties y y').2.2.2.2 n ImportedChain.o hn v.height_origin
  rw [v.busemann_origin, v.busemann_origin, sub_zero, sub_zero, centered_of_first_moment_zero hy, centered_of_first_moment_zero hy'] at h
  exact h

theorem abs_pairing_sub_le_dist_right {y : Filtration2 𝔏} (hy : y.mean2 = 0) {n n' : v.T.toMeasuredLattice.X} (hn : v.volume3 n = 0)
    (hn' : v.volume3 n' = 0) : |v.b y n - v.b y n'| ≤ norm2 y * dist n n' := by
  have h0 : ∀ m, v.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have := v.busemann_smul_shift (0 : ℝ≥0) 0 y m
    rw [Filtration2.translate_zero] at this
    rw [this, NNReal.coe_zero, zero_mul]
  have hz : ((0 : ℝ≥0) • y).mean2 = 0 := by rw [MetricCone.zero_smul2, Filtration2.first_moment_eq_zero2]
  have h := (v.center_properties y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  rw [h0, h0, sub_zero, sub_zero, centered_of_first_moment_zero hy, centered_of_first_moment_zero hz, MetricCone.zero_smul2] at h
  simpa [MetricCone.norm2] using h

theorem abs_pairing_image_sub_le {y y' x x' : Filtration2 𝔏} (hy : y.mean2 = 0) (hy' : y'.mean2 = 0) (hx : x.mean2 = 0)
    (hx' : x'.mean2 = 0) :
    |v.b y (v.nu2 x) - v.b y' (v.nu2 x')| ≤ norm2 y * dist x x' + dist y y' * norm2 x' := by
  have hl := v.center_properties x x'
  have h1 := abs_pairing_sub_le_dist_right v hy (hl.2.1) ((v.center_properties x' x).2.1) (n := v.nu2 x) (n' := v.nu2 x')
  have h2 := abs_pairing_sub_le_dist_left v hy hy' ((v.center_properties x' x).2.1) (n := v.nu2 x')
  rw [v.dist_center_origin, centered_of_first_moment_zero hx'] at h2
  have hd : dist (v.nu2 x) (v.nu2 x') ≤ dist x x' := by
    have := hl.1
    rwa [centered_of_first_moment_zero hx, centered_of_first_moment_zero hx'] at this
  have hy0 := MetricCone.normOf_nonneg y
  calc |v.b y (v.nu2 x) - v.b y' (v.nu2 x')|
      ≤ |v.b y (v.nu2 x) - v.b y (v.nu2 x')| + |v.b y (v.nu2 x') - v.b y' (v.nu2 x')| := abs_sub_le _ _ _
    _ ≤ norm2 y * dist (v.nu2 x) (v.nu2 x') + dist y y' * norm2 x' := add_le_add h1 h2
    _ ≤ norm2 y * dist x x' + dist y y' * norm2 x' := by gcongr

theorem pairing_self_image_eq_norm_sq {x : Filtration2 𝔏} (hx : x.mean2 = 0) : v.b x (v.nu2 x) = norm2 x ^ 2 := by
  have h1 := (v.inner_le_busemann x x).1
  have h2 := v.abs_busemann_le x (v.nu2 x)
  rw [v.dist_center_origin, centered_of_first_moment_zero hx] at h2
  rw [centered_of_first_moment_zero hx, MetricCone.inner_self] at h1
  have h3 := (abs_le.mp h2).2
  nlinarith

theorem restrictedStabilizer {x x' : Filtration2 𝔏} (hx : x.mean2 = 0) (hx' : x'.mean2 = 0) :
    dist x x' ^ 2 - 2 * (sectionMassDefect v x' x + sectionMassDefect v x x') ≤ dist (v.nu2 x) (v.nu2 x') ^ 2 := by
  have hl := (v.center_properties x x').2.2.2.2 (v.nu2 x) (v.nu2 x') (v.center_properties x x).2.1
    (v.center_properties x' x').2.1
  rw [centered_of_first_moment_zero hx, centered_of_first_moment_zero hx', pairing_self_image_eq_norm_sq v hx, pairing_self_image_eq_norm_sq v hx'] at hl
  have hD := MetricCone.dist_sq_eq_norm_sq_sub_inner x x'
  have hc := MetricCone.inner_comm x x'
  have e1 := section_mass_defect_nonneg v hx' hx
  have e2 := section_mass_defect_nonneg v hx hx'
  unfold sectionMassDefect at e1 e2 ⊢
  have h := (abs_le.mp hl).2
  have hDistNuNonneg := dist_nonneg (x := v.nu2 x) (y := v.nu2 x')
  have hDistNonneg := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist x x' - dist (v.nu2 x) (v.nu2 x'))]

end ZeroEstimates
