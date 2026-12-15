/- Reading edition
Computes relative values and distances between realized scaled points using the Gaussian
hinge function E[max(dZ − ϑ, 0)], including comparisons between rescaled points and shift
overlap formulas.
-/

module
public import P.Auxiliary.R.RealizationVolumesAndShifts
import P.Auxiliary.G.GaussianHingeScalingAndTails
import P.Auxiliary.B.BlockExpressionsAndShiftOverlapLimits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open CompleteCATZeroSpace

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : Functional N}

theorem Closed2.shift_overlap_eq_rel_shift (T : Closed2) (F G : T.X) (r : ℝ) :
    ImportedChain.shiftOverlap F G r = (T.rel F.pt.1 (T.scale2 (-r) G.pt.1)).toReal := by
  rw [T.tensorPowEqShift, neg_neg, MeasuredLattice.rel_eq_ofReal]
  exact (ENNReal.toReal_ofReal (sub_nonneg.2 (ValuedLattice.strict.monotone inf_le_left))).symm

namespace Realization
variable (R : Realization Q f) (hQ : ChainClosure Q) (hf : BoxEstimates Q f) (hp : SatisfiesHingeLaw Q f) {x x' : PartitionPath N} {I
    : Finset N}
include hf hp

theorem rel_shift_eq_gaussian_hinge (hx : Q x) (hx' : Q x') (h : PartitionPath.Comparable3 I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale2 (-ϑ) (R.U x'))).toReal = gaussianHinge (PartitionPath.quantileDist I x x') ϑ := by
  rw [R.rel_U_level hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem dist_eq_comparable (hx : Q x) (hx' : Q x') (h : PartitionPath.Comparable3 I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = PartitionPath.quantileDist I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianHinge 1 r) := by
  have d0 : 0 ≤ PartitionPath.quantileDist I x x' := Real.sqrt_nonneg _
  have hd : PartitionPath.quantileDist I x' x = PartitionPath.quantileDist I x x' := by
    unfold PartitionPath.quantileDist; congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
  have shiftOverlap : ∀ r, n.shiftOverlap n' r + n'.shiftOverlap n r = 2 * gaussianHinge (PartitionPath.quantileDist I x x') r := fun r => by
    rw [R.T.shift_overlap_eq_rel_shift, R.T.shift_overlap_eq_rel_shift, e, e', R.rel_shift_eq_gaussian_hinge hf hp hx hx' h, R.rel_shift_eq_gaussian_hinge hf hp hx'
        hx h.symm,
      hd, two_mul]
  rw [← Real.sqrt_sq d0, ← Real.sqrt_mul (sq_nonneg _)]
  change √(2 * ∫ r in Set.Ioi (0 : ℝ), (n.shiftOverlap n' r + n'.shiftOverlap n r)) = _
  simp_rw [shiftOverlap]
  rw [MeasureTheory.integral_const_mul, integral_gaussianHinge_scale d0]
  congr 1
  ring

include hQ
theorem rel_shift_origin_eq_gaussian_hinge (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.scale2 c (R.U x)) (R.T.scale2 φ R.T.o)).toReal = gaussianHinge x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.scale2 φ R.T.o = R.T.scale2 c (R.T.scale2 (-(c - φ)) (R.U PartitionPath.topPath)) := by
    rw [← Closed2.shift_add5 _ _ o, R.U_zero]; congr 1; ring
  rw [e, Closed2.rel_tensor_self _ (R.mem x hx) (R.T.tensorPow_mem _ _ o), R.rel_shift_eq_gaussian_hinge hf hp hx hQ.zero
      hI.compatible_zero2,
    hI.dist_zero_eq_norm]

private theorem scaled_point_eq_geodesic (hx : Q x) {ξ compositeMap : ℝ} (h₀ : 0 < compositeMap) (le : compositeMap ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.scale_transfer_props ξ)) (e' : n'.pt.1 = R.U (x.scale_transfer_props compositeMap)) : n' = interp ImportedChain.o n (compositeMap / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have o : (ImportedChain.o : R.T.X).pt.1 = R.U PartitionPath.topPath := (SubmoduleModel.Sub.pow_unit _).trans R.U_zero.symm
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.scale_transfer_props y) →
      dist ImportedChain.o m = y * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianHinge 1
          r) := fun hy em => by
    rw [dist_comm, R.dist_eq_comparable hf hp (hQ.scale hx hy) hQ.zero (hI.scale_transfer_props hy).compatible_zero2 em o,
      (hI.scale_transfer_props hy).dist_zero_eq_norm, (hQ.plus hx).norm_scale hy]
  refine CompleteCATZeroSpace.eq_geodesic_of_dist_le ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩ ?_ ?_
  · rw [d h₀ e', d hξ e]; field_simp; rfl
  · rw [R.dist_eq_comparable hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.compatible_scales h₀ hξ) e' e,
      hI.dist_scale_scale2 h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
    field_simp; ring_nf; rfl

theorem inf_shift_scaled_le_shift_scaled (hx : Q x) {ξ compositeMap : ℝ} (h₀ : 0 < compositeMap) (le : compositeMap ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.scale2 (ξ * β) (R.U (x.scale_transfer_props ξ)) ≤ R.T.scale2 (compositeMap * β) (R.U (x.scale_transfer_props compositeMap)) := by
  have hξ := h₀.trans_le le
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have mU := R.mem _ (hQ.scale hx hξ)
  have pt := fun {y} (hy : Q y) =>
    R.exists_point_of_gaussian_bound hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have lub :=
    (ImportedChain.isLUB_geodesic_pt ImportedChain.o n ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.scaled_point_eq_geodesic hQ hf hp hx h₀ le e e'] at lub
  have c : ∀ a (A : R.T.L Unit), ((ShiftValuedLattice.shift a A : R.T.L Unit) : R.T.Sub
      Unit) = R.T.scale2 (-a) A :=
    fun a A => by rw [R.T.tensorPowEqShift, neg_neg]; rfl
  dsimp only at lub
  have key := Subtype.coe_le_coe.2 lub
  rw [Sublattice.coe_inf, c, c, e, e', show (ImportedChain.o : R.T.X).pt.1 = R.T.o from SubmoduleModel.Sub.pow_unit _,
    show compositeMap / ξ * (ξ * β) = compositeMap * β by field_simp,
    show -(-(1 - compositeMap / ξ) * (ξ * β)) = (ξ - compositeMap) * β by field_simp] at key
  have o' := R.T.tensorPow_mem (-(compositeMap * β)) _ o
  have hRT2 := R.T.tensorPow_mem ((ξ - compositeMap) * β) _ mU
  have := (Closed2.shift_le_shift_iff (compositeMap * β) ((R.T.C Unit).inf_mem o' hRT2) (R.mem _ (hQ.scale hx h₀))).2 key
  rwa [Closed2.shift_inf _ o' hRT2, ← Closed2.shift_add5 _ _ o, ← Closed2.shift_add5 _ _ mU, add_neg_cancel,
      Closed2.shift_zero o,
    show compositeMap * β + (ξ - compositeMap) * β = ξ * β by ring] at this

theorem shift_overlap_inf_eq_hinge_sub (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.shiftOverlap (R.T.o ⊓ R.T.scale2 c (R.U x)) φ = gaussianHinge x.norm (c - φ) - gaussianHinge x.norm c := by
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have h0 := R.rel_shift_origin_eq_gaussian_hinge hQ hf hp hx c 0
  rw [Closed2.shift_zero o, sub_zero] at h0
  rw [← SubmoduleModel.Sub.pow_unit R.T.o, Closed2.shiftOverlap_inf_pow_eq_rel_sub (R.T.tensorPow_mem _ _ (R.mem x hx)) hφ, SubmoduleModel.Sub.pow_unit,
    R.rel_shift_origin_eq_gaussian_hinge hQ hf hp hx, h0]
end Realization

end AuxiliaryTheory
