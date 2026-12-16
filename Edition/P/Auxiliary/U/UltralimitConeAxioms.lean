/- Reading edition
If TargetAxioms hold eventually along R.U, scaled ultralimits yield ConeAxioms. The
proof transfers equivariance, the distance and norm laws, geodesic concavity,
homogeneity, the four-point inequality and the pairing and squared-distance bounds.
-/

module

public import P.Auxiliary.U.UltralimitOfTargetData
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ProductConeConstruction
open FiltrationApproximation

variable {R : GrowthScale} {S : AdmissibleModelData R} {T : ℕ → TargetData S.A}

private theorem tendsto_target_distance_div_scale (p q : TargetSeqSpace S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (MetricUltralimit.mk p) (MetricUltralimit.mk q))) :=
  (MetricUltralimit.tendsto_dist_ultraproduct p q).congr fun i => abs_inv_lambda_mul S i _

private theorem exists_compatible_representative (x : S.X) : ∃ y : ScaledSeqSpace S, S.IsAdmissibleRep y.val x.1 ∧
    x.1 = MetricUltralimit.mk y := by
  obtain ⟨adm, b, e⟩ := S.rep_spec2 x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem exists_reps_smul (g : FiniteRenamingSequence) (x : S.X) :
    ∃ y y' : ScaledSeqSpace S, x.1 = MetricUltralimit.mk y ∧ (g • x).1 = MetricUltralimit.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := exists_compatible_representative x
  obtain ⟨-, b, e'⟩ := (rep.rename g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendsto_inner_div_lam_sq {x z : S.ambientCone} {y y'} (h : S.IsAdmissibleRep y x) (h' : S.IsAdmissibleRep y' z) :
    Tendsto (fun i => MetricCone.pairing2 (y i).centerByFirstMoment (y' i).centerByFirstMoment / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
        (𝓝 (MetricCone.pairing2 x z)) := by
  have lim := (h.tendsto_scaled_inner h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [Filtration2.inner_centerByFirstMoment (mass_eq_one S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).TargetAxioms)
include H

private theorem limitProj_smul (g : FiniteRenamingSequence) (x : S.X) : limitProj H (g • x).1 = g • limitProj H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := exists_reps_smul g x
  rw [e, e', limitProj_mk, limitProj_mk, smul_mk2]
  exact MetricUltralimit.mk_eq_of_eventually_eq (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.lift_equivariant _ _))

private theorem dist_limitProj_zero (x : S.X) : dist (limitProj H x.1) (limitProj H 0) = MetricCone.norm2 x.1 := by
  obtain ⟨y, rep, e⟩ := exists_compatible_representative x
  refine tendsto_nhds_unique ?_ rep.tendsto_scaled_norm.2.1
  rw [e, limitProj_mk, limitProj_zero]
  exact (tendsto_target_distance_div_scale _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.dist_lift_base _))

private theorem limitPairing_geodesicConcave (x : S.ambientCone) : CompleteCATZeroSpace.isGeodesicConcave
    (limitPairing x : TargetUltralimit S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 q
  obtain ⟨m, hm⟩ := MetricUltralimit.exists_cat0_interpolant p q ht
  rw [MetricUltralimit.geodesic_mk_eq p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendsto_limitPairing H y p).const_mul _).add ((tendsto_limitPairing H y q).const_mul _))
    (tendsto_limitPairing H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.geodesicConcave_busemann _ _ _ t ht) (sq_nonneg _)

private theorem limitPairing_limitProj_zero (x : S.ambientCone) : limitPairing x (limitProj H 0) = 0 := by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  rw [limitProj_zero]
  refine tendsto_nhds_unique (tendsto_limitPairing H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [TargetSeqSpace.baseSeq, hi.busemann_base, zero_div]

private theorem limitPairing_smul (t : ℝ≥0) (x : S.ambientCone) (p : TargetUltralimit S T) : limitPairing (t • x) p =
    t * limitPairing x p := by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  rw [MetricUltralimit.smul_mk2]
  refine tendsto_nhds_unique (tendsto_limitPairing H _ p) (((tendsto_limitPairing H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [MetricUltralimit.smulRepresentative, hi.busemann_smul, mul_div_assoc]

private theorem limitPairing_smul_smul (g : FiniteRenamingSequence) (x : S.X) (p : TargetUltralimit S T) :
    limitPairing (g • x).1 (g • p) = limitPairing x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := exists_reps_smul g x
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  rw [e, e', smul_mk2]
  refine tendsto_nhds_unique (tendsto_limitPairing H _ _) ((tendsto_limitPairing H y p).congr' (H.mono fun i hi => ?_))
  simp only [TargetSeqSpace.actOnSequence, hy, hi.busemann_invariant]

private theorem limitPairing_sub_le_dist_mul (x z : S.ambientCone) (p q : TargetUltralimit S T) :
    (limitPairing x p - limitPairing z p) - (limitPairing x q - limitPairing z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨y', rfl⟩ := MetricUltralimit.mk_surjective2 z
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 q
  refine le_of_tendsto_of_tendsto (((tendsto_limitPairing H y p).sub (tendsto_limitPairing H y' p)).sub
    ((tendsto_limitPairing H y q).sub (tendsto_limitPairing H y' q))) ((MetricUltralimit.tendsto_dist_ultraproduct
        y y').mul (tendsto_target_distance_div_scale p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, abs_inv_lambda_mul, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.busemann_four_point_le _ _ _ _) (sq_nonneg _)

private theorem inner_le_limitPairing (x z : S.X) : MetricCone.pairing2 x.1 z.1 ≤ limitPairing x.1 (limitProj H z.1) := by
  obtain ⟨y, rep, e⟩ := exists_compatible_representative x
  obtain ⟨y', hRepZ, e'⟩ := exists_compatible_representative z
  refine le_of_tendsto_of_tendsto (tendsto_inner_div_lam_sq rep hRepZ) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', limitProj_mk]
    exact tendsto_limitPairing H y (projSeq H y')
  · exact div_le_div_of_nonneg_right (hi.gramLe _ _) (sq_nonneg _)

private theorem dist_limitProj_sq_le (x : S.ambientCone) (p : TargetUltralimit S T) :
    dist p (limitProj H x) ^ 2 ≤ dist p (limitProj H 0) ^ 2 + MetricCone.norm2 x ^ 2 - 2 * limitPairing x p := by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  rw [limitProj_mk, limitProj_zero]
  refine le_of_tendsto_of_tendsto ((tendsto_target_distance_div_scale p _).pow 2)
      ((((tendsto_target_distance_div_scale p TargetSeqSpace.baseSeq).pow 2).add
    ((MetricUltralimit.tendsto_scaled_norm y).pow 2)).sub ((tendsto_limitPairing H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [abs_inv_lambda_mul, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.dist_sq_le _ _) (sq_nonneg _)

theorem limitCone_valid : (limitCone H).ConeAxioms where
  lift_equivariant := limitProj_smul H
  dist_lift_le x y := ((exists_limitProj H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  dist_lift_base := dist_limitProj_zero H
  geodesicConcave_busemann x := limitPairing_geodesicConcave H x.1
  busemann_base x := limitPairing_limitProj_zero H x.1
  busemann_smul t x := limitPairing_smul H t x.1
  busemann_invariant := limitPairing_smul_smul H
  busemann_four_point_le x y := limitPairing_sub_le_dist_mul H x.1 y.1
  gramLe := inner_le_limitPairing H
  dist_sq_le x := dist_limitProj_sq_le H x.1

end AuxiliaryTheory.GrowthScaleModels.ProductConeConstruction
