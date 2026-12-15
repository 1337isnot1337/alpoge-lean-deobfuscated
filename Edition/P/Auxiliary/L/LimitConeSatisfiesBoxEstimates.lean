/- Reading edition
Verifies that the ultralimit cone model satisfies every box-estimate axiom, including
equivariance, 1-Lipschitz projection, norm identity, geodesic concavity, homogeneity and
the squared-distance inequality, by passing per-index bounds through ultrafilter limits.
-/

module
public import P.Auxiliary.U.UltralimitConeConstruction
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.weightData2
open FiltrationApproximation

variable {R : GrowthScale} {S : FinitePlace2 R} {T : ℕ → admissibleDefect S.A}

private theorem div_lam_sq_le_scaled_mul {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  calc a / (S.lam i : ℝ) ^ 2 ≤ b * c / (S.lam i : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [abs_inv_lambda_mul, abs_inv_lambda_mul]; ring

private theorem exists_centered_representative {x : S.ambientCone} {y : ℕ → S.A.M.F} (h : S.DegreeCompatible y x) :
    ∃ c : ScaledSeqSpace S, (∀ i, c.val i = (y i).center2) ∧ MetricUltralimit.mk c = x := by
  have e := h.tendsto_scaled_norm.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  refine ⟨⟨fun i => (y i).center2, C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩,
    fun _ => rfl, MetricUltralimit.mk_eq_iff_scaled_dist_tendsto_zero.2 (e.congr fun i => ?_)⟩
  · have d := Filtration2.dist_truncation_le (mass_eq_one S.A) (y i) 0
    rwa [Filtration2.truncation_zero] at d
  · rw [abs_inv_lambda_mul, dist_comm]

private theorem tendsto_inner_div_lam_sq {x z : S.ambientCone} {y y'} (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y' z) :
    Tendsto (fun i => MetricCone.pairing2 (y i).center2 (y' i).center2 / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (MetricCone.pairing2 x z)) := by
  obtain ⟨c, hc, rfl⟩ := exists_centered_representative h
  obtain ⟨c', hc', rfl⟩ := exists_centered_representative h'
  refine (MetricUltralimit.tendsto_scaled_inner c c').congr fun i => ?_
  rw [hc, hc']; ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).BoxEstimates)
include H

private theorem limitProj_smul (g : ProjectiveVarieties2) (x : S.X) : limitProj H (g • x).1 = g • limitProj H x.1 := by
  obtain ⟨-, b, e⟩ := S.rep_spec2 x
  obtain ⟨-, b', e'⟩ := ((S.rep_spec2 x).modularAction g).1
  change limitProj H (S.renameCone g x.1) = _
  rw [e', e, limitProj_mk, limitProj_mk, smul_mk2]
  exact MetricUltralimit.mk_eq_of_eventually_eq (H.mono fun i hi => hi.actOn (g i) _)

private theorem dist_limitProj_zero (x : S.X) : dist (limitProj H x.1) (limitProj H 0) = MetricCone.norm2 x.1 := by
  have h := S.rep_spec2 x
  have lim := h.tendsto_scaled_norm.2.1
  obtain ⟨-, b, e⟩ := h
  rw [e] at lim ⊢
  rw [limitProj_mk, limitProj_zero]
  refine tendsto_nhds_unique (MetricUltralimit.tendsto_dist_ultraproduct _ _) (lim.congr' (H.mono fun i hi => ?_))
  simp only [projSeq, FrameReduction.base_proof]
  rw [abs_inv_lambda_mul, hi.busemann]

private theorem limitPairing_geodesicConcave (x : S.ambientCone) : CompleteCATZeroSpace.isGeodesicConcave (limitPairing x : HasTaggedMatrixLimit S T → ℝ) := by
  intro p q t ht
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 q
  obtain ⟨z, hz⟩ := MetricUltralimit.exists_cat0_interpolant p q ht
  rw [MetricUltralimit.geodesic_mk_eq p q z ht hz]
  refine le_of_tendsto_of_tendsto (((tendsto_limitPairing H y p).const_mul _).add ((tendsto_limitPairing H y q).const_mul _))
    (tendsto_limitPairing H y z) (H.mono fun i hi => ?_)
  dsimp only
  rw [hz, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hi.busemann_regular _ _ _ t ht) (sq_nonneg _)

private theorem limitPairing_limitProj_zero (x : S.ambientCone) : limitPairing x (limitProj H 0) = 0 := by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  rw [limitProj_zero]
  exact tendsto_nhds_unique (tendsto_limitPairing H y FrameReduction.base_proof)
    (tendsto_const_nhds.congr' (H.mono fun i hi => by simp [FrameReduction.base_proof, hi.slopeAtBase]))

private theorem limitPairing_smul (t : ℝ≥0) (x : S.ambientCone) (p : HasTaggedMatrixLimit S T) : limitPairing (t • x) p = t * limitPairing x p := by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 p
  rw [MetricUltralimit.smul_mk2]
  refine tendsto_nhds_unique (tendsto_limitPairing H _ q)
    (((tendsto_limitPairing H y q).const_mul (t : ℝ)).congr' (H.mono fun i hi => ?_))
  simp only [MetricUltralimit.smulRepresentative, hi.busemann_smul_shift, mul_div_assoc]

private theorem limitPairing_smul_smul (g : ProjectiveVarieties2) (x : S.X) (p : HasTaggedMatrixLimit S T) : limitPairing (g • x).1 (g • p) = limitPairing x.1 p := by
  obtain ⟨-, b, e⟩ := S.rep_spec2 x
  obtain ⟨-, b', e'⟩ := ((S.rep_spec2 x).modularAction g).1
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 p
  change limitPairing (S.renameCone g x.1) _ = _
  rw [e', e, smul_mk2]
  exact tendsto_nhds_unique (tendsto_limitPairing H _ _)
    ((tendsto_limitPairing H _ q).congr' (H.mono fun i hi => congrArg (· / _) (hi.pairing3 (g i) _ _).symm))

private theorem limitPairing_sub_le_dist_mul (x z : S.ambientCone) (p q : HasTaggedMatrixLimit S T) :
    (limitPairing x p - limitPairing z p) - (limitPairing x q - limitPairing z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨y', rfl⟩ := MetricUltralimit.mk_surjective2 z
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 q
  refine le_of_tendsto_of_tendsto
    (((tendsto_limitPairing H y p).sub (tendsto_limitPairing H y' p)).sub ((tendsto_limitPairing H y q).sub (tendsto_limitPairing H y' q)))
    ((MetricUltralimit.tendsto_dist_ultraproduct y y').mul (MetricUltralimit.tendsto_dist_ultraproduct p q)) (H.mono fun i hi => ?_)
  dsimp only
  rw [← sub_div, ← sub_div, ← sub_div]
  exact div_lam_sq_le_scaled_mul i (hi.abs_pairing_sub_le_of_volume_zero _ _ _ _)

private theorem inner_le_limitPairing (x z : S.X) : MetricCone.pairing2 x.1 z.1 ≤ limitPairing x.1 (limitProj H z.1) := by
  have hx := S.rep_spec2 x
  have hz := S.rep_spec2 z
  have lim := tendsto_inner_div_lam_sq hx hz
  obtain ⟨-, b, e⟩ := hx
  obtain ⟨-, b', e'⟩ := hz
  rw [e, e'] at lim ⊢
  rw [limitProj_mk]
  exact le_of_tendsto_of_tendsto lim (tendsto_limitPairing H _ _)
    (H.mono fun i hi => div_le_div_of_nonneg_right (hi.gramLe _ _) (sq_nonneg _))

private theorem dist_limitProj_sq_le (x : S.ambientCone) (p : HasTaggedMatrixLimit S T) :
    dist p (limitProj H x) ^ 2 ≤ dist p (limitProj H 0) ^ 2 + MetricCone.norm2 x ^ 2 - 2 * limitPairing x p := by
  obtain ⟨y, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 p
  rw [limitProj_mk, limitProj_zero]
  refine le_of_tendsto_of_tendsto ((MetricUltralimit.tendsto_dist_ultraproduct q (projSeq H y)).pow 2)
    ((((MetricUltralimit.tendsto_dist_ultraproduct q FrameReduction.base_proof).pow 2).add ((MetricUltralimit.tendsto_scaled_norm y).pow 2)).sub
      ((tendsto_limitPairing H y q).const_mul 2)) (H.mono fun i hi => ?_)
  have h := div_le_div_of_nonneg_right (hi.dist_sq_le (y.val i) (q.val i)) (sq_nonneg (S.lam i : ℝ))
  have e : ∀ a : ℝ, (|1 / (S.lam i : ℝ)| * a) ^ 2 = a ^ 2 / (S.lam i : ℝ) ^ 2 := fun a => by
    rw [abs_inv_lambda_mul]; ring
  simp only [projSeq, FrameReduction.base_proof, e]
  rwa [sub_div, add_div, mul_div_assoc] at h

theorem limit_satisfies_cone_axioms : (limitCone H).BoxEstimates where
  actOn g x := limitProj_smul H g x
  dist_le3 x z := by
    have h := (exists_limitProj H).choose_spec.1.dist_le_mul x.1 z.1
    rwa [NNReal.coe_one, one_mul] at h
  busemann x := dist_limitProj_zero H x
  busemann_regular x := limitPairing_geodesicConcave H x.1
  slopeAtBase x := limitPairing_limitProj_zero H x.1
  busemann_smul_shift t x p := limitPairing_smul H t x.1 p
  pairing3 g x p := limitPairing_smul_smul H g x p
  abs_pairing_sub_le_of_volume_zero x z p q := limitPairing_sub_le_dist_mul H x.1 z.1 p q
  gramLe x z := inner_le_limitPairing H x z
  dist_sq_le x p := dist_limitProj_sq_le H x.1 p

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.weightData2
