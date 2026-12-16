/- Reading edition
Proves partition entropy is nonnegative, deduces nonnegativity of the self pairing
integral for partition paths, and records consequences of adaptedness for path pairings
and functor values.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
import P.Auxiliary.J.JointMeasureMarginalsAndMoments

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FunctionalUltralimits
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {x : PartitionPath N}

private theorem partition_entropy_nonneg (I : Finset N) (Y : ConfigPartition N) : 0 ≤ partitionEntropy I Y := by
  unfold partitionEntropy
  refine Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)
  exact_mod_cast Finset.dens_le_one

private theorem quantile_inner_self_nonneg (I : Finset N) (x : PartitionPath N) :
    0 ≤ PartitionPath.quantileInner I x x :=
  intervalIntegral.integral_nonneg (partition_entropy_nonneg I _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem comparable_self_of_adapted (h : x.AdaptedTo I) : PartitionPath.ComparableOn I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => sup_le_sup_right (h.mono st) _)
    fun hLe => sup_le_sup_right (h.mono hLe) _⟩

theorem firstMoment_eq_zero_of_adapted {K : Type} [Field K] {M : FiniteRankModel.{u} K} {Q : PartitionPath N → Prop}
    {F : PartitionPath N → M.F}
    (h : GaussianStepIntersections Q F) (hx : Q x) (hI : x.AdaptedTo I) : (F x).mean2 = 0 := by
  set p := √(PartitionPath.quantileInner I x x)
  have hp : p ^ 2 = PartitionPath.quantileInner I x x := Real.sq_sqrt (quantile_inner_self_nonneg I x)
  have hc := h I x x hx hx (comparable_self_of_adapted hI) p p 0 hp (by rw [← sq, hp]) (by simpa using hp)
  have hGaussianMap : (F x).extendedGroupLaw = (gaussianReal 0 1).map (p * ·) := by
    refine Filtration2.extendedGroupLaw_eq_of_tail _ fun a => ?_
    have e := hc a a
    rw [inf_idem] at e
    have hs : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} =
        ((p * ·) ⁻¹' Set.Ici a) ×ˢ Set.univ := by
      ext; simp
    rw [FiniteRankModel.val_eq_dim, e, gaussianQuadrant, hs, measureReal_prod_prod,
      map_measureReal_apply (measurable_const_mul p) measurableSet_Ici]
    simp
  rw [Filtration2.mean2, hGaussianMap, gaussianReal_map_const_mul, integral_id_gaussianReal, mul_zero]

end AuxiliaryTheory.PlanarValuation.FunctionalUltralimits
