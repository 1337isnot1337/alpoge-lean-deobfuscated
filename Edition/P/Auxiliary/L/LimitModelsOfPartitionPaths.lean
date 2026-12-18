/- Reading edition
Constructs limiting coordinate functions along an ultrafilter and proves that the
resulting filtrations preserve distances, norms, additivity, and lifts for adapted
partition paths.
-/

module
public import P.Auxiliary.F.FullLimitConstructionConditionsPart2
import P.Auxiliary.W.WeightedCopyTransformLimits
import P.Auxiliary.J.JointLawsOfWeightedPartitionCopies
import P.Auxiliary.L.LatticeExpressionClosurePart2
import P.Auxiliary.Q.QuadrantLimitsAndGaussianDifferences

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace LimitConstruction
variable (P : LimitConstruction) (W : ℕ → SystemTransform) (𝒰 : Ultrafilter ℕ)
theorem exists_limit_functionals : ∃ J Δ, P.SchemeValuesConverge W 𝒰 J Δ :=
  ⟨fun s => exists_ultrafilter_limit 𝒰 fun i => P.J (s.mapPaths (W i).weightedCopies), fun ℓ => fun s => exists_ultrafilter_limit 𝒰 fun i => P.Δ ℓ (s.mapPaths (W i).weightedCopies),
    fun s hs => ⟨(P.transform_limit_ultralimit_weighted_copies P.model.nestedBound_self 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.transform_limit_ultralimit_weighted_copies (P.model.nestedBound_at_prime hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem jointMeasure_rescale (W : SystemTransform) {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) :
    Filtration2.jointMeasure (P.F (W.weightedCopies x)) (P.F (W.weightedCopies x')) = W.extendedGroupLaw (Filtration2.jointMeasure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.weightedCopies_eq_sum, W.weightedCopies_eq_sum]
  exact P.jointMeasure_sum_right (hI.mono2 Finset.subset_union_left) (hI'.mono2 Finset.subset_union_right)
    (c := fun c : W.s => (c : ℕ)) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) _

private theorem pair_adapted_of_adapted {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) (ϑ : ℝ) :
    (PathScheme.pairOfPaths x x' ϑ).IsStandard PartitionPath.IsFinitelyAdapted :=
  ⟨fun b => by cases b <;> simpa [PathScheme.pairOfPaths], fun _ => ⟨true, fun _ => by simp [PathScheme.pairOfPaths]⟩⟩

variable {W} in
private theorem exists_gaussian_limit_joint (hW : SystemTransform.VanishingWeights W) {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂Filtration2.jointMeasure (P.F ((W i).weightedCopies x)) (P.F ((W i).weightedCopies x'))) atTop
          (𝓝 (∫ z, f z ∂gaussianPair p q r)) := by
  set μ := Filtration2.jointMeasure (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨Filtration2.memLp_fst_jointMeasure _ _, Filtration2.memLp_snd_jointMeasure _ _⟩
  have m1 : ∫ z, z.1 ∂μ = 0 := by
    rw [← (P.rep.state_comparison_of_same_subset chainClosure_reachable P.model hx).1, Filtration2.mean2, ← Filtration2.map_fst_jointMeasure _ (P.F x'),
      integral_map (by fun_prop) (by fun_prop)]
  have hIntegralSndZero : ∫ z, z.2 ∂μ = 0 := by
    rw [← (P.rep.state_comparison_of_same_subset chainClosure_reachable P.model hx').1, Filtration2.mean2, ← Filtration2.map_snd_jointMeasure (P.F x),
      integral_map (by fun_prop) (by fun_prop)]
  have hIntegrable := h2.integrable one_le_two
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ :=
    hW.weighted_planar_central_limit μ h2 (Prod.ext ((fst_integral hIntegrable).trans m1) ((snd_integral hIntegrable).trans hIntegralSndZero))
  refine ⟨p, q, r, ?_, fun f C hf hC => ?_⟩
  · have f1 := Filtration2.memLp_fst_jointMeasure (P.F x) (P.F x')
    have f2 := Filtration2.memLp_snd_jointMeasure (P.F x) (P.F x')
    have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
      simp_rw [sub_sq, mul_assoc]
      have A : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ := f1.integrable_sq
      have B : Integrable (fun z : ℝ × ℝ => 2 * (z.1 * z.2)) μ := (f1.integrable_mul f2).const_mul 2
      rw [integral_add (f := fun z => z.1 ^ 2 - 2 * (z.1 * z.2)) (A.sub B) f2.integrable_sq,
        integral_sub (f := fun z => z.1 ^ 2) A B, integral_const_mul]
    rw [Filtration2.dist_sq_eq_integral_shiftOverlap, e, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.jointMeasure_rescale _ hx hx', integral_gaussianPair p q r hf] using lim f C hf hC

variable {P W 𝒰} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hl : P.SchemeValuesConverge W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : SystemTransform.VanishingWeights W)
include hl h𝒰 hW

private theorem SchemeValuesConverge.pair_value_eq_add_gaussian_hinge {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) (ϑ : ℝ) :
    J (PathScheme.pairOfPaths x x' ϑ) = ϑ + gaussianHinge (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.exists_gaussian_limit_joint hW hx hx'
  have hPositivePartGrowth : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl _ (pair_adapted_of_adapted hx hx' ϑ)).1
  simp only [SystemTransform.map_towerEval, P.rep.tower_value_eq_hinge chainClosure_reachable P.model ((W _).map_preserves_admissibility hx) ((W _).map_preserves_admissibility hx')] at t
  rw [← integral_hinge_gaussianPair hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) hPositivePartGrowth).mono_left h𝒰).const_add ϑ)

theorem SchemeValuesConverge.transform_limit_bound : IsPartitionModel PartitionPath.IsFinitelyAdapted J Δ := by
  have hJCondition : TransformLimit 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  refine ⟨hJCondition.additionLawsExistIff P.model.functional_axioms, hJCondition.transfer_prime_family_laws P.model.primeDefects fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' => hJCondition.eq hs' hs fun n => P.model.unit (s.mapPaths (W n).weightedCopies) i q hq
      ((W n).map_system_admissible hs) ((W n).map_system_admissible hs'),
    fun s ξ hξ hs => hJCondition.map_rescaleTime P.model s hξ hs, fun s hs => hJCondition.convexOn_weights P.model s hs, fun I x x' ϑ hx hx' hc => ?_⟩
  rw [hl.pair_value_eq_add_gaussian_hinge h𝒰 hW hx hx', P.rep.dist_eq_quantileDist chainClosure_reachable P.model hx hx' hc]
variable {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : DegreeCompatible PartitionPath.IsFinitelyAdapted J M F)
include r

private theorem SchemeValuesConverge.tendsto_dim {ι : Type} [Fintype ι] (w : LatticeExpr ℚ ({x : PartitionPath CoordSlot // x.IsFinitelyAdapted} × ℝ) ι) :
    Tendsto (fun i => FiniteRankModel.size2 (M := P.M) (w.eval (stepAt PartitionPath.IsFinitelyAdapted fun x => P.F ((W i).weightedCopies x)))) 𝒰
      (𝓝 (FiniteRankModel.size2 (M := M) (w.eval (stepAt PartitionPath.IsFinitelyAdapted F)))) :=
  r.tendsto_dim_of_limit chainClosure_reachable (hl.transform_limit_bound h𝒰 hW) _ PartitionPath.IsFinitelyAdapted (fun _ h => h) chainClosure_reachable.zero (fun _ => P.M)
    (fun _ => P.rep.mass) (fun i x => P.F ((W i).weightedCopies x)) (fun i => by rw [(W i).weighted_copies_zero, P.rep.zero])
    (fun s hs => (hl s hs).1.congr fun i => (P.rep.deg _ ((W i).map_system_admissible hs)).symm) w

private theorem SchemeValuesConverge.exists_gaussian_joint {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ Filtration2.jointMeasure (F x) (F x') = gaussianPair p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.exists_gaussian_limit_joint hW hx hx'
  refine ⟨p, q, s, hd, eq_of_quadrant_and_weak_limit (l := (𝒰 : Filter ℕ))
    (fun i => Filtration2.jointMeasure (P.F ((W i).weightedCopies x)) (P.F ((W i).weightedCopies x'))) (fun a b => ?_)
    (fun f hf hb => (lim f 1 hf fun z => (hb z).trans (by linarith [norm_nonneg z])).mono_left h𝒰)⟩
  simp only [Filtration2.jointMeasure_Ici_prod_Ici]
  exact hl.tendsto_dim h𝒰 hW r (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))

theorem SchemeValuesConverge.dist_eq2 {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, e⟩ := hl.exists_gaussian_joint h𝒰 hW r hx hx'
  have := Filtration2.dist_sq_eq_integral_shiftOverlap (F x) (F x')
  rw [e, integral_sq_sub_gaussianPair, ← hd] at this
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
theorem SchemeValuesConverge.exists_gaussian_dim (x x' : PartitionPath CoordSlot) (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) : ∃ p q r, ∀ a b,
    FiniteRankModel.size2 (M := M) ((F x).step a ⊓ (F x').step b) = gaussianQuadrant p q r a b := by
  obtain ⟨p, q, s, -, e⟩ := hl.exists_gaussian_joint h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => (Filtration2.jointMeasure_Ici_prod_Ici (F x) (F x') a b).symm.trans (by rw [e, gaussianPair_quadrant])⟩
theorem SchemeValuesConverge.abelianProd : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := exists_expr_of_generated hS
  obtain ⟨w', rfl, hw'⟩ := exists_expr_of_generated hT
  obtain ⟨v, hVSpec⟩ := LatticeExpr.exists_vectorTimesRow.{0} w w'
  have lim := hl.tendsto_dim h𝒰 hW r v
  simp only [hVSpec] at lim
  refine tendsto_nhds_unique (lim.congr fun i => P.prod _ _ ((W i).disjoint_copy_support hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
    ((hl.tendsto_dim h𝒰 hW r w).mul (hl.tendsto_dim h𝒰 hW r w'))
  all_goals exact fun y a hy hyI => ⟨_, a, (W i).map_preserves_admissibility hy, (W i).supported_weighted_copies hyI, rfl⟩

private theorem SchemeValuesConverge.norm_from_zero_eq_of_adapted {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) : norm2 (F x) = norm2 (P.F x) :=
  (r.state_comparison_of_same_subset chainClosure_reachable (hl.transform_limit_bound h𝒰 hW) hx).2.trans (P.rep.state_comparison_of_same_subset chainClosure_reachable P.model hx).2.symm

private theorem SchemeValuesConverge.map_box_of_matching_paths {y x x' : PartitionPath CoordSlot} (hy : y.IsFinitelyAdapted) (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : PartitionPath CoordSlot} (hz : z.IsFinitelyAdapted) => hl.norm_from_zero_eq_of_adapted h𝒰 hW r hz
  have hGramEq3 : ∀ {a b : PartitionPath CoordSlot}, a.IsFinitelyAdapted → b.IsFinitelyAdapted → pairing2 (F a) (F b) = pairing2 (P.F a) (P.F b) := fun ha hb => by
    rw [pairing2, pairing2, n ha, n hb, hl.dist_eq2 h𝒰 hW r ha hb]
  have nb : norm2 (F x ⊞₂ F x') ^ 2 = norm2 (P.F y) ^ 2 := by
    rw [normOf_box_sq, h, normOf_box_sq, n hx, n hx', hGramEq3 hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = norm2 (P.F x') := by rw [dist_comm, dist_self_box]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = norm2 (P.F x) := by rw [box_comm, dist_comm, dist_self_box]
  refine MetricCone.eq_add_of_norm_le ((n hy).trans ((sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 nb).symm).le ?_
  rw [nb, hGramEq3 hy hx, hGramEq3 hy hx', h, pairing2, pairing2, e1, e2]
  linarith
theorem SchemeValuesConverge.add (I I' : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.map_box_of_matching_paths h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd)
theorem SchemeValuesConverge.lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x : PartitionPath CoordSlot) (hx : x.AdaptedTo I) :
    F (x.lift ϱ I) = (ϱ • F (PartitionPath.F (agreeOn I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | hGammaLe10
  · rw [NNReal.coe_zero, hx.lift_zero, MetricCone.zero_smul2, zero_box]
  have hT : (PartitionPath.F (agreeOn I)).IsFinitelyAdapted := ⟨I, PartitionPath.supported_F le_rfl⟩
  have e := P.lift ϱ I x hx
  rw [← P.rep.scale_eq_smul chainClosure_reachable P.model hT hGammaLe10] at e
  rw [← r.scale_eq_smul chainClosure_reachable (hl.transform_limit_bound h𝒰 hW) hT hGammaLe10]
  exact hl.map_box_of_matching_paths h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (chainClosure_reachable.scale hT (by positivity)) ⟨I, hx⟩ e
theorem SchemeValuesConverge.dist_lift (ϱ : ℝ≥0) (I : Finset CoordSlot) (x x' : PartitionPath CoordSlot) (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  rw [hl.dist_eq2 h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.dist_eq2 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩,
    P.dist_lift ϱ I x x' hx hx']
end LimitConstruction

end AuxiliaryTheory
