/- Reading edition
Shows that maps preserving the Gram pairing are isometries fixing zero and commuting with
scaling and box, then constructs such a centered embedding of the ultralimit cone into
filtrations.
-/

module

public import P.Auxiliary.U.UniformBoundsAndDensity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

structure PreservesGram {X Y : Type*} [GramCone X] [MetricSpace Y] [MetricCone Y] (ι : X → Y) : Prop where
  pairing2 : ∀ x z, MetricCone.pairing2 (ι x) (ι z) = pairing2 x z

namespace PreservesGram
variable {X Y : Type*} [GramCone X] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {ι : X → Y}
  (h : PreservesGram ι)
include h

omit [CompleteCATZeroSpace Y] in
theorem norm_sq_eq_weighted_step_sum (x : X) : MetricCone.norm2 (ι x) ^ 2 = GramCone.pairing2 x x := by
  rw [← MetricCone.inner_self, h.pairing2]
omit [CompleteCATZeroSpace Y] in
theorem norm2 (x : X) : MetricCone.norm2 (ι x) = norm2 x := by
  rw [← sq_eq_sq₀ (MetricCone.normOf_nonneg _) dist_nonneg, h.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum]
omit [CompleteCATZeroSpace Y] in
theorem dist_eq3 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.dist_sq_eq_norm_sq_sub_inner, GramCone.dist_sq_eq_integral_shiftOverlap, h.norm_sq_eq_weighted_step_sum,
    h.norm_sq_eq_weighted_step_sum, h.pairing2]
omit [CompleteCATZeroSpace Y] in
theorem topPath : ι 0 = 0 := by
  rw [← MetricCone.normOf_eq_zero, h.norm2]
  exact dist_self _
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_smul, MetricCone.inner_smul_right2]
  simp only [mul_pow, h.norm_sq_eq_weighted_step_sum, h.pairing2, GramCone.inner_smul_smul, GramCone.gram_smul_right]
  ring
theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have hAddNormSq : MetricCone.norm2 (ι x ⊞₂ ι z) ^ 2 = GramCone.pairing2 (x ⊞ z) (x ⊞ z) := by
    rw [MetricCone.normOf_box_sq, h.norm_sq_eq_weighted_step_sum, h.norm_sq_eq_weighted_step_sum, h.pairing2, GramCone.gram_box_self2]
  refine MetricCone.eq_add_of_norm_le ?_ ?_
  · exact (sq_le_sq₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _)).1 (by rw [hAddNormSq, h.norm_sq_eq_weighted_step_sum])
  · rw [hAddNormSq, h.pairing2, h.pairing2]
    linarith [GramCone.gram_add_le_box x x z, GramCone.gram_add_le_box z x z, GramCone.gram_box_self2 x z,
      GramCone.inner_comm (x ⊞ z) x, GramCone.inner_comm (x ⊞ z) z, GramCone.inner_comm z x]
end PreservesGram

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {u : ℕ → ℕ} (P : S.d.ConeLimitData R.U u S.lam)

theorem dist_cls_eq_of_bounded_reps {x z : S.ambientCone} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y' z)
    (sl : S.A.UniformlyBounded S.lam c y) (sl' : S.A.UniformlyBounded S.lam c' y') :
    dist (P.cls y) (P.cls y') = dist x z := by
  refine tendsto_nhds_unique ?_ (h.tendsto_dist_ultraproduct h')
  simpa using P.tendsto_scaled_dist_smul _ y y' 1 (LimitPoint.uniformlyBounded_mono sl (le_max_left c c'))
    (LimitPoint.uniformlyBounded_mono sl' (le_max_right c c'))
theorem exists_centered_gram_embedding : ∃ ι : S.X → Filtration2 P.𝔏, PreservesGram ι ∧ (∀ x, (ι x).center2 = ι x) ∧
    ∀ (x : S.X) c y, S.DegreeCompatible y x.1 → S.A.UniformlyBounded S.lam c y → ι x = P.cls y := by
  set D : Set S.X := ⋃ a, S.boundedStepPoints a
  have ex : ∀ d : D, ∃ c y, S.DegreeCompatible y d.1.1 ∧ S.A.UniformlyBounded S.lam c y := fun d =>
    let ⟨c, y, _, _, hy, _, _, _, sl, _⟩ := exists_common_bounded_reps d.2 d.2; ⟨c, y, hy, sl⟩
  choose c q hq hDegreeSplit2 using ex
  have hu : UniformContinuous fun d : D => P.cls (q d) := (Isometry.of_dist_eq fun d d' : D =>
    dist_cls_eq_of_bounded_reps P (hq d) (hq d') (hDegreeSplit2 d) (hDegreeSplit2 d')).uniformContinuous
  have hi := isUniformInducing_val D
  have hr := S.dense_iUnion_bounded.denseRange_val
  obtain ⟨ι, hc, hι⟩ : ∃ ι : S.X → Filtration2 P.𝔏, Continuous ι ∧ ∀ d : D, ι d = P.cls (q d) :=
    ⟨_, (uniformContinuous_uniformly_extend hi hr hu).continuous, uniformly_extend_of_ind hi hr hu⟩
  have key : ∀ (x : S.X) c y, S.DegreeCompatible y x.1 → S.A.UniformlyBounded S.lam c y → ι x = P.cls y :=
    fun x c y hy sl => (hι ⟨x, mem_iUnion_bounded_of_rep hy sl⟩).trans
      (dist_eq_zero.1 ((dist_cls_eq_of_bounded_reps P (hq _) hy (hDegreeSplit2 _) sl).trans (dist_self _)))
  refine ⟨ι, ⟨fun x z => ?_⟩, fun x => ?_, key⟩
  · refine eq_of_eq_on_bounded_reps_prod (f := fun w : S.X × S.X => MetricCone.pairing2 (ι w.1) (ι w.2)) ?_
      GramCone.continuous_inner2 ?_ x z
    · exact MetricCone.continuous_inner2.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    · intro x z c y y' hy hy' sl sl'
      simp only [key x c y hy sl, key z c y' hy' sl']
      exact tendsto_nhds_unique (P.tendsto_scaled_inner2 c y y' sl sl') (hy.tendsto_scaled_inner hy')
  · have hm : (ι x).mean2 = 0 := by
      refine eq_of_eq_on_bounded_reps (f := fun w => (ι w).mean2) ?_ continuous_const ?_ x
      · exact (MetricCone.continuous_inner2.comp (continuous_const.prodMk hc)).congr fun w =>
          (Filtration2.inner_const_left 1 _).trans (one_mul _)
      · intro x c y hy sl
        simp only [key x c y hy sl]
        exact tendsto_nhds_unique (P.tendsto_scaled_degree c y sl) hy.1.mean.tendsto_div_nhds_zero
    rw [Filtration2.center2, hm, neg_zero, Filtration2.translate_zero]
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
