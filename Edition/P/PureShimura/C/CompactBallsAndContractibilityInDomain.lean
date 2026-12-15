/- Reading edition
Uses continuity of the trace pairing and geodesic parametrization to show sublevel balls
in the domain are compact and star-shaped, hence contractible, and that rational orbits
are dense.
-/

import P.PureShimura.T.TracePairingAlongGeodesics
import P.PureShimura.S.SpecialPointDensityCriterion
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ContractibleTraceBalls
open Matrix Filter Topology PureShimura2.L NormedSpace
variable {D : Datum2} {x y : Vec2 D.n ℝ} {r : ℝ}
theorem continuous_upperTail (x : Vec2 D.n ℝ) : Continuous (upperTail D.L x) := (N.MatrixExponential.exp_properties.2 D).1.matrix_mulVec continuous_const
theorem continuous_quadraticForm : Continuous (twistMatrix (R := ℝ) D.L) := continuous_const.add (((N.MatrixExponential.continuous_ad D).pow 2).const_smul (2 : ℝ))
theorem continuous_pairing (x : Vec2 D.n ℝ) : Continuous (traceForm6 D.L x) := (continuous_const.mul continuous_quadraticForm).matrix_trace
theorem arithmetic_of_mem {g : SquareMatrix D.n ℚ} (m : g ∈ hOneLe11 D) : padicGL D g := by
  have k : ∀ {g : SquareMatrix D.n ℚ}, g.rank = D.n ↔ IsUnit g := fun {g} => ⟨fun e => mulVec_surjective_iff_isUnit.1
    (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit g u).trans (Fintype.card_fin _)⟩
  induction m using Submonoid.closure_induction with
  | mem g m => exact m.elim fun _ m => m.elim fun _ m => m.1
  | one => exact ⟨⟨k.2 isUnit_one, rfl, fun x => by rw [one_mulVec, one_mul, mul_one], fun y hy =>
      ((congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)).symm ▸ hy⟩, fun x _ => one_mulVec x⟩
  | mul a b _ _ p q => exact ⟨⟨k.2 ((k.1 p.1.1).mul (k.1 q.1.1)), rfl, harm.mul p.1.2.2.1 q.1.2.2.1, fun y hy =>
      ((congrArg (· *ᵥ y) (ratMatrixToReal_mul a b)).trans (mulVec_mulVec y _ _).symm).symm ▸ p.1.2.2.2 _ (q.1.2.2.2 y hy)⟩,
      fun x h => by rw [← mulVec_mulVec, q.2 x h, p.2 x h]⟩
def DerivationKernelCondition : Prop := ∀ (D : Datum2) y, D.IsSpecialPoint y → exp (ad D.L ℝ (Real.pi • y)) ∈ closure (realMatrix '' {a | padicGL D a})
theorem derivation_kernel_of_local_constancy (e : SpecialPointsAlgebraicAndDense) : DerivationKernelCondition := fun D y m => (e D y m).2.elim fun _ k =>
  closure_mono (Set.image_mono fun _ i => arithmetic_of_mem (k.1 i)) (k.2.2.2.1 _)
variable (h : x ∈ D.X)
include h
theorem involution_mem_closure_rational (sp : DerivationKernelCondition) : twistMatrix D.L x ∈ closure (realMatrix '' {a | padicGL D a}) := closure_closure.le (map_mem_closure continuous_quadraticForm
  ((special_points_countable_dense cayley_param_bijection lie_domain_chart_structure D).2.2 ⊤ x ⟨h, fun _ _ _ _ => trivial, mem_realSpan_top⟩) fun y m =>
    mulVec_injective (funext (exp_pi_ad_mulVec_eq_involution (mem_periods_of_mem_domain m.2.1))) ▸ sp D y m.2)
theorem mem_ball_iff2 : y ∈ shiftedVertexProduct D x r ↔ y ∈ D.X ∧ traceForm6 D.L x y < r := by
  rw [traceForm6, ← nonsing_inv_mul_cancel_left _ (twistMatrix D.L x * twistMatrix D.L y) (hodgeMetric_posDef2 (mem_periods_of_mem_domain h)).det_pos.ne'.isUnit, extend_mul_twist (mem_periods_of_mem_domain h)]
  rfl
theorem right_base_of_compatible_forms (hy : y ∈ D.X) : ∃ Y, weightAt D.L x Y ∧ y = upperTail D.L x Y := by
  obtain ⟨b, q, rfl⟩ := (hermitianDomain_complexModel_eq_image (mem_periods_of_mem_domain h)).1.le (component_eq_domain h ▸ hy)
  exact (cayley_eq_exp_ad (mem_periods_of_mem_domain h) q).imp fun _ k => ⟨k.1, k.2.1⟩
theorem isCompact_tangent_sublevel (r : ℝ) : IsCompact {Y | weightAt D.L x Y ∧ traceForm6 D.L x (upperTail D.L x Y) ≤ r} :=
  hCompact2 (hodgeMetric_posDef2 (mem_periods_of_mem_domain h)) (r - D.n) ((isClosed_eq (by fun_prop) continuous_neg).inter
    (isClosed_le ((continuous_pairing x).comp (continuous_upperTail x)) continuous_const)) fun _ m => le_sub_iff_add_le'.2 ((low (mem_periods_of_mem_domain h) m.1).trans m.2)
theorem isCompact_sublevel (r : ℝ) : IsCompact {y ∈ D.X | traceForm6 D.L x y ≤ r} := by
  convert (isCompact_tangent_sublevel h r).image (continuous_upperTail x) using 1
  refine Set.ext fun y => ⟨fun m => ?_, ?_⟩
  · obtain ⟨Y, p, rfl⟩ := right_base_of_compatible_forms h m.1
    exact ⟨Y, ⟨p, m.2⟩, rfl⟩
  · rintro ⟨Y, m, rfl⟩
    exact ⟨exp_ad_mem_hermitianDomain Y h, m.2⟩
theorem localPairing {S : Set (Vec2 D.n ℝ)} (a : S ⊆ D.X) (b : x ∈ S)
    (c : ∀ Y, weightAt D.L x Y → upperTail D.L x Y ∈ S → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → upperTail D.L x (t • Y) ∈ S) : ContractibleSpace S := by
  have h0 := mem_periods_of_mem_domain h
  have c1 : Continuous fun Y : D.pp x => upperTail D.L x Y := (continuous_upperTail x).comp continuous_subtype_val
  have e : IsClosedEmbedding fun Y : D.pp x => upperTail D.L x Y := .of_continuous_injective_isClosedMap c1
    (fun Y Y' e => Subtype.ext (inj h0 ((mem_pp_iff_anti_fixed h0).1 Y.2) ((mem_pp_iff_anti_fixed h0).1 Y'.2) e))
    (isProperMap_iff_isCompact_preimage.2 ⟨c1, fun K hK => by
      obtain ⟨r, hr⟩ := (hK.image (continuous_pairing x)).bddAbove
      exact ((D.pp x).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_tangent_sublevel h r)).of_isClosed_subset (hK.isClosed.preimage c1) fun Y m => ⟨(mem_pp_iff_anti_fixed h0).1 Y.2, hr ⟨_, m, rfl⟩⟩⟩).isClosedMap
  have := (starConvex_zero_iff.2 fun Y m t t0 t1 => c _ ((mem_pp_iff_anti_fixed h0).1 Y.2) m t t0 t1 :
    StarConvex ℝ 0 ((fun Y : D.pp x => upperTail D.L x Y) ⁻¹' S)).contractibleSpace ⟨0, show upperTail D.L x 0 ∈ S from upperTail_zero.symm ▸ b⟩
  exact (e.isEmbedding.homeomorphOfSubsetRange fun y m => (right_base_of_compatible_forms h (a m)).elim fun Y k =>
    ⟨⟨Y, (mem_pp_iff_anti_fixed h0).2 k.1⟩, k.2.symm⟩).symm.contractibleSpace
theorem den (sp : DerivationKernelCondition) (hy : y ∈ D.X) : y ∈ closure ((fun a => realMatrix a *ᵥ x) '' {a | padicGL D a}) := by
  obtain ⟨Y, p, rfl⟩ := right_base_of_compatible_forms h hy
  have q := (weightAt_smul p 2⁻¹).ex (mem_periods_of_mem_domain h)
  have := map_mem_closure (f := (· *ᵥ x)) (t := (fun a => realMatrix a *ᵥ x) '' {a | padicGL D a}) (by fun_prop)
    (involution_mem_closure_rational (exp_ad_mem_hermitianDomain ((2⁻¹ : ℝ) • Y) h) sp) (by
      rintro _ ⟨a, m, rfl⟩
      exact ⟨a, m, rfl⟩)
  beta_reduce at this
  rwa [q.1.twistMatrix (exp_mul_exp_neg2 _), mul_assoc, ← q.2.1, ← mul_assoc, ← mulVec_mulVec, involution_mulVec_self,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_add, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num,
    one_smul] at this
theorem contractibleSpace_ball (l : D.n < r) : ContractibleSpace (shiftedVertexProduct D x r) :=
  have k := (pairing_self_eq_dim (mem_periods_of_mem_domain h)).trans_lt l
  localPairing h (fun _ m => m.1) ((mem_ball_iff2 h).2 ⟨h, k⟩) fun _ p m _ t0 t1 =>
    (mem_ball_iff2 h).2 ⟨exp_ad_mem_hermitianDomain _ h, conv (mem_periods_of_mem_domain h) p (mem_periods_of_mem_domain h) k ((mem_ball_iff2 h).1 m).2 t0 t1⟩
omit h
theorem forall_mem_countable (sp : DerivationKernelCondition) : TraceBallsContractibleAndCovering := fun D c h => by
  have h0 := mem_periods_of_mem_domain h
  refine ⟨fun r l => contractibleSpace_ball h (by exact_mod_cast l),
    localPairing h le_rfl h fun Y _ _ _ _ _ => exp_ad_mem_hermitianDomain _ h, fun c' h' r => isPreconnected_of_forall_pair fun x m y m' => ?_,
    fun U hU => ?_⟩
  · obtain ⟨Y, p, rfl⟩ := right_base_of_compatible_forms m.1.1 m'.1.1
    have k : ∀ {c}, c ∈ D.X → x ∈ shiftedVertexProduct D c r → upperTail D.L x Y ∈ shiftedVertexProduct D c r → ∀ t ∈ Set.Icc (0 : ℝ) 1, upperTail D.L x (t • Y) ∈ shiftedVertexProduct D c r :=
      fun h a b t i => (mem_ball_iff2 h).2 ⟨exp_ad_mem_hermitianDomain _ a.1, conv (mem_periods_of_mem_domain a.1) p (mem_periods_of_mem_domain h) ((mem_ball_iff2 h).1 a).2 ((mem_ball_iff2 h).1 b).2 i.1 i.2⟩
    exact ⟨(fun t : ℝ => upperTail D.L x (t • Y)) '' Set.Icc 0 1, Set.image_subset_iff.2 fun t i => ⟨k h m.1 m'.1 t i, k h' m.2 m'.2 t i⟩,
      ⟨0, Set.left_mem_Icc.2 zero_le_one, (congrArg _ (zero_smul _ _)).trans upperTail_zero⟩,
      ⟨1, Set.right_mem_Icc.2 zero_le_one, congrArg _ (one_smul _ _)⟩,
      isPreconnected_Icc.image _ ((continuous_upperTail x).comp (by fun_prop)).continuousOn⟩
  obtain ⟨r₀, hDimLtOuter, sub⟩ : ∃ r₀ : ℝ, D.n < r₀ ∧ shiftedVertexProduct D c r₀ ⊆ U := by
    obtain ⟨V, o, m, sub⟩ := mem_nhdsWithin.1 hU
    obtain ⟨r, l, k⟩ := ((isCompact_sublevel h (D.n + 1)).diff o).exists_forall_le' (continuous_pairing c).continuousOn (a := D.n) fun y i => by
      obtain ⟨Y, p, rfl⟩ := right_base_of_compatible_forms h i.1.1
      exact (lt_add_of_pos_right _ ((hodgeMetric_posDef2 h0).dotProduct_mulVec_pos fun e => i.2 (by rwa [e, upperTail_zero]))).trans_le (low h0 p)
    refine ⟨min r (D.n + 1), lt_min l (lt_add_one _), fun y i => sub ⟨by_contra fun j => ?_, i.1⟩⟩
    have := lt_min_iff.1 ((mem_ball_iff2 h).1 i).2
    exact this.1.not_ge (k y ⟨⟨i.1, this.2.le⟩, j⟩)
  obtain ⟨r₁, l1, hInnerLtOuter⟩ := exists_between hDimLtOuter
  obtain ⟨l, hSqMulDimLt, hOneLtL⟩ : ∃ l : ℝ, l ^ 2 * D.n < r₁ ∧ 1 < l :=
    ((((by fun_prop : Continuous fun l : ℝ => l ^ 2 * D.n).tendsto' 1 D.n (by simp)).eventually_lt_const l1).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Set.Ioi 1))).exists
  have hContinuousForm : Continuous (extendModuli D.L) := (continuous_const.mul continuous_quadraticForm).neg
  have k : ∀ x ∈ {y ∈ D.X | traceForm6 D.L c y ≤ r₁}, ∃ a, (padicGL D a ∧ realMatrix a *ᵥ c ∈ shiftedVertexProduct D c r₀) ∧
      ∀ᶠ z in 𝓝 x, z ∈ D.X → (l • extendModuli D.L z - extendModuli D.L (realMatrix a *ᵥ c)).PosDef := fun x m => by
    have he : ∀ {z w}, z ∈ D.X → w ∈ D.X → (l • extendModuli D.L z - extendModuli D.L w).IsHermitian := fun a b =>
      ((hodgeMetric_posDef2 (mem_periods_of_mem_domain a)).smul (zero_lt_one.trans hOneLtL)).1.sub (hodgeMetric_posDef2 (mem_periods_of_mem_domain b)).1
    obtain ⟨_, ⟨a, q, rfl⟩, a1, a2⟩ := ((mem_closure_iff_frequently.1 (den h sp m.1)).and_eventually
      ((((continuous_pairing c).tendsto x).eventually_lt_const (m.2.trans_lt hInnerLtOuter)).and (eventually_posDef_of_continuous (M := fun w => l • extendModuli D.L x - extendModuli D.L w)
        (continuous_const.sub hContinuousForm) (by
          convert (hodgeMetric_posDef2 (mem_periods_of_mem_domain m.1)).smul (sub_pos.2 hOneLtL) using 1
          rw [sub_smul, one_smul])))).exists
    have a3 := q.1.2.2.2 c h
    exact ⟨a, ⟨q, (mem_ball_iff2 h).2 ⟨a3, a1⟩⟩, (eventually_posDef_of_continuous (M := fun z => l • extendModuli D.L z - extendModuli D.L (realMatrix a *ᵥ c))
      ((hContinuousForm.const_smul l).sub continuous_const) (a2 (he m.1 a3))).mono fun z i j => i (he j a3)⟩
  choose! a a1 a2 using k
  obtain ⟨t, t1, t2⟩ := (isCompact_sublevel h r₁).elim_nhds_subcover _ a2
  refine ⟨r₀, l, hDimLtOuter, hOneLtL, sub, insert 1 (a '' t), (t.finite_toSet.image _).insert _, Set.mem_insert _ _, ?_, fun r hr y m => ?_⟩
  · rintro _ (rfl | ⟨x, m, rfl⟩)
    exacts [⟨arithmetic_of_mem (one_mem _), by rw [realMatrix_one, one_mulVec]; exact (mem_ball_iff2 h).2 ⟨h, (pairing_self_eq_dim h0).trans_lt hDimLtOuter⟩⟩, a1 x (t1 x m)]
  obtain ⟨hy, m⟩ := (mem_ball_iff2 h).1 m
  rcases lt_or_ge (traceForm6 D.L c y) r with i | i
  · exact Set.mem_biUnion (Set.mem_insert _ _) ⟨y, (mem_ball_iff2 h).2 ⟨hy, i⟩, by rw [realMatrix_one, one_mulVec]⟩
  obtain ⟨z, hz, hCZEq, hScaledZYLe⟩ : ∃ z ∈ D.X, traceForm6 D.L c z = r₁ ∧ r₁ * traceForm6 D.L z y ≤ D.n * traceForm6 D.L c y := by
    obtain ⟨Y, p, rfl⟩ := right_base_of_compatible_forms h hy
    obtain ⟨s, j, e⟩ := intermediate_value_Icc zero_le_one (f := fun s : ℝ => traceForm6 D.L c (upperTail D.L c (s • Y)))
      ((continuous_pairing c).comp ((continuous_upperTail c).comp (by fun_prop))).continuousOn (show r₁ ∈ _ by
        simp only [zero_smul, one_smul, upperTail_zero, pairing_self_eq_dim h0]
        exact ⟨l1.le, by linarith⟩)
    exact ⟨_, exp_ad_mem_hermitianDomain _ h, e, e ▸ pairing_mul_le_along_segment h0 p j.1 j.2⟩
  obtain ⟨x, j, e⟩ := Set.mem_iUnion₂.1 (t2 ⟨hz, hCZEq.le⟩)
  have q := (a1 x (t1 x j)).1.1
  obtain ⟨w, hw, rfl⟩ := (basis_change_bijective_surjective q).2 hy
  refine Set.mem_biUnion (Set.mem_insert_of_mem _ ⟨x, j, rfl⟩) ⟨w, (mem_ball_iff2 h).2 ⟨hw, ?_⟩, rfl⟩
  obtain ⟨g, u⟩ := (mulVec_injective_iff_isUnit.1 (basis_change_bijective_surjective q).1.1).exists_right_inv
  have h1 := trace_mul_neg (hodgeMetric_posDef2 (mem_periods_of_mem_domain hy)) (T := l • (twistMatrix D.L (realMatrix (a x) *ᵥ w) * twistMatrix D.L z) -
    twistMatrix D.L (realMatrix (a x) *ᵥ w) * twistMatrix D.L (realMatrix (a x) *ᵥ c)) (by
      rw [mul_sub, mul_smul_comm, extend_mul_twist (mem_periods_of_mem_domain hy), extend_mul_twist (mem_periods_of_mem_domain hy)]
      exact (e hz).posSemidef)
  have h2 : (twistMatrix D.L (realMatrix (a x) *ᵥ w) * twistMatrix D.L (realMatrix (a x) *ᵥ c)).trace = traceForm6 D.L c w := by
    rw [harm.twistMatrix (realMatrix_mul_ad_eq_ad_mul q.2.2) u, harm.twistMatrix (realMatrix_mul_ad_eq_ad_mul q.2.2) u, mul_assoc, ← mul_assoc g, ← mul_assoc g, mul_eq_one_comm.1 u,
      one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, trace_mul_comm, traceForm6]
  rw [trace_sub, trace_smul, h2, trace_mul_comm, smul_eq_mul, ← traceForm6, sub_nonneg] at h1
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have hLNonneg := zero_le_one.trans hOneLtL.le
  refine lt_of_mul_lt_mul_left (a := r₁) ?_ (n0.trans l1.le)
  linarith [mul_le_mul_of_nonneg_left h1 (n0.trans l1.le), mul_le_mul_of_nonneg_left hScaledZYLe hLNonneg,
    mul_le_mul_of_nonneg_left m.le (mul_nonneg hLNonneg n0), mul_lt_mul_of_pos_right hSqMulDimLt (n0.trans_lt (hDimLtOuter.trans_le hr))]
end PureShimura2.scaleFactor5.ContractibleTraceBalls
