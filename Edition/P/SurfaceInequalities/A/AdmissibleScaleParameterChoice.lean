/- Reading edition
Chooses parameters n0, n1 ≥ 2 with n1 odd satisfying a scale condition, then combines
local drop, recursion and entropy estimates to prove an independent-vector norm product
bound.
-/

import P.SurfaceInequalities.F.FinalFrameExistenceAssembly
import P.SurfaceInequalities.L.LeadingSpaceAndSpreadThreshold
import P.SurfaceInequalities.D.DeltaThresholdCharacterization
import P.SurfaceInequalities.S.SmallQuotientClosureProperties
import P.SurfaceInequalities.G.GeometricPointFromEstimates
import P.SurfaceInequalities.G.GlobalVolumeInequalityAssembly
import P.SurfaceInequalities.U.UniformParameterBoundFinish

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem exists_admissible_scale_parameters2 (hN : WeightedLocalDropBound) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, LocalSpreadGain g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, hSProp, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.nu_le_dim κ.m_pos2
    κ.alpha_nonneg2 κ.alpha_le_one hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, hSProp, h4.trans ?_⟩
  rw [SpreadIndex.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem relative_frame_of_weighted_local_drop (hN : WeightedLocalDropBound) (hL : FiniteIntermediateField) (hS : UniformArithmeticFrameExistence) (hF : UniformParameterBound) : ExistsUniformFrameBound := by
  intro g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := exists_admissible_scale_parameters2 hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have hUniform := fun (J m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun J m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (hUniform J m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C hCHyp
  obtain ⟨L, X, s, b, e, hX, hS2⟩ := hSt F K C hCHyp
  have hVanishing : IsEvaluationBound X s 1 ((N + 1) ^ 2) := (vanishing_weights_of_index_le hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch hVanishing).1 hCHyp hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch hVanishing).2 f hf
  refine ⟨X, s, b, e, V, hS2, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T hT => (hV.2 E T hT).2.ge⟩, ?_⟩
  intro J m hm r n' p u hu ε hε
  have key := Classical.choose_spec (hUniform J m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV hS2.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

theorem done (k : GaloisBasis) (n : DimensionFormula2) (v : Val.BoxEstimates) (p : TangentFrame.PlaceProperties) (t : HasDefinableGraph.BoxEstimates) (s : HasBoundedFibers.BoxEstimates)
    (l : WeightedLocalEstimates) (f : GlobalBoundOfLocalDrop) : ExistsUniformFrameBound :=
  have re := consequence_of_power_relation k.saturated_of_lift_base v.exists_order_set_card_eq_finrank
  have hInitBound := point_bounds_of_integral_inputs k.saturated_of_lift_base v.init3 re (weighted_norm_lower_bound_holds k.saturated_of_lift_base v re) (valued_estimate_of_regular k.saturated_of_lift_base v v.growth6 (coeff_valuation_estimate_holds v.poly) re)
  have en := exists_finite_coeff_parametrisation k.saturated_of_lift_base v.exists_order_set_card_eq_finrank
  have no := matched_generated_of_point_bounds t.augmentedJacobian4 hInitBound
  have ce := delta_threshold_characterization_holds l.1 t hInitBound (leading_space_description_holds k.saturated_of_lift_base t re)
  have hSatBound := spread_threshold_characterization_holds k.saturated_of_lift_base re
  have hHeightBound := offdiag_height_bound_of_box_estimates t (log_ratio_definability_holds t)
  have ta := tangent_span_of_jet_index t.augmentedJacobian4
  have hInitStep := product_formula_axioms_holds v.init3 p
  have hGaussVal := branch_estimate_of_jet_index k.saturated_of_lift_base v.exists_order_set_card_eq_finrank t.augmentedJacobian4
  have hAvoided := linear_conditions_avoided_triples t.augmentedJacobian4 (second_input_of_power_relation k.saturated_of_lift_base v.exists_order_set_card_eq_finrank re) (germ_uniqueness_generic_roots k.saturated_of_lift_base v v.growth6 re)
  have hFinal := eventually_normalized_frame_data s
  relative_frame_of_weighted_local_drop l.2.2.2 (exists_finite_level t s en hHeightBound hGaussVal)
    (archimedean_from_scales p t s (small_vector_dimension_reduction s (exists_admissible_frame_of_generators k.saturated_of_lift_base k.compat11) hAvoided) hFinal (independent_sections_of_frame_transfer s hAvoided hFinal) (main_theorem5 t s hInitBound en hHeightBound hFinal))
    (finish p s ta (specialization_preserves_wellformed s) (global_height_lower_bound k.degreeSub t s hInitStep (weights_have_small_quotient t (log_ratio_definability_holds t) hHeightBound) ta
      (first_moment_nonneg_of_local_bounds k n l.1 l.2.2.1 f ce hSatBound ta (row_schedule_of_counting k.saturated_of_lift_base) (volume_axioms_of_box_and_points k.degreeSub l.2.1 t hInitBound)) (specialization_preserves_wellformed s)) (height_tuple_le_card_mul p hInitStep)
      (auxiliary_bound_of_branch_estimates t.augmentedJacobian4 hInitBound no ce hSatBound hInitStep hGaussVal) (upper_base_change_input_holds k.saturated_of_lift_base s hAvoided) (exists_auxiliary_frame_data s en no) (maps_integer_steps_holds l.1 s hInitBound en no))

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9
