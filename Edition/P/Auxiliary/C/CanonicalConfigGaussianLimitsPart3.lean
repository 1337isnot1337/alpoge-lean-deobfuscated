/- Reading edition
Shows canonical configurations are eventually nonempty with nonzero weights and vanishing
scaled radius, and computes their scaled pair expectations and values as Gaussian limits
along the hyperfilter.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimitsPart2
public import P.Auxiliary.S.SelectiveStackLimitBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem eventually_nonempty_balanced_words (I : Finset BinaryIndex) : ∀ᶠ j in (hyperUltrafilter : Filter ℕ), Nonempty (CMFieldProperties2 I j) :=
  Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono fun _ => CMFieldProperties2.nonempty_of_card_le2)

theorem exists_canonical_config_T_ne_zero [Nonempty (CMFieldProperties2 I j)] (x : PartitionPath BinaryIndex) : ∃ ω, (canonicalConfig I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (CMFieldProperties2 I j)›
  exact ⟨ω, fun h => by
    simpa [canonicalConfig, breakpointConfig] using congrFun h fun t => Option.rec ω (fun e => CMFieldProperties2.component2 (x e) ω) t⟩

theorem tendsto_scaled_canonical_radius_zero (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((canonicalConfig I j x).scale_transfer_props a).radius2) atTop (𝓝 0) := by
  simp_rw [Compatibility.radius_scale _ ha]
  simpa using (tendsto_radius_bound_zero I x).const_mul a

theorem tendsto_scaled_pair_ex_gaussian (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hWitness : GaussianMomentLimits F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (pair2 s (Compatibility.basis2 _) ((canonicalConfig I j x).scale_transfer_props (s * a))).ex F s) hyperUltrafilter
      (𝓝 (Real.exp (a ^ 2 * quantileNorm I x ^ 2 / 2))) := by
  refine (hWitness.one a ha).congr fun j => ?_
  have h := WeightedTensor.ex_scale F (G := 1) hF (pair2 1 (Compatibility.basis2 _) ((canonicalConfig I j x).scale_transfer_props a)) hs
  rw [← pair_scale_eq_scale_pair, scale_base_eq_base, scale_scale, mul_one] at h; rw [h]
  exact le_antisymm (WeightedTensor.Reaches.ex_le F (pair_mono (.refl2 _) (approx_scaled_path_eqv hx ha).1) one_pos)
    (WeightedTensor.Reaches.ex_le F (pair_mono (.refl2 _) (approx_scaled_path_eqv hx ha).2) one_pos)

theorem tendsto_scaled_pair_value_gaussian (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hWitness : GaussianMomentLimits F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (pair2 s (Compatibility.basis2 _) ((canonicalConfig I j x).scale_transfer_props (s * a))).eval3 F) hyperUltrafilter
      (𝓝 (s * (a ^ 2 * quantileNorm I x ^ 2 / 2))) := by
  have h := tendsto_scaled_pair_ex_gaussian hF hx hWitness hs ha
  rw [← Real.log_exp (a ^ 2 * quantileNorm I x ^ 2 / 2)]
  refine ((h.log (Real.exp_pos _).ne').const_mul s).congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
  simp only [WeightedTensor.ex] at hj ⊢
  split_ifs at hj ⊢ <;> [exact absurd hj (lt_irrefl 0); (rw [Real.log_exp]; field_simp)]

theorem tendsto_bool_shift_ex_gaussian (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hWitness : GaussianMomentLimits F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (β : ℝ) :
    Tendsto (fun j => (boolShiftSystem s ((canonicalConfig I j x).scale_transfer_props (s * a)) (s * β)).ex F s) hyperUltrafilter
      (𝓝 (gaussianExpMax (a * quantileNorm I x) β 0)) := by
  refine (hWitness.two a ha β).congr fun j => ?_
  have h := ex_matrix_pair_scale F hF hs 1 1 (fun _ : Unit => Compatibility.basis2 (CMFieldProperties2 I j))
    (fun o : Bool => if o then ((canonicalConfig I j x).scale_transfer_props a).up β else Compatibility.basis2 _) fun _ _ => 1
  simp only [apply_ite (Compatibility.scale_transfer_props · s), scale_up_eq_up_scale, scale_scale, scale_base_eq_base, mul_one] at h
  rw [boolShiftSystem, h]
  have e := @approx_scaled_path_eqv I x j hx a ha
  refine le_antisymm (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun _ => .refl2 _) ?_ _) one_pos)
    (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun _ => .refl2 _) ?_ _) one_pos) <;> intro o <;> cases o
  exacts [.refl2 _, e.1.up le_rfl, .refl2 _, e.2.up le_rfl]

end AuxiliaryTheory.PlanarValuation.BoostedLimit
