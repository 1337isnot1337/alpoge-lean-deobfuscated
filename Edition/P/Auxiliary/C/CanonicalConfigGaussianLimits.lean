/- Reading edition
For a ≥ 0 the scaled radii tend to zero. Given positive homogeneity, finite
adaptedness and GaussianMomentLimits, for s > 0 the paired limits are exp(t) and s t
with t = a² quantileNorm² / 2 and the shifted exponential tends to gaussianExpMax.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimits
public import P.Auxiliary.S.StackedSystemExponentialEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem eventually_nonempty_balanced_words (I : Finset BinaryIndex) : ∀ᶠ j in (hyperUltrafilter : Filter ℕ), Nonempty (BalancedWord I j) :=
  ((eventually_ge_atTop #I).mono fun _ => BalancedWord.nonempty_of_card_le2).filter_mono Nat.hyperfilter_le_atTop

theorem exists_canonical_config_T_ne_zero [Nonempty (BalancedWord I j)] (x : PartitionPath BinaryIndex) : ∃ ω, (canonicalConfig I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (BalancedWord I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (canonicalConfig I j x).T ω (Option.rec ω fun e => ω.classWord (x e)) = 0 := congrFun h _
  simp [canonicalConfig, breakpointConfig] at h1

theorem tendsto_scaled_canonical_radius_zero (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((canonicalConfig I j x).scaleGeometryAndWeights a).radius2) atTop (𝓝 0) := by
  simpa only [WeightedTensorFamily.radius_scale _ ha, mul_zero] using (tendsto_radius_bound_zero I x).const_mul a

theorem tendsto_scaled_pair_ex_gaussian (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hWitness : GaussianMomentLimits F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (pair2 s (WeightedTensorFamily.basis2 _) ((canonicalConfig I j x).scaleGeometryAndWeights (s * a))).ex F s) hyperUltrafilter
      (𝓝 (Real.exp (a ^ 2 * quantileNorm I x ^ 2 / 2))) := by
  refine (hWitness.one a ha).congr fun j => ?_
  have h := WeightedTensor.ex_scale F (G := 1) hF (pair2 1 (WeightedTensorFamily.basis2 _) ((canonicalConfig I j x).scaleGeometryAndWeights a)) hs
  rw [← pair_scale_eq_scale_pair, scale_base_eq_base, scale_scale, mul_one] at h
  rw [h]
  exact le_antisymm (WeightedTensor.Reaches.ex_le F (pair_mono (WeightedTensorFamily.Reaches.refl2 _) (approx_scaled_path_eqv hx ha).1) one_pos)
    (WeightedTensor.Reaches.ex_le F (pair_mono (WeightedTensorFamily.Reaches.refl2 _) (approx_scaled_path_eqv hx ha).2) one_pos)

theorem tendsto_scaled_pair_value_gaussian (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hWitness : GaussianMomentLimits F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (pair2 s (WeightedTensorFamily.basis2 _) ((canonicalConfig I j x).scaleGeometryAndWeights (s * a))).eval3 F) hyperUltrafilter
      (𝓝 (s * (a ^ 2 * quantileNorm I x ^ 2 / 2))) := by
  have h := ((tendsto_scaled_pair_ex_gaussian hF hx hWitness hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((eventually_nonempty_balanced_words I).mono fun j hj => ?_)
  beta_reduce
  rw [ex_eq_exp_value F (pair_base_T_ne_zero s (by exact exists_canonical_config_T_ne_zero x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem tendsto_bool_shift_ex_gaussian (hF : F.PositivelyHomogeneous) (hx : x.IsFinitelyAdapted) (hWitness : GaussianMomentLimits F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (boolShiftSystem s ((canonicalConfig I j x).scaleGeometryAndWeights (s * a)) (s * β)).ex F s) hyperUltrafilter
      (𝓝 (gaussianExpMax (a * quantileNorm I x) β 0)) := by
  refine (hWitness.two a ha β).congr fun j => ?_
  have h := ex_matrix_pair_scale F hF hs 1 1 (fun _ : Unit => WeightedTensorFamily.basis2 _)
    (fun o : Bool => if o then ((canonicalConfig I j x).scaleGeometryAndWeights a).up β else WeightedTensorFamily.basis2 _) fun _ _ => 1
  simp only [apply_ite (WeightedTensorFamily.scaleGeometryAndWeights · s), scale_base_eq_base, scale_up_eq_up_scale, scale_scale, mul_one] at h
  rw [boolShiftSystem, h]
  refine le_antisymm (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun _ => WeightedTensorFamily.Reaches.refl2 _) (fun o => ?_) _) one_pos)
    (WeightedTensor.Reaches.ex_le F (matrix_pair_mono (fun _ => WeightedTensorFamily.Reaches.refl2 _) (fun o => ?_) _) one_pos)
  · cases o
    · exact WeightedTensorFamily.Reaches.refl2 _
    · exact (approx_scaled_path_eqv hx ha).1.up le_rfl
  · cases o
    · exact WeightedTensorFamily.Reaches.refl2 _
    · exact (approx_scaled_path_eqv hx ha).2.up le_rfl

end AuxiliaryTheory.PlanarValuation.BoostedLimit
