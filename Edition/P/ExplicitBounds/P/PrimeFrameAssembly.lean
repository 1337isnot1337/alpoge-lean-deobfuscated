/- Reading edition
Matches combined weights at active coordinates to bound the displacement of lifted points
under top-shear renamings and assembles a prime frame package avoiding a given integer
divisor.
-/

import P.ExplicitBounds.C.ChainRealizationAndGoodPrime
import P.ExplicitBounds.U.UnitSublatticeTopCondition
import P.ExplicitBounds.U.UnitSublatticeScaleAndSmallShifts
import P.ExplicitBounds.L.LiftedPointWeightCompatibility
import P.Auxiliary.P.PrimeWeightedValuationPairingEstimates

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem embed_false_disjoint_pair (hs : DepthWeightBounds K dep τ) :
    separatedShearIndices (fun β : SignedDigitExpansion dep => endpointIndex K dep τ (β, false))
      fun β => (.inr (β, true) : ExtendedFrameIndex K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (embed_injective hs e),
    fun β β' => chainIndex_ne_inr_true (K := K) β β' (chainLength2 K τ (G.SignedDigitExpansion.slot β))⟩

omit [DecidableEq ι] in
private theorem combinedWeight_embed_eq_inr_true (hs : DepthWeightBounds K dep τ) (ω : ι → ℝ≥0) (β : SignedDigitExpansion dep)
    (hω : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)) :
    (fun j => (baseWeight2 K dep τ + extendedMatchedWeight K dep τ ω) (endpointIndex K dep τ (β, false), j)) =
      fun j => (baseWeight2 K dep τ + extendedMatchedWeight K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, chainWeight_embed_false hs, (extTargetWeight_embed_and_outside ω).1]
  simp [baseWeight2, extendedMatchedWeight, matchedEndpointWeight, hω]

namespace PrimeStepConditions
variable {R : ChainFrame K dep τ} {q : Nat.Primes} {m : ℕ}

theorem log_prime_mul_dist_action_point_le (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (hg : PrimeStepConditions R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : finiteRenamingGroup) (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : FamilyDisagreementBound (renameFamily g R.Z) (transformFrame (endpointShear K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.weightedPoint q m ω) (R.weightedPoint q m ω) ≤
      K.levelLambdaDivPow 10 * K.J := by
  have hScaleBound := h.one_le_scaled_lambda (i := 60) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.hundred_mul_q_pow_le_nat (i := 0) (j := j + 1) j.succ_pos
  have hw := R.initial2.boxSum h (R.extend4 ω) (le_trans (by norm_num) (hQ 59))
  have hSmulEstimate := (hw.smul h g R.hCoordFamily.1).change_frame (i := 99) h hoff
  have hBundleFirst := (ScaleParameters.approxFiltration_multiShear_iff _ _ _ _ _ _ _
    (embed_false_disjoint_pair hs) fun β => ?_).1 hSmulEstimate
  · have hCoordinateEstimate := (ScaleParameters.frame_conditions_of_size_bounds h (Z' := R.Z) g R.hCoordFamily (fun x => (scaleAt_mem_sizes_and_ge_base h x).2)
      (card_indexTypes_le_pow h hs).1).2.1
    have hd := hBundleFirst.distance_gram_and_norm_bounds h hCoordinateEstimate hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.levelLambdaDivPow 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have hActionDistBound : dist (g • R.weightedPoint q m ω) (R.weightedPoint q m ω) ≤ m * (7 * K.levelLambdaDivPow 60) := by
      unfold ChainFrame.weightedPoint
      rw [← (A.placeData_actOn q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 ImportedChain.o).1]
      refine ((A.pl q).center_dist_le _ _).trans ?_
      rw [EquivariantModel.actOn_smul, ← EquivariantModel.smul_eq_actOn, MetricCone.dist_smul_smul, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.chainSpacing := hg.hi.trans (sub_le_self _ h.nested_growth_le_nine_iterates.1)
    have hScaleComparison := h.hundred_mul_scaled_lambda_le (i := 10) (j := 73) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.weightedPoint q m ω) (R.weightedPoint q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.levelLambdaDivPow 60) := by
          nlinarith [mul_le_mul_of_nonneg_left hActionDistBound hLogQNonneg]
      _ ≤ K.chainSpacing * (7 * K.levelLambdaDivPow 60) := by gcongr
      _ = 7 * (K.levelLambdaDivPow 73 * K.J) := by rw [mul_left_comm, K.chain_spacing_mul_scaled_lambda]
      _ ≤ K.levelLambdaDivPow 10 * K.J := by nlinarith [h.j_pos, h.scaled_lambda_pos 73]
  · by_cases hω : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)
    · exact .inr fun l => (congrArg (level2 · l) (combinedWeight_embed_eq_inr_true hs ω β hω)).le
    · exact .inl (hz _ hω)

end PrimeStepConditions

theorem ScaleParameters.ScaleHypotheses2.exists_primeFrame_for_weights (h : K.ScaleHypotheses2) (hs : DepthWeightBounds K dep τ)
    (nonneg_of_cut_nonneg_min_transitive : List (ι → ℝ≥0)) (M : ℤ) (hMPos2 : nonneg_of_cut_nonneg_min_transitive.length ≤ K.Q) (hM : M ≠ 0)
    (hSizeBound : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : PrimeFrame K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ nonneg_of_cut_nonneg_min_transitive, (∀ l, ω l = τ l ∨ ω l = 0) → a.hasStableSupportingPoint ω := by
  have hu := h.numerical_bounds
  obtain ⟨R⟩ := h.nonempty_chainRealization hs
  obtain ⟨q, m, hg, hdvd, hActionEstimate⟩ := h.exists_good_prime_and_mult hs R nonneg_of_cut_nonneg_min_transitive M hMPos2 hM hSizeBound
  obtain ⟨action, move, hFrame, hoff⟩ := hg.chain_length_bounds_and_exists_renaming hu hs
  have hHeightGap (β : SignedDigitExpansion dep) : extendedFrameSize K dep (endpointIndex K dep τ (β, true)) + K.xScale ≤
      extendedFrameSize K dep (endpointIndex K dep τ (β, false)) := by
    have htop := (stepCount_bounds hs (G.SignedDigitExpansion.slot β)).2.1
    have : 0 ≤ (chainLength2 K τ (G.SignedDigitExpansion.slot β) : ℝ) * K.chainSpacing := by
      have := hu.chain_spacing_pos; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.j_pos; positivity
    change K.xScale + K.xScale ≤ extendedFrameSize K dep (chainIndex K dep β (chainLength2 K τ (G.SignedDigitExpansion.slot β)))
    rw [scaleAt_chainIndex β htop]
    linarith [hu.nested_growth_le_nine_iterates.2.2.2.1]
  refine ⟨⟨q, R.scaledBasePoint q m, R.eventual_base_mem, extendedFrameSize K dep ∘ endpointIndex K dep τ,
    fun l => m * chainLength2 K τ l, move, hg.mem, ((A.pl q).center_properties _ 0).2.1, R.geodesicProfile,
    fun _ => scaleAt_mem_sizes_and_ge_base hu _, hHeightGap, action, hFrame, fun z hz => (hoff z hz).2, hg.base_point_origin_bound hu hs,
    hg.unitSublattice_top_spec hu hs, hg.unitSublattice_scale_compat hu hs, hg.unitSublattice_small_shifts hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.weightedPoint q m ω, ((A.pl q).center_properties _ 0).2.1, hg.liftedPoint_weight_compat hu hs ω hτ (hActionEstimate ω hω),
      fun z hz hZCondition => hg.log_prime_mul_dist_action_point_le hu hs ω z _ hZCondition (hoff z hz).1⟩⟩

end ArithBounds.InfiniteDepthScaling
