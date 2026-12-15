/- Reading edition
Establishes valuation domination estimates for scaling, reweighting, addition, and
threshold subtraction, including explicit error bounds and interval requirements.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.T.ThresholdCutApproximatesResidual
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.N.NestedModulusComparison
public import P.Zeta.S.StackedEnergyEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.StackedEnergy

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem dominates_excess_of_nonneg_lo : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    isAdmissible2 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    0 ≤ lo → lo + (c + 30) * Real.log sc.T ≤ U → ∀ (y : StructuralData w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧ Nonempty (w.VanishingWeights sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : CellStableFamily w sc q' (fun m μ => min (p α m μ) θ), CellApproximationBounds ζ) →
    UniformStackApproximation sc p y lo U δ →
    UniformStackApproximation sc (fun α m μ => p α m μ - θ) (cutOutInWeight θ y) lo (U - 10 * Real.log sc.T) (δ + 2 * lowDigitSum sc 4 + 2 * lowDigitSum sc 1) := by
  obtain ⟨c₀, hc₀⟩ := exists_exponent_cut_approx_residual
  refine ⟨c₀, ?_⟩
  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hLoNonneg hlo y hex hcell h
  intro Q _ hQ hQl J'
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hOneLeQ5 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (q α)); exact_mod_cast this
  have hLoAux := fun α => exists_divisor_modulus_pair (c₀ := c₀) hT.1 hLoNonneg hlo
    (Nat.pos_of_ne_zero (NeZero.ne (Q α))) (hQl α).2
  choose q' Q₀ hqPrimePos hdvd hCeilLower hCeilUpper hQPrimeCast hQFourth hLogQZeroUpper using hLoAux
  have hQLeQZero : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [hOneLeQ5 α]) (one_le_pow₀ hOneLeT5)) (hQFourth α)
  have hOneLeQZero : ∀ α, (1 : ℝ) ≤ Q₀ α := fun α => (hOneLeQ5 α).trans (hQLeQZero α)
  haveI : ∀ α, NeZero (q' α) := fun α => ⟨Nat.pos_iff_ne_zero.1 (hqPrimePos α)⟩
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨by have := hOneLeQZero α; intro h0; rw [h0] at this; norm_num at this⟩
  set qOne : σ → ℕ := fun α => ⌈(Q₀ α : ℝ) * sc.T ^ 10⌉₊ with hQOneDef2
  have hQb := fun α => ceil_mul_pow_bounds (hOneLeQZero α) hOneLeT5 10
  have hOneLeQOne : ∀ α, (1 : ℝ) ≤ qOne α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (hOneLeQZero α) (one_le_pow₀ hOneLeT5)) (hQb α).1
  haveI : ∀ α, NeZero (qOne α) := fun α => ⟨by have := hOneLeQOne α; intro h0; rw [h0] at this; norm_num at this⟩
  set qTwo : σ → ℕ := fun α => ⌈(qOne α : ℝ) * sc.T ^ 10⌉₊ with hQTwoDef
  have hQTwoCeilBounds := fun α => ceil_mul_pow_bounds (hOneLeQOne α) hOneLeT5 10
  have hOneLeQTwo : ∀ α, (1 : ℝ) ≤ qTwo α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (hOneLeQOne α) (one_le_pow₀ hOneLeT5)) (hQTwoCeilBounds α).1
  haveI : ∀ α, NeZero (qTwo α) := fun α => ⟨by have := hOneLeQTwo α; intro h0; rw [h0] at this; norm_num at this⟩
  have hLoLeLogQ : ∀ α, lo ≤ Real.log (Q α) := fun α => (hQl α).1
  have hLoLeLogQZero : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (hLoLeLogQ α).trans (Real.log_le_log (by linarith [hOneLeQ5 α]) (hQLeQZero α))
  have hQZeroLeQOne : ∀ α, (Q₀ α : ℝ) ≤ qOne α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [hOneLeQZero α]) (one_le_pow₀ hOneLeT5)) (hQb α).1
  have hQOneLeQTwo : ∀ α, (qOne α : ℝ) ≤ qTwo α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [hOneLeQOne α]) (one_le_pow₀ hOneLeT5)) (hQTwoCeilBounds α).1
  have hLoLeLogQOne : ∀ α, lo ≤ Real.log (qOne α) := fun α =>
    (hLoLeLogQZero α).trans (Real.log_le_log (by linarith [hOneLeQZero α]) (hQZeroLeQOne α))
  have hLoLeLogQTwo : ∀ α, lo ≤ Real.log (qTwo α) := fun α =>
    (hLoLeLogQOne α).trans (Real.log_le_log (by linarith [hOneLeQOne α]) (hQOneLeQTwo α))
  have hOneLeLogT : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos4]
    refine le_trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) (le_trans ?_ hT.1)
    exact le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hLoAddOneLe : lo + 1 ≤ U + 30 * Real.log sc.T := by
    have := mul_nonneg (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀) hL
    nlinarith
  have hLogQOneUpper : ∀ α, Real.log (qOne α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQb α).2; have := hLogQZeroUpper α; push_cast at *; linarith
  have hLogQTwoLeU : ∀ α, Real.log (qTwo α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQTwoCeilBounds α).2; have := (hQb α).2; have := hLogQZeroUpper α; push_cast at *; linarith
  have hqTPowLeQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := hQ
  have hqTPowLeQZero : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hqTPowLeQ α).trans (hQLeQZero α)
  have hqTPowLeQOne : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ qOne α := fun α => (hqTPowLeQZero α).trans (hQZeroLeQOne α)
  have hqTPowLeQTwo : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ qTwo α := fun α => (hqTPowLeQOne α).trans (hQOneLeQTwo α)
  have e0 := hex Q₀ hqTPowLeQZero (fun α => ⟨hLoLeLogQZero α, by linarith [hLogQZeroUpper α]⟩)
  have hExistsAtQOne := hex qOne hqTPowLeQOne (fun α => ⟨hLoLeLogQOne α, hLogQOneUpper α⟩)
  have e2 := hex qTwo hqTPowLeQTwo (fun α => ⟨hLoLeLogQTwo α, hLogQTwoLeU α⟩)
  have J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (p α) := fun α => Classical.choice (e0 α).1
  have J₀' : ∀ α, w.VanishingWeights sc (Q₀ α) (fun m μ => p α m μ - θ) := fun α => Classical.choice (e0 α).2.2.1
  have hLogQZeroLeRootT : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogQZeroUpper α]
  have hGradedFamilyApprox : ∀ α, ControlledApprox (cutOutInWeight θ (J₀ α).toRationalApproximantFamily.toStructuralData) (J₀' α).toRationalApproximantFamily.toStructuralData (lowDigitSum sc 4) := fun α => by
    obtain ⟨hFirstBound, -, hLastBound⟩ := exists_regular_of_approximant hT (hLogQZeroLeRootT α) (Classical.choice (e0 α).2.2.2)
    exact hc₀ hT hθ (hdvd α) (hQPrimeCast α) (by push_cast; exact (hQb α).1) (by linarith [hLogQOneUpper α])
      (hExistsAtQOne α).1 (hExistsAtQOne α).2.1 (hExistsAtQOne α).2.2.1 (hcell (q' α) (hCeilLower α) (by linarith [hCeilUpper α, hLoAddOneLe]) α)
      (Q₂ := qTwo α) (by push_cast; exact (hQTwoCeilBounds α).1) (by linarith [hLogQTwoLeU α]) (e2 α).1 (e2 α).2.1
      (hExistsAtQOne α).2.2.2 ⟨hFirstBound, hLastBound⟩ (e0 α).2.1 (J₀ α) (J₀' α)
  have hLowDigitSumNonneg : 0 ≤ lowDigitSum sc 4 := Real.rpow_nonneg (le_of_lt hTPos4) _
  have h₀ := le_of_close_left (le_smoothing (h Q₀ hqTPowLeQZero (fun α => ⟨hLoLeLogQZero α, by linarith [hLogQZeroUpper α]⟩) J₀) θ)
    (stack_threshold_controlled_approx hLowDigitSumNonneg J₀ J₀' hGradedFamilyApprox)
  have h₀' : Le liftAdd (StructuralData.stack fun α => (J₀' α).toRationalApproximantFamily.toStructuralData) (cutOutInWeight θ y)
      ((δ + 2 * lowDigitSum sc 4) * √(Fintype.card σ)) := le_mono_error2 h₀ (le_of_eq (by ring))
  have hq4 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) (by linarith [hOneLeQ α])) (hqTPowLeQ α)
  refine le_mono_error2 (transfer_le hT hσ (cutOutInWeight θ y) hLogQZeroLeRootT J₀' h₀' hq4 hQFourth J') (le_of_eq ?_)
  ring

theorem dominates_valuation_smul (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (c : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)))
    (h : UniformStackApproximation sc p y lo U δ) :
    UniformStackApproximation sc (fun α => c • p α) (StructuralData.smul c y) lo U (c * δ + (1 + c) * lowDigitSum sc 1) := by
  intro Q _ hQ hQl J'
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLogBound28 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have J : ∀ α, w.VanishingWeights sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQ (fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩) α)
  have h1 := le_smul (h Q hQ hQl J) c
  have h2 := le_of_close_left h1 (controlledApprox_smul_stack c J J')
  refine le_mono_error2 h2 ?_
  have hs := sqrt_error_le_decay_one hT
  have hc : (0 : ℝ) ≤ c := c.2
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.tPowInvPos) (by linarith))]
  have key : 2 * ((1 + (c : ℝ)) * (10 * √(sc.e * sc.T))) ≤ (1 + c) * lowDigitSum sc 1 := by nlinarith [Real.sqrt_nonneg (sc.e * sc.T)]
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem dominates_valuation_reweight {Θ : Type} [Fintype Θ] (ρ : ℝ≥0) (φ : (∀ α, ZMod (q α)) → Θ)
    (y : StructuralData w (∀ α, ZMod (q α))) (h : UniformStackApproximation sc p y lo U δ) : UniformStackApproximation sc p (reweight ρ φ y) lo U δ := by
  intro Q _ hQ hQl J
  have h1 := le_add_right2 (h Q hQ hQl J) (reweight ρ φ (topPath : StructuralData w (∀ α, ZMod (q α))))
  refine ⟨h1.1, fun A X hAX => ?_⟩
  have h2 := h1.2 A X hAX
  simpa [TransferCertificate.add, StructuralData.addFamily, reweight, TransferCertificate.topPath, MetricCone.zero_box] using h2

theorem dominates_valuation_add (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} {δ' : ℝ}
    (y y' : StructuralData w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (p' α)))
    (h : UniformStackApproximation sc p y lo U δ) (h' : UniformStackApproximation sc p' y' lo U δ') :
    UniformStackApproximation sc (p + p') (add y y') lo U (δ + δ' + lowDigitSum sc 1) := by
  intro Q _ hQ hQl hQAux
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLogBound28 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hLogQRange2 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have J : ∀ α, w.VanishingWeights sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ hLogQRange2 α).1
  have J' : ∀ α, w.VanishingWeights sc (Q α) (p' α) := fun α => Classical.choice (hex Q hQ hLogQRange2 α).2
  have h1 := add_le_two_pow (h Q hQ hQl J) (h' Q hQ hQl J')
  have h2 := le_of_close_left h1 (stack_add_controlled_approx J J' hQAux)
  refine le_mono_error2 h2 ?_
  have hs := sqrt_error_le_decay_one hT
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.tPowInvPos) (by linarith))]
  have key : 2 * (30 * √(sc.e * sc.T)) ≤ lowDigitSum sc 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem dominates_valuation_excess : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    isAdmissible2 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    lo + (c + 30) * Real.log sc.T ≤ U → ((c : ℝ) + 30) * Real.log sc.T ≤ U → ∀ (y : StructuralData w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧ Nonempty (w.VanishingWeights sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : CellStableFamily w sc q' (fun m μ => min (p α m μ) θ), CellApproximationBounds ζ) →
    UniformStackApproximation sc p y lo U δ →
    UniformStackApproximation sc (fun α m μ => p α m μ - θ) (cutOutInWeight θ y) lo (U - 10 * Real.log sc.T) (δ + 3 * lowDigitSum sc 4) := by
  obtain ⟨c, hc⟩ := dominates_excess_of_nonneg_lo
  refine ⟨c, ?_⟩

  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hlo hcU y hex hcell h
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have hLoLeMax : lo ≤ max lo 0 := le_max_left _ _
  have h0 : 0 ≤ max lo 0 := le_max_right _ _
  have hMaxLoAddLogLeU : max lo 0 + (c + 30) * Real.log sc.T ≤ U := by
    rcases max_cases lo 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hex' : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧ Nonempty (w.VanishingWeights sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) :=
    fun Q _ hQ hQl => hex Q hQ fun α => ⟨hLoLeMax.trans (hQl α).1, (hQl α).2⟩
  have hLogRangeImp : ∀ (q' : ℕ) [NeZero q'], max lo 0 ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : CellStableFamily w sc q' (fun m μ => min (p α m μ) θ), CellApproximationBounds ζ :=
    fun q' _ h1 h2 => hcell q' (hLoLeMax.trans h1) h2
  have h' : UniformStackApproximation sc p y (max lo 0) U δ :=
    fun Q _ hQ hQl J => h Q hQ (fun α => ⟨hLoLeMax.trans (hQl α).1, (hQl α).2⟩) J
  intro Q _ hQ hQl J'
  have hLogQRange2 : ∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => by
    have hOneLeQ5 : (1 : ℝ) ≤ Q α := by
      have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
    exact ⟨max_le (hQl α).1 (Real.log_nonneg hOneLeQ5), (hQl α).2⟩
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hSixteenLeT : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hx : (2 : ℝ) ≤ sc.T ^ (26 / 81 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h4 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 < 2 ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hTPos4) _) (by norm_num)
    have h5 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 = sc.T ^ (104 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTPos4)]; norm_num
    have hTLeRpow : sc.T ≤ sc.T ^ (104 / 81 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (show (1 : ℝ) ≤ 104 / 81 by norm_num)
      simpa using this
    rw [h5] at h4
    linarith
  have hTwiceLowDigitSumLe : 2 * lowDigitSum sc 1 ≤ lowDigitSum sc 4 := by
    have hsplit : lowDigitSum sc 4 = lowDigitSum sc 1 * sc.T ^ (26 / 81 : ℝ) := by
      unfold lowDigitSum
      rw [← Real.rpow_add hTPos4]; norm_num
    have he : 0 ≤ lowDigitSum sc 1 := Real.rpow_nonneg (le_of_lt hTPos4) _
    rw [hsplit]; nlinarith
  refine le_mono_error2 (hc hT hσ hU hθ h0 hMaxLoAddLogLeU y hex' hLogRangeImp h' Q hQ hLogQRange2 J') ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end ZetaTheory.PrimePowerApproximation
