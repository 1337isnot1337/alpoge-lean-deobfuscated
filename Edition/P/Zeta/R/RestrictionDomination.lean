/- Reading edition
Shows domination by stacked approximants survives restricting to a smaller modulus, losing
a decay term, by comparing approximants at nested moduli separated by powers of T.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.N.NestedModulusComparison
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.R.RestrictionAndModulusTransferBounds
public import P.Zeta.S.SwapLiftModulusComparison
public import P.Zeta.S.StackedFamilyErrorBounds
public import P.Zeta.S.ShiftAddControlledApprox

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem bijective_coordinate_translation {Q₀ q' : σ → ℕ} (d : ∀ α, ZMod (q' α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => liftAdd a d := by
  have e : (fun a : (∀ α, ZMod (Q₀ α)) => liftAdd a d) =
      ⇑(Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))) := by
    funext a; rfl
  rw [e]; exact Equiv.bijective _


private theorem le_restrict_of_dominated (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q' : σ → ℕ} [∀ α, NeZero (q' α)] (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (y : StructuralData w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (hqMulTPowLeBaseQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (hQComparison : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α) (hLogBaseQLe : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (p α)) (J : ∀ α, w.VanishingWeights sc (Q α) (p α))
    (h₀ : Le liftAdd (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) y (δ * √(Fintype.card σ))) :
    Le liftAdd (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (restrict2 1 q' y)
      ((δ + lowDigitSum sc 1) * √(Fintype.card σ)) := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hTPowLower4 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ hOneLeT5 (by norm_num))
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hInvTPowNonneg : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ := by positivity
  have hInvTPowLe : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hTPowLower4
  have hqLeInvTPowMulQZero : ∀ α, (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := fun α => by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hqMulTPowLeBaseQ α
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hQPos2 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hBaseQPos : ∀ α, (0 : ℝ) < Q₀ α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₀ α))
  have hLogqLeT : ∀ α, Real.log (q α) ≤ sc.T := fun α => by
    have hqLeQZero : (q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (hQPos2 α).le (one_le_pow₀ hOneLeT5)) (hqMulTPowLeBaseQ α)
    exact le_trans (Real.log_le_log (hQPos2 α) hqLeQZero) (le_trans (hLogBaseQLe α) hTRootLeT)
  have h₁ := GradedFamilyApprox.le_shiftAdd_sub_swapLift (sc := sc) q' J₀ y h₀ hInvTPowLe hInvTPowNonneg hqLeInvTPowMulQZero hLogqLeT
  have hn := GradedFamilyApprox.controlledApprox_modulus_change hT hσ hQ hLogBaseQLe J₀ J
  have hMod := GradedFamilyApprox.stack_asympMonotone_bound hT hσ hLogBaseQLe J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl
  have hw := GradedFamilyApprox.card_exceptional_pairs_le_inv_fourth_pow (Q₀ := Q₀) hOneLeT5 hq hQComparison
  have hCardInvPowNonneg : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ hOneLeT5 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 hTPos4.le
        _ = sc.T ^ 4 := by ring
    have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ hTRootLeT
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have h₂ := TransferCertificate.transfer_le (act' := fun B (V : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => liftAdd B V.1)
    (fun d => bijective_coordinate_translation (Q₀ := Q) d.1) (GradedFamilyApprox.isBalancedMap_coord_add_val (Q₀ := Q₀) (Q := Q)) 1 hn hMod hCardInvPowNonneg hτ1
    (by simpa only using hw) h₁
  have h₃ := le_push_right (actPair := liftAdd) (fun _ _ => rfl) h₂
  refine le_mono_error2 h₃ ?_
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => hLogBaseQLe α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add hTPos4 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have hb := GradedFamilyApprox.weight_test_cost_bound hT hCardSigmaNonneg hσ hCardInvPowNonneg (by rw [mul_assoc]) hS0 hS
  nlinarith [hb]

theorem dominates_restrict (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hLogQAddLeU : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : StructuralData w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)))
    (h : UniformStackApproximation sc p y lo U δ) : UniformStackApproximation sc p (restrict2 1 q' y) lo (U - 10 * Real.log sc.T) (δ + lowDigitSum sc 2) := by
  intro Q _ hQq hQBound J
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hQPos2 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  set Q₀ : σ → ℕ := fun α => ⌈max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4)⌉₊ with hQZeroEq
  have hMaxLeQZero : ∀ α, max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) ≤ Q₀ α := fun α => Nat.le_ceil _
  have hBaseQPos : ∀ α, (0 : ℝ) < Q₀ α := fun α =>
    lt_of_lt_of_le (lt_of_lt_of_le (mul_pos (hQPos2 α) (pow_pos hTPos4 10)) (le_max_left _ _)) (hMaxLeQZero α)
  have hQZeroNeZero : ∀ α, NeZero (Q₀ α) := fun α => ⟨by exact_mod_cast (hBaseQPos α).ne'⟩
  have hqMulTPowLeQZero : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => le_trans (le_max_left _ _) (hMaxLeQZero α)
  have hQMulTPowLeQZero : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => le_trans (le_max_right _ _) (hMaxLeQZero α)
  have hTPowEqExp : ∀ k : ℕ, sc.T ^ k = Real.exp (k * Real.log sc.T) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log hTPos4]
  have hLogQZeroLeU : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have hlq : 0 ≤ Real.log (q α) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α)))
    have e1 : (q α : ℝ) ≤ Real.exp (U - 30 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (hQPos2 α)).mp (by linarith [hLogQAddLeU α])
    have e2 : (Q α : ℝ) ≤ Real.exp (U - 10 * Real.log sc.T) :=
      (Real.log_le_iff_le_exp (hQPos α)).mp (by linarith [(hQBound α).2])
    have hm1 : (q α : ℝ) * sc.T ^ 10 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [hTPowEqExp 10]
      calc (q α : ℝ) * Real.exp ((10 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 30 * Real.log sc.T) * Real.exp ((10 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
        _ = Real.exp (U - 20 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (U - 6 * Real.log sc.T) := Real.exp_le_exp.mpr (by linarith)
    have hQMulTPowLeExp : (Q α : ℝ) * sc.T ^ 4 ≤ Real.exp (U - 6 * Real.log sc.T) := by
      rw [hTPowEqExp 4]
      calc (Q α : ℝ) * Real.exp ((4 : ℕ) * Real.log sc.T)
          ≤ Real.exp (U - 10 * Real.log sc.T) * Real.exp ((4 : ℕ) * Real.log sc.T) :=
            mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
        _ = Real.exp (U - 6 * Real.log sc.T) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have hOneLeExp : 1 ≤ Real.exp (U - 6 * Real.log sc.T) := Real.one_le_exp (by linarith [hLogQAddLeU α])
    have hTPowLower4 : (2 : ℝ) ≤ sc.T ^ 6 :=
      le_trans (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1) (le_self_pow₀ hOneLeT5 (by norm_num))
    have hExpUFactor : Real.exp U = Real.exp (U - 6 * Real.log sc.T) * sc.T ^ 6 := by
      rw [hTPowEqExp 6, ← Real.exp_add]; congr 1; push_cast; ring
    have hlt : (Q₀ α : ℝ) < max ((q α : ℝ) * sc.T ^ 10) ((Q α : ℝ) * sc.T ^ 4) + 1 :=
      Nat.ceil_lt_add_one (le_trans (mul_pos (hQPos2 α) (pow_pos hTPos4 10)).le (le_max_left _ _))
    have hmax := max_le hm1 hQMulTPowLeExp
    refine (Real.log_le_iff_le_exp (hBaseQPos α)).mpr ?_
    rw [hExpUFactor]
    nlinarith
  have hLoLeLogQZero : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    refine le_trans (hQBound α).1 (Real.log_le_log (hQPos α) ?_)
    refine le_trans ?_ (hQMulTPowLeQZero α)
    exact le_mul_of_one_le_right (hQPos α).le (one_le_pow₀ hOneLeT5)
  have hExistsForQZero := hex Q₀ hqMulTPowLeQZero (fun α => ⟨hLoLeLogQZero α, by linarith [hLogQZeroLeU α]⟩)
  let J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (p α) := fun α => (hExistsForQZero α).some
  have h₀ := h Q₀ hqMulTPowLeQZero (fun α => ⟨hLoLeLogQZero α, hLogQZeroLeU α⟩) J₀
  have hLogBaseQLe : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogQZeroLeU α]
  have hQComparison : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α => by
    have hqPrimeNonneg : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
    calc (q' α : ℝ) * sc.T ^ 4 ≤ (q' α : ℝ) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) hqPrimeNonneg
      _ ≤ Q α := hQq α
  have he : lowDigitSum sc 1 ≤ lowDigitSum sc 2 := by
    unfold lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  exact le_mono_error2 (le_restrict_of_dominated hT hσ hq y hqMulTPowLeQZero hQMulTPowLeQZero hQComparison hLogBaseQLe J₀ J h₀)
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ZetaTheory.PrimePowerApproximation
