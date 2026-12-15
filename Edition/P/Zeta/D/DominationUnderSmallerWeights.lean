/- Reading edition
Counts wraparound triples and bounds error terms. These estimates show that the domination
property persists when the weights are pointwise decreased, with a slightly reduced log
range and a doubled error.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.N.NestedModulusComparison
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate


private theorem card_filter_add_carry_le_sq (q p : ℕ) [NeZero q] [NeZero p] :
    (Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val).card ≤ p * p := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val)
    (t := Finset.range p ×ˢ Finset.range p)
    (fun x : ZMod q × ZMod p => (x.2.val, x.1.val + x.2.val - q)) (by
      intro x hx
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have h1 := ZMod.val_lt x.1
      have h2 := ZMod.val_lt x.2
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega) (by
      intro x hx y hy hxy
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have hy' : q ≤ y.1.val + y.2.val := (Finset.mem_filter.1 hy).2
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h3 : x.1.val = y.1.val := by omega
      exact Prod.ext (ZMod.val_injective _ h3) (ZMod.val_injective _ h1))
  simpa [Finset.card_product] using h

private theorem card_filter_coordinate_carry_le {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] (α : σ) :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) ≤
      (p α : ℝ) / q α *
        (Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) : ℝ) := by
  classical
  let f : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) →+ ZMod (q α) × ZMod (p α) :=
    ((Pi.evalAddMonoidHom (fun β => ZMod (q β)) α).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))).prod
      ((Pi.evalAddMonoidHom (fun β => ZMod (p β)) α).comp
        ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
  have hf : ∀ t, f t = (t.2.1 α, t.2.2 α) := fun t => rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(0, Pi.single α x, Pi.single α y), by simp [hf]⟩
  set k := (Finset.univ.filter fun t => f t = 0).card with hk
  have hFiberCardEq : ∀ h, (Finset.univ.filter fun t => f t = h).card = k := fun h =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj h) (hsurj 0)
  have hG : Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) =
      q α * p α * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [hFiberCardEq, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, smul_eq_mul]
  have hS : (Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card =
      (Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f)
      (t := Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val) (by
        intro t ht
        simpa [hf] using ht)]
    rw [Finset.sum_const_nat]
    intro h hh
    rw [← hFiberCardEq h, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      have := (Finset.mem_filter.1 hh).2
      rw [hf] at h'
      subst h'
      exact this
  have hB := card_filter_add_carry_le_sq (q α) (p α)
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [hS, hG]
  push_cast
  have hB' : ((Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card : ℝ)
      ≤ p α * p α := by exact_mod_cast hB
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc _ ≤ (p α * p α : ℝ) * k := mul_le_mul_of_nonneg_right hB' hKNonneg
    _ = _ := by field_simp

private theorem card_filter_action_failure_le_sum_ratios {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        liftAdd (liftAdd t.1 t.2.2) t.2.1 ≠ liftAdd t.1 (liftAdd t.2.1 t.2.2)).card : ℝ) ≤
      (∑ α, (p α : ℝ) / q α) * (Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
        Fintype.card (∀ α, ZMod (p α))) := by
  classical
  set G := (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))
  have hsub : (Finset.univ.filter fun t : G =>
        liftAdd (liftAdd t.1 t.2.2) t.2.1 ≠ liftAdd t.1 (liftAdd t.2.1 t.2.2)) ⊆
      Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    apply ht.2
    funext α
    have hlt : (t.2.1 α).val + (t.2.2 α).val < q α := by
      have := hno α (Finset.mem_univ _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      exact this
    have hc : (t.2.2 α).val < q α := by omega
    simp only [liftAdd]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have hcard : Fintype.card G = Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
      Fintype.card (∀ α, ZMod (p α)) := by
    simp only [G, Fintype.card_prod, mul_assoc]
  calc ((Finset.univ.filter fun t : G =>
        liftAdd (liftAdd t.1 t.2.2) t.2.1 ≠ liftAdd t.1 (liftAdd t.2.1 t.2.2)).card : ℝ)
      ≤ ((Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
          q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((Finset.univ.filter fun t : G => q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ α, (p α : ℝ) / q α * (Fintype.card G : ℝ) :=
        Finset.sum_le_sum fun α _ => card_filter_coordinate_carry_le α
    _ = _ := by
        rw [← Finset.sum_mul, hcard]
        push_cast
        ring


variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem six_level_one_le_level_three (hT : isAdmissible2 sc) : 6 * lowDigitSum sc 1 ≤ thirdOrderTolerance sc := by
  have hTPowLe11 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTPowLe11
  have hOneLeT5 : 1 ≤ sc.T := le_trans (by norm_num) hTPowLe11
  have e1 : lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold lowDigitSum; norm_num
  have hTPowProductEq : thirdOrderTolerance sc = sc.T ^ (8 / 27 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
    unfold thirdOrderTolerance lowDigitSum
    rw [← Real.rpow_add hTPos4]
    norm_num
  have h6 : (6 : ℝ) ≤ sc.T ^ (8 / 27 : ℝ) := by
    have hTPowFourthEq : (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) = sc.T ^ (32 / 27 : ℝ) := by
      rw [← Real.rpow_mul_natCast hTPos4.le]
      norm_num
    have hSixFourthLeTPowFourth : (6 : ℝ) ^ (4 : ℕ) ≤ (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) := by
      rw [hTPowFourthEq]
      calc (6 : ℝ) ^ (4 : ℕ) ≤ sc.T := le_trans (by norm_num) hTPowLe11
        _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (32 / 27 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 hSixFourthLeTPowFourth
  rw [e1, hTPowProductEq]
  exact mul_le_mul_of_nonneg_right h6 (by positivity)

private theorem eight_mul_hk_bound_le_low_digit_sum_mul_sqrt (hT : isAdmissible2 sc) {M τ S : ℝ} (hM : M = 0 ∨ 1 ≤ M) (hTauLower : 0 ≤ τ)
    (hτ : τ ≤ M * (sc.T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    8 * hKBound6 τ S ≤ lowDigitSum sc 1 * √M := by
  have hTPowLe11 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTPowLe11
  have hOneLeT5 : 1 ≤ sc.T := le_trans (by norm_num) hTPowLe11
  have he0 : 0 ≤ lowDigitSum sc 1 := by unfold lowDigitSum; positivity
  have hMNonneg16 : 0 ≤ M := by rcases hM with h | h <;> linarith
  have hinner : 64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ lowDigitSum sc 1 ^ 2 * M := by
    rcases hM with h0 | h1
    · have : τ = 0 := le_antisymm (by rw [h0] at hτ; simpa using hτ) hTauLower
      rw [this, h0, Real.zero_rpow (by norm_num)]
      simp
    · have hinv : (sc.T ^ 10)⁻¹ = sc.T ^ (-10 : ℝ) := by
        rw [Real.rpow_neg hTPos4.le]
        norm_cast
      have hTauThreeQuartersLe : τ ^ ((3 : ℝ) / 4) ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ ^ ((3 : ℝ) / 4) ≤ (M * sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow hTauLower (by rw [← hinv]; exact hτ) (by norm_num)
          _ = M ^ ((3 : ℝ) / 4) * (sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.mul_rpow hMNonneg16 (by positivity)
          _ = M ^ ((3 : ℝ) / 4) * sc.T ^ (-15 / 2 : ℝ) := by
              rw [← Real.rpow_mul hTPos4.le]
              norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc M ^ ((3 : ℝ) / 4) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
                _ = M := Real.rpow_one M
      have htS : τ * S ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ * S ≤ (M * sc.T ^ (-10 : ℝ)) * sc.T :=
              mul_le_mul (by rw [← hinv]; exact hτ) hS hS0 (by positivity)
          _ = M * sc.T ^ (-9 : ℝ) := by
              rw [mul_assoc]
              congr 1
              calc sc.T ^ (-10 : ℝ) * sc.T = sc.T ^ (-10 : ℝ) * sc.T ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = sc.T ^ (-9 : ℝ) := by rw [← Real.rpow_add hTPos4]; norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)) hMNonneg16
      have hLowDigitSumSqEq : lowDigitSum sc 1 ^ 2 = sc.T ^ (41 / 6 : ℝ) * sc.T ^ (-15 / 2 : ℝ) := by
        unfold lowDigitSum
        rw [← Real.rpow_mul_natCast hTPos4.le, ← Real.rpow_add hTPos4]
        norm_num
      have hTwoFiveSixLeTPow : (256 : ℝ) ≤ sc.T ^ (41 / 6 : ℝ) := by
        calc (256 : ℝ) ≤ sc.T := le_trans (by norm_num) hTPowLe11
          _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (41 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      have hp : 0 ≤ sc.T ^ (-15 / 2 : ℝ) := by positivity
      rw [hLowDigitSumSqEq]
      have hMp : 0 ≤ M * sc.T ^ (-15 / 2 : ℝ) := mul_nonneg hMNonneg16 hp
      nlinarith [mul_le_mul_of_nonneg_right hTwoFiveSixLeTPow hMp]
  unfold hKBound6
  have hEightEqSqrtSixtyFour : (8 : ℝ) = √64 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hEightEqSqrtSixtyFour, ← Real.sqrt_mul (by norm_num)]
  calc √(64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) ≤ √(lowDigitSum sc 1 ^ 2 * M) := Real.sqrt_le_sqrt hinner
    _ = lowDigitSum sc 1 * √M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he0]

theorem dominates_mono_weights (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} (hp : ∀ α m μ, p' α m μ ≤ p α m μ)
    (hU : U ≤ sc.T ^ (1 / 1000 : ℝ)) (y : StructuralData w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧ Nonempty (w.VanishingWeights sc (Q α) (p' α)))
    (h : UniformStackApproximation sc p y lo U δ) : UniformStackApproximation sc p' y lo (U - 5 * Real.log sc.T) (2 * δ + thirdOrderTolerance sc) := by

  classical
  intro Q _ hQq hLogQBounds J'
  set T := sc.T with hTEq4
  have hTPowLe11 : (10 : ℝ) ^ 4 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos4 : 0 < T := lt_of_lt_of_le (by norm_num) hTPowLe11
  have hOneLeT5 : 1 ≤ T := le_trans (by norm_num) hTPowLe11
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg hOneLeT5
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hRootLeT : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = T := Real.rpow_one T
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm1 : ∀ α, 1 ≤ (Q α : ℝ) * T ^ 4 := fun α =>
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      (one_le_pow₀ hOneLeT5)
  let Q₀ : σ → ℕ := fun α => ⌈(Q α : ℝ) * T ^ 4⌉₊
  have hQMulTFourLeQZero : ∀ α, (Q α : ℝ) * T ^ 4 ≤ Q₀ α := fun α => Nat.le_ceil _
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨by
    have : (0 : ℝ) < Q₀ α := lt_of_lt_of_le (by linarith [hm1 α]) (hQMulTFourLeQZero α)
    exact_mod_cast this.ne'⟩
  have hQLeQZero : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (hQPos α).le (one_le_pow₀ hOneLeT5)) (hQMulTFourLeQZero α)
  have hLogQZeroLeU : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have hQZeroLeTwiceQTPow : (Q₀ α : ℝ) ≤ 2 * ((Q α : ℝ) * T ^ 4) := by
      have := (Nat.ceil_lt_add_one (by linarith [hm1 α] : (0 : ℝ) ≤ (Q α : ℝ) * T ^ 4)).le
      linarith [hm1 α]
    calc Real.log (Q₀ α) ≤ Real.log (2 * ((Q α : ℝ) * T ^ 4)) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) hQZeroLeTwiceQTPow
      _ = Real.log 2 + (Real.log (Q α) + 4 * Real.log T) := by
          rw [Real.log_mul (by norm_num) (mul_pos (hQPos α) (pow_pos hTPos4 4)).ne',
            Real.log_mul (hQPos α).ne' (pow_pos hTPos4 4).ne',
            Real.log_pow]
          push_cast
          ring
      _ ≤ U := by linarith [(hLogQBounds α).2]
  have hLoLeLogQZero : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (hLogQBounds α).1.trans (Real.log_le_log (hQPos α) (hQLeQZero α))
  have hQZeroOver : ∀ α, (q α : ℝ) * T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (hQLeQZero α)
  have hLogQZeroLeTPow : ∀ α, Real.log (Q₀ α) ≤ T ^ (1 / 1000 : ℝ) := fun α => (hLogQZeroLeU α).trans hU
  have hLogQLeU : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [(hLogQBounds α).2]
  have J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (p' α) := fun α =>
    Classical.choice (hex Q₀ hQZeroOver (fun α => ⟨hLoLeLogQZero α, hLogQZeroLeU α⟩) α).2
  have vanishingWeights : ∀ α, w.VanishingWeights sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQq (fun α => ⟨(hLogQBounds α).1, hLogQLeU α⟩) α).1
  have h₂ := h Q hQq (fun α => ⟨(hLogQBounds α).1, hLogQLeU α⟩) vanishingWeights
  have h₁ : Le liftAdd (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack fun α => (vanishingWeights α).toRationalApproximantFamily.toStructuralData)
      (Real.sqrt (∑ _α : σ, lowDigitSum sc 1 ^ 2)) :=
    ZetaTheory.TransferCertificate.le_stack fun α => le_of_pointwise_le (hp α) (J₀ α) (vanishingWeights α) (hQMulTFourLeQZero α) hT (hLogQZeroLeTPow α)
  set M : ℝ := (Fintype.card σ : ℝ) with hMDef
  set S : ℝ := ∑ α, Real.log (Q₀ α) with hSEq3
  set τ : ℝ := ∑ α, (q α : ℝ) / Q α with hTauDef2
  have hMNonneg16 : 0 ≤ M := Nat.cast_nonneg _
  have hMLeT : M ≤ T := hσ.trans hRootLeT
  have hqDivQLeInvTPow : ∀ α, (q α : ℝ) / Q α ≤ (T ^ 10)⁻¹ := fun α => by
    rw [div_le_iff₀ (hQPos α), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQq α
  have hTauLower : 0 ≤ τ := Finset.sum_nonneg fun α _ => by positivity
  have hTauLeMInvTPow : τ ≤ M * (T ^ 10)⁻¹ := by
    calc τ ≤ ∑ _α : σ, (T ^ 10)⁻¹ := Finset.sum_le_sum fun α _ => hqDivQLeInvTPow α
      _ = M * (T ^ 10)⁻¹ := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : τ ≤ 1 := by
    refine hTauLeMInvTPow.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc M ≤ T := hMLeT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  have hST : S ≤ T := by
    calc S ≤ ∑ _α : σ, T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => hLogQZeroLeTPow α
      _ = M * T ^ (1 / 1000 : ℝ) := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg hTPos4.le _)
      _ = T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add hTPos4]; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = T := Real.rpow_one T
  have hJZeroEstimate := asympMonotone_stack hT hσ hLogQZeroLeTPow J₀ (S := S) le_rfl
  have hQComparison := card_filter_action_failure_le_sum_ratios (Q := Q₀) (q := Q) (p := q)
  have hc := ZetaTheory.TransferCertificate.le_compose_of_mostly_eq (act := liftAdd) (mapFn := liftAdd) (combine3 := liftAdd) h₁ h₂
    (fun d => (Equiv.addRight (fun α => (((d α).val : ℕ) : ZMod (Q₀ α)))).bijective) hTauLower hτ1
    (by
      convert hQComparison using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) hJZeroEstimate
  have hq4 : ∀ α, (q α : ℝ) * T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) (by positivity)) (hQq α)
  have hMZeroOrOneLe : M = 0 ∨ 1 ≤ M := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · left; simp [M, h0]
    · right
      show (1 : ℝ) ≤ (Fintype.card σ : ℝ)
      exact_mod_cast h0
  have hk := eight_mul_hk_bound_le_low_digit_sum_mul_sqrt hT hMZeroOrOneLe hTauLower hTauLeMInvTPow hS0 hST
  have he0 : 0 ≤ lowDigitSum sc 1 := by unfold lowDigitSum; positivity
  have hsq : Real.sqrt (∑ _α : σ, lowDigitSum sc 1 ^ 2) = lowDigitSum sc 1 * √M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul hMNonneg16, Real.sqrt_sq he0,
      mul_comm]
  have h₀ : Le liftAdd (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) y
      ((2 * δ + 4 * lowDigitSum sc 1) * √M) := by
    refine ZetaTheory.TransferCertificate.le_mono_error2 hc ?_
    rw [hsq]
    nlinarith [hk]
  have hd := ZetaTheory.PrimePowerApproximation.transfer_le hT hσ y hLogQZeroLeTPow J₀ h₀ hq4 hQMulTFourLeQZero J'
  refine ZetaTheory.TransferCertificate.le_mono_error2 hd ?_
  have h6 := six_level_one_le_level_three hT
  have hSqrtMNonneg : 0 ≤ √M := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h6 hSqrtMNonneg]

end ZetaTheory.PrimePowerApproximation
