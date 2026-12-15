/- Reading edition
Counts wraparounds and failures of associativity for modular carry addition, then proves a
triangle inequality for global approximation of scaled stacked approximants with an extra
digit-sum error.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.S.ShiftStabilityOfApproximants

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.CarryAssociativity
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

private theorem card_wrap_le_sq (q p : ℕ) [NeZero q] [NeZero p] :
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

private theorem card_wrap_coord_le {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ}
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
  have hB := card_wrap_le_sq (q α) (p α)
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [hS, hG]
  push_cast
  have hB' : ((Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card : ℝ)
      ≤ p α * p α := by exact_mod_cast hB
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc _ ≤ (p α * p α : ℝ) * k := mul_le_mul_of_nonneg_right hB' hKNonneg
    _ = _ := by field_simp

private theorem card_addCarry_noncomm_le {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ} [∀ α, NeZero (Q α)]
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
        Finset.sum_le_sum fun α _ => card_wrap_coord_le α
    _ = _ := by
        rw [← Finset.sum_mul, hcard]
        push_cast
        ring


variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem error_le_digitSum_sqrt (hT : isAdmissible2 sc) {M τ S : ℝ} (hM : M = 0 ∨ 1 ≤ M) (hTauLower : 0 ≤ τ)
    (hτ : τ ≤ M * (sc.T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    8 * hKBound6 τ S ≤ lowDigitSum sc 1 * √M := by
  have hTLarge11 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTLarge11
  have hOneLeT5 : 1 ≤ sc.T := le_trans (by norm_num) hTLarge11
  have he0 : 0 ≤ lowDigitSum sc 1 := by unfold lowDigitSum; positivity
  have hMNonneg18 : 0 ≤ M := by rcases hM with h | h <;> linarith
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
              Real.mul_rpow hMNonneg18 (by positivity)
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
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)) hMNonneg18
      have hLowDigitSumSqEq : lowDigitSum sc 1 ^ 2 = sc.T ^ (41 / 6 : ℝ) * sc.T ^ (-15 / 2 : ℝ) := by
        unfold lowDigitSum
        rw [← Real.rpow_mul_natCast hTPos4.le, ← Real.rpow_add hTPos4]
        norm_num
      have hTwoFiveSixLeTPow : (256 : ℝ) ≤ sc.T ^ (41 / 6 : ℝ) := by
        calc (256 : ℝ) ≤ sc.T := le_trans (by norm_num) hTLarge11
          _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (41 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      have hp : 0 ≤ sc.T ^ (-15 / 2 : ℝ) := by positivity
      rw [hLowDigitSumSqEq]
      have hMp : 0 ≤ M * sc.T ^ (-15 / 2 : ℝ) := mul_nonneg hMNonneg18 hp
      nlinarith [mul_le_mul_of_nonneg_right hTwoFiveSixLeTPow hMp]
  unfold hKBound6
  have hEightEqSqrtSixtyFour : (8 : ℝ) = √64 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hEightEqSqrtSixtyFour, ← Real.sqrt_mul (by norm_num)]
  calc √(64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) ≤ √(lowDigitSum sc 1 ^ 2 * M) := Real.sqrt_le_sqrt hinner
    _ = lowDigitSum sc 1 * √M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he0]


theorem le_triangle_scaled_stack (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {q₀ Q' q' : ℕ}
    [NeZero q₀] [NeZero Q'] [NeZero q'] (hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q')
    (hQZeroSpec5 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc q₀ (a α))
    (c : ℝ≥0) {η : StructuralData w (σ → ZMod Q')} {y : StructuralData w (σ → ZMod q')} {α₁ β₁ : ℝ}
    (h₁ : Le liftAdd (StructuralData.smul c (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) η α₁) (h₂ : Le liftAdd η y β₁) :
    Le liftAdd (StructuralData.smul c (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) y
      (2 * α₁ + 2 * β₁ + 2 * (c * (lowDigitSum sc 1 * √(Fintype.card σ)))) := by
  have hTLarge11 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTLarge11
  have hOneLeT5 : 1 ≤ sc.T := le_trans (by norm_num) hTLarge11
  set M : ℝ := (Fintype.card σ : ℝ) with hMDef
  set S : ℝ := ∑ _α : σ, Real.log q₀ with hSEq3
  set τ : ℝ := ∑ _α : σ, (q' : ℝ) / Q' with hTauDef2
  have hMNonneg18 : 0 ≤ M := Nat.cast_nonneg _
  have hQPrimePos : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hRatioLeInvTPow : (q' : ℝ) / Q' ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hQPrimePos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ'
  have hTauLower : 0 ≤ τ := Finset.sum_nonneg fun α _ => by positivity
  have hTauLeMInvTPow : τ ≤ M * (sc.T ^ 10)⁻¹ := by
    calc τ ≤ ∑ _α : σ, (sc.T ^ 10)⁻¹ := Finset.sum_le_sum fun α _ => hRatioLeInvTPow
      _ = M * (sc.T ^ 10)⁻¹ := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hτ1 : τ ≤ 1 := by
    refine hTauLeMInvTPow.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc M ≤ sc.T := hσ.trans hTRootLeT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  have hST : S ≤ sc.T := by
    calc S ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => hQZeroSpec5
      _ = M * sc.T ^ (1 / 1000 : ℝ) := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg hTPos4.le _)
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add hTPos4]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hConstantQEstimate := TransferCertificate.asympMonotone_smul3 c (asympMonotone_stack hT hσ (Q := fun _ => q₀) (fun _ => hQZeroSpec5) J (S := S) le_rfl)
  have hRatioEstimate := card_addCarry_noncomm_le (σ := σ) (Q := fun _ => q₀) (q := fun _ => Q') (p := fun _ => q')
  have hc := TransferCertificate.le_compose_of_mostly_eq (act := liftAdd) (mapFn := liftAdd) (combine3 := liftAdd) h₁ h₂
    (fun d => (Equiv.addRight (fun α => (((d α).val : ℕ) : ZMod q₀))).bijective) hTauLower hτ1
    (by
      convert hRatioEstimate using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) hConstantQEstimate
  have hMZeroOrOneLe : M = 0 ∨ 1 ≤ M := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · left; simp [M, h0]
    · right
      show (1 : ℝ) ≤ (Fintype.card σ : ℝ)
      exact_mod_cast h0
  have hk := error_le_digitSum_sqrt hT hMZeroOrOneLe hTauLower hTauLeMInvTPow hS0 hST
  refine TransferCertificate.le_mono_error2 hc ?_
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_le_mul_of_nonneg_left hk hc0]

end ZetaTheory.Full2.CarryAssociativity
