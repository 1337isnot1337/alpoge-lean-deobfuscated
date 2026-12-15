/- Reading edition
Proves monotonicity of the shift-comparison relation in its error and asymptotic
monotonicity of lifted families. Combining these with wraparound counting gives an
exponent making approximants with dominated weights comparable at level two.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.L.LevelOneShiftComparison
public import P.Zeta.F.FineToCoarseFamilyComparison
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.A.ActionTransferLemmas
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ShiftComparison3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

private theorem le_mono_error {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : StructuralData w Γ}
    {y : StructuralData w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X hX2 => (h.2 A X hX2).trans hδ⟩

private theorem asymp_monotone_of_vanishing_weights (hT : isAdmissible2 sc) {Q : ℕ} [NeZero Q] (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc Q a) : TransferCertificate.AsympMonotone J.toRationalApproximantFamily.toStructuralData (Real.log Q) 8 (lowDigitSum sc 1) := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by linarith [sc.hundred_le_T]) (by norm_num)
  have hpi := asympMonotone_stack (σ := Unit) hT (by simpa using hOneLeT5) (Q := fun _ => Q) (fun _ => hLogQBound4)
    (a := fun _ => a) (fun _ => J) (S := Real.log Q) (by simp)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod Q)).symm
  have hu : ∀ Z : SampleDomain → ZMod Q, Uniform2 Z → Uniform2 (f ∘ Z) := fun Z hZNondeg => hZNondeg.comp (uniform_fibers_equiv f)
  have hCompMismatchLeTau : prob (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 hCompMismatchLeTau
  have hY : ∀ Z : SampleDomain → ZMod Q,
      (StructuralData.stack fun _ : Unit => J.toRationalApproximantFamily.toStructuralData).Y (f ∘ Z) = J.toRationalApproximantFamily.toStructuralData.Y Z := by
    intro Z
    show coneSum Finset.univ (fun α : Unit => J.toRationalApproximantFamily.toStructuralData.Y fun o => (f ∘ Z) o α) = _
    rw [DigitPartitions.finsetBoxSum_eq_single (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

private theorem balanced_modular_translation (Q q : ℕ) [NeZero Q] [NeZero q] :
    isBalancedMap (fun p : ZMod Q × ZMod q => addLiftedResidue Q q p.1 p.2) := by
  intro c
  let e : {p : ZMod Q × ZMod q // addLiftedResidue Q q p.1 p.2 = c} ≃ ZMod q :=
    { toFun := fun p => p.1.2
      invFun := fun A => ⟨(c - ((A.val : ℕ) : ZMod Q), A), by simp [addLiftedResidue]⟩
      left_inv := by
        rintro ⟨⟨B, A⟩, h⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; simp [addLiftedResidue]
      right_inv := fun A => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private theorem card_filter_action_assoc_failure_le {Q q q' : ℕ} [NeZero Q] [NeZero q] [NeZero q'] (hqScaledLe : q' ≤ q) :
    ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        addLiftedResidue Q q' (addLiftedResidue Q q p.1 p.2.1) p.2.2 ≠ addLiftedResidue Q q p.1 (addLiftedResidue q q' p.2.1 p.2.2)).card : ℝ) ≤
      ((q' : ℝ) / q) * (Fintype.card (ZMod Q) * Fintype.card (ZMod q) * Fintype.card (ZMod q')) := by
  have hsub : (Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        addLiftedResidue Q q' (addLiftedResidue Q q p.1 p.2.1) p.2.2 ≠ addLiftedResidue Q q p.1 (addLiftedResidue q q' p.2.1 p.2.2)) ⊆
      (Finset.univ : Finset (ZMod Q)) ×ˢ ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q') ×ˢ
        (Finset.univ : Finset (ZMod q'))) := by
    rintro ⟨B, A, d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    by_contra hlt
    apply hp
    have hd : d.val < q' := ZMod.val_lt d
    have hCastValEq : (((d.val : ℕ) : ZMod q)).val = d.val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (A + ((d.val : ℕ) : ZMod q)).val = A.val + d.val := by
      rw [ZMod.val_add_of_lt (by rw [hCastValEq]; omega), hCastValEq]
    simp only [addLiftedResidue, hsum]
    push_cast; ring
  have hA : (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ q' := by
    calc (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ (Finset.Ico (q - q') q).card := by
          refine Finset.card_le_card_of_injOn (fun A => A.val) ?_ ?_
          · intro A hA
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            simp only [Finset.mem_coe, Finset.mem_Ico]
            have := ZMod.val_lt A
            omega
          · intro A _ A' _ h; exact ZMod.val_injective q h
      _ = q' := by simp only [Nat.card_Ico]; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at hc
  simp only [ZMod.card] at hc ⊢
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc' : ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        addLiftedResidue Q q' (addLiftedResidue Q q p.1 p.2.1) p.2.2 ≠ addLiftedResidue Q q p.1 (addLiftedResidue q q' p.2.1 p.2.2)).card : ℝ) ≤
      (Q : ℝ) * (q' * q') := by
    have h2 : Q * ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card * q') ≤ Q * (q' * q') :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    exact_mod_cast hc.trans h2
  calc _ ≤ (Q : ℝ) * (q' * q') := hc'
    _ = (q' : ℝ) / q * (Q * q * q') := by field_simp

private theorem transfer_error_le_low_digit_sum (hT : isAdmissible2 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-20 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    lowDigitSum sc 1 + 2 * (1 / sc.T) + lowDigitSum sc 1 + 8 * hKBound6 τ S ≤ lowDigitSum sc 2 := by
  have hTenPowNineLe : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTenPowNineLe
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTenPowNineLe
  have hTauThreeQuartersLe : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-3 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-20 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ (by norm_num)
      _ = sc.T ^ (-15 : ℝ) := by rw [← Real.rpow_mul hTPos.le]; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hTauMulSLe : τ * S ≤ sc.T ^ (-3 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul hτ hS hS0 (Real.rpow_nonneg hTPos.le _)
      _ = sc.T ^ (-19 : ℝ) := by rw [← Real.rpow_add_one hTPos.ne']; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hNegThreePowEq : sc.T ^ (-3 : ℝ) = 1 / sc.T ^ 3 := by
    rw [Real.rpow_neg hTPos.le, one_div]; norm_num
  have hk : hKBound6 τ S ≤ 1 / sc.T := by
    unfold hKBound6
    rw [show 1 / sc.T = √((1 / sc.T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [hNegThreePowEq] at hTauThreeQuartersLe hTauMulSLe
    have h4 : 4 * (1 / sc.T ^ 3) ≤ (1 / sc.T) ^ 2 := by
      have hTSqPos : 0 < sc.T ^ 2 := by positivity
      have hTCubeEq : sc.T ^ 3 = sc.T * sc.T ^ 2 := by ring
      rw [div_pow, one_pow, hTCubeEq, mul_one_div, div_le_div_iff₀ (by positivity) hTSqPos]
      nlinarith
    linarith
  have h32 := ShiftLevelOne.thirty_two_div_T_le_level_one hT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 9 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hTPos _
  have hTEqUPowNine : sc.T = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hLowDigitSumOneEq : lowDigitSum sc 1 = (u ^ 3)⁻¹ := by
    unfold lowDigitSum
    rw [pow_one, Real.rpow_neg hTPos.le, hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hLowDigitSumTwoEq : lowDigitSum sc 2 = u⁻¹ := by
    unfold lowDigitSum
    rw [Real.rpow_neg hTPos.le, hu]; norm_num
  have hTenLeU : 10 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 9 < 10 ^ 9 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [hTEqUPowNine] at hTenPowNineLe
    exact (not_le.2 hlt) hTenPowNineLe
  have h3 : 3 * lowDigitSum sc 1 ≤ lowDigitSum sc 2 := by
    have hu2 : (3 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3 : 3 * u ≤ u ^ 3 := by nlinarith
    rw [hLowDigitSumOneEq, hLowDigitSumTwoEq, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hu0]
    linarith
  have hLowDigitSumOneNonneg : 0 ≤ lowDigitSum sc 1 := by rw [hLowDigitSumOneEq]; positivity
  have hInvSumLeLowDigitSum : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ lowDigitSum sc 1 := by
    have : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ 32 / sc.T := by
      rw [div_eq_mul_one_div 32]; nlinarith [one_div_pos.2 hTPos]
    linarith
  nlinarith

theorem exists_exponent_le_approximants : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.VanishingWeights sc Q a)
    (_J' : w.VanishingWeights sc Q b) {Q₂ : ℕ} [NeZero Q₂] (hZetaAux : w.VanishingWeights sc Q₂ a) {ζ : CellStableFamily w sc q a} {ζ' : CellStableFamily w sc q' b}, CellApproximationBounds ζ → CellApproximationBounds ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → isAdmissible2 sc →
    Le (addLiftedResidue q q') ζ.toStructuralData ζ'.toStructuralData (lowDigitSum sc 2) := by
  refine ⟨20, ?_⟩
  intro w sc a b hab q q' Q _ _ _ J J' Q₂ _ J₂ ζ ζ' hζ hζ' hqScaledLe hqLeQ hqPrimeScale hLogQTwoLe hLogQBound4 hT
  have hTenPowNineLe : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTenPowNineLe
  have hTPos : 0 < sc.T := by linarith
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hOneLeTPowTwenty : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ hOneLeT5
  have hTPowTenLeTwenty : sc.T ^ 10 ≤ sc.T ^ 20 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hQPrimeCastLe : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hqPrimePos.le hOneLeTPowTwenty) hqScaledLe
  have hQPrimeLe : q' ≤ q := by exact_mod_cast hQPrimeCastLe
  have hqPrimeMulTPowTenLeQ : (q' : ℝ) * sc.T ^ 10 ≤ Q := by
    have h1 : (q' : ℝ) * sc.T ^ 10 ≤ q' * sc.T ^ 20 := mul_le_mul_of_nonneg_left hTPowTenLeTwenty hqPrimePos.le
    have h2 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right hQNonneg2.le (one_le_pow₀ hOneLeT5)
    linarith
  have hTEstimate := ScaleConstantBounds.ten_pow_thousandth_le_T hT
  have hr0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hLogQLeHalfT : Real.log Q ≤ sc.T / 2 := by linarith
  have hle : Le (addLiftedResidue Q q') J.toRationalApproximantFamily.toStructuralData ζ'.toStructuralData (lowDigitSum sc 1) :=
    RefinementComparison.le_coarse_of_fine_family hab J J' hqPrimeScale hLogQTwoLe J₂ hζ' hqPrimeMulTPowTenLeQ hLogQBound4 hT
  have hBijectiveLeft : ∀ d : ZMod q', Function.Bijective fun A : ZMod q => addLiftedResidue q q' A d :=
    fun d => (Equiv.addRight (((d.val : ℕ) : ZMod q))).bijective
  have hTransferCertificate : TransferCertificate.ControlledApprox (TransferCertificate.reweight 1 Prod.fst
      (TransferCertificate.comap2 (fun p : ZMod Q × ZMod q => addLiftedResidue Q q p.1 p.2) (balanced_modular_translation Q q) J.toRationalApproximantFamily.toStructuralData))
      (TransferCertificate.reweight 1 Prod.fst (TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced ζ.toStructuralData)) (1 / sc.T) := by
    intro P hP
    have hP' : Uniform2 fun o => ((P o).1, (P o).2) := hP
    have h := ζ.cell Q hqLeQ hLogQLeHalfT J (fun o => (P o).1) (fun o => (P o).2) hP'
    have hPointwiseMapEq : shift2 (fun o => (P o).1) (lift2 fun o => (P o).2) = fun o => addLiftedResidue Q q (P o).1 (P o).2 := by
      funext o; simp [addLiftedResidue, shift2, lift2]
    rw [hPointwiseMapEq] at h
    show dist (J.toRationalApproximantFamily.toStructuralData.Y (fun o => addLiftedResidue Q q (P o).1 (P o).2) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (P o).1))
      (ζ.toStructuralData.Y (fun o => (P o).2) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => (P o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have hJEstimate := asymp_monotone_of_vanishing_weights hT hLogQBound4 J
  have hQEstimate := card_filter_action_assoc_failure_le (Q := Q) hQPrimeLe
  have hτ1 : (q' : ℝ) / q ≤ 1 := by rw [div_le_one hQNonneg2]; exact hQPrimeCastLe
  have hd := TransferCertificate.transfer_le hBijectiveLeft (balanced_modular_translation Q q) 1 hTransferCertificate hJEstimate (div_nonneg hqPrimePos.le hQNonneg2.le) hτ1
    (by convert hQEstimate using 3; ext p; simp) hle
  refine le_mono_error hd (transfer_error_le_low_digit_sum hT (div_nonneg hqPrimePos.le hQNonneg2.le) ?_ ?_ ?_)
  · rw [show sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ by rw [Real.rpow_neg hTPos.le]; norm_cast]
    rw [div_le_iff₀ hQNonneg2, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  · linarith

end ZetaTheory.PrimePowerApproximation.ShiftComparison3
