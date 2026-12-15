/- Reading edition
Extends asymptotic monotonicity from vanishing weight families to finite sums and derives
an action bound for carry-corrected addition on glued families.
-/

module

public import P.Zeta.E.ExpansionCongruenceAndCarryIdentity
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.E.EntropyAndNinthRootScaleBounds
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.CarryActionTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

section Localization2

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem vanishing_weights_asymp_monotone (hT : PrimePowerApproximation.isAdmissible2 sc) {M : ℕ} [NeZero M] (hMLeT3 : Real.log M ≤ sc.T ^ (1 / 1000 : ℝ))
    {b : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc M b) : AsympMonotone J.toRationalApproximantFamily.toStructuralData sc.T 8 (PrimePowerApproximation.lowDigitSum sc 1) := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hOneLeTRpow : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T :=
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpi := PrimePowerApproximation.asympMonotone_stack (σ := Unit) hT (by simpa using hOneLeTRpow) (Q := fun _ => M) (fun _ => hMLeT3)
    (a := fun _ => b) (fun _ => J) (S := sc.T) (by simpa using hMLeT3.trans hTRootLeT)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod M)).symm
  have hu : ∀ Z : SampleDomain → ZMod M, Uniform2 Z → Uniform2 (f ∘ Z) := fun Z hZNondeg => hZNondeg.comp (TransferCertificate.uniform_fibers_equiv f)
  have hCompMismatchLeTau : prob (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 hCompMismatchLeTau
  have hY : ∀ Z : SampleDomain → ZMod M,
      (StructuralData.stack fun _ : Unit => J.toRationalApproximantFamily.toStructuralData).Y (f ∘ Z) = J.toRationalApproximantFamily.toStructuralData.Y Z := by
    intro Z
    show coneSum Finset.univ (fun α : Unit => J.toRationalApproximantFamily.toStructuralData.Y fun o => (f ∘ Z) o α) = _
    rw [DigitPartitions.finsetBoxSum_eq_single (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

theorem zero_family_asymp_monotone {Γ : Type} [Fintype Γ] (S : ℝ) : AsympMonotone (topPath : StructuralData w Γ) S 0 0 := by
  intro X X' _ _ τ _ _ _
  simp [topPath]

theorem fold_add_asymp_monotone {Γ : Type} [Fintype Γ] {S Λ e : ℝ} (l : List (StructuralData w Γ)) (h : ∀ y ∈ l, AsympMonotone y S Λ e) :
    AsympMonotone (l.foldr add topPath) S (l.length * Λ) (l.length * e) := by
  induction l with
  | nil => simpa using zero_family_asymp_monotone (w := w) (Γ := Γ) S
  | cons y l ih =>
    have h' := asympMonotone_add3 (h y (by simp)) (ih fun z hz => h z (by simp [hz]))
    simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
    convert h' using 1 <;> ring

theorem finite_sum_asymp_monotone {Γ ι : Type} [Fintype Γ] [Fintype ι] {S Λ e : ℝ} (F : ι → StructuralData w Γ)
    (h : ∀ i, AsympMonotone (F i) S Λ e) : AsympMonotone (sumFamilies F) S (Fintype.card ι * Λ) (Fintype.card ι * e) := by
  have := fold_add_asymp_monotone (Finset.univ.toList.map F) (fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact h i)
  simpa [sumFamilies, Finset.length_toList] using this

end Localization2

theorem glued_carry_corrected_action_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] [Fintype Rest] {e : PairDecomposition Pl Rest σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a q) (hCompatible5 : e.AdmissibleScale a Q)
    (hALeTwo2 : a ≤ 2) (hT : PrimePowerApproximation.isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLogWidthLe : ∀ α, Real.log (e.scaledModuli a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (wi : ℤ)
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α))
    (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π))) {y : StructuralData w (Box (e.scaledModuli a q))} {δ : ℝ}
    (h : Le (fun b c => translateSlot e 0 (fun π => -((a : ℤ) * q (e.up π) * e.rescalingCarry a wi c π))
        ((Equiv.ofBijective _ (ex_bijective e hCompatible5 wi)).symm (liftAdd (e.ex a wi b) (e.ex a wi c))))
      (gluedFamily e hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)) y δ) :
    Le (fun b c => translateSlot e 1 (forwardCarry e a b c) (liftAdd b c))
      (gluedFamily e hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)) y
      (δ + PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  obtain ⟨y, hy0, hFiftyOneLeY, hYNinthPower, hMean, hLowDigitSumAux⟩ := exists_ninth_root_scale_two sc hT
  have hSmallQLeQ : ∀ α, q α ≤ Q α := fun α => by
    have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
    have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
    exact_mod_cast this
  have ha0 : 0 < a := ha.1
  have hcard : (Fintype.card σ : ℝ) = 2 * Fintype.card Pl + Fintype.card Rest := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    rw [← this]; push_cast; ring
  have hM : AsympMonotone (gluedFamily e hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)) sc.T
      (Fintype.card Pl * (8 + 8) + Fintype.card Rest * 8)
      (Fintype.card Pl * (PrimePowerApproximation.lowDigitSum sc 1 + PrimePowerApproximation.lowDigitSum sc 1) + Fintype.card Rest * PrimePowerApproximation.lowDigitSum sc 1) :=
    asympMonotone_add3 (finite_sum_asymp_monotone _ fun π => asympMonotone_add3 (asympMonotone_comap _ (vanishing_weights_asymp_monotone hT (hLogWidthLe _) (J' (e.up π))))
        (asympMonotone_comap _ (vanishing_weights_asymp_monotone hT (hLogQBound4 _) (hVanishing π))))
      (finite_sum_asymp_monotone _ fun i => asympMonotone_comap _ (vanishing_weights_asymp_monotone hT (hLogWidthLe _) (J' (e (Sum.inr i)))))
  have hBoxAddOfLowerLt : ∀ (b : Box (e.scaledModuli a Q)) (c : Box (e.scaledModuli a q)), (∀ π, e.recoveredLowerValue a b π + e.recoveredLowerValue a c π < Q (e.lo π)) →
      translateSlot e 1 (forwardCarry e a b c) (liftAdd b c) =
        translateSlot e 0 (fun π => -((a : ℤ) * q (e.up π) * e.rescalingCarry a wi c π))
          ((Equiv.ofBijective _ (ex_bijective e hCompatible5 wi)).symm (liftAdd (e.ex a wi b) (e.ex a wi c))) := by
    intro b c hno
    have hs := expand_add_of_no_low_overflow e ha hCompatible5 hSmallQLeQ wi b c hno
    rw [(Equiv.symm_apply_eq (Equiv.ofBijective _ (ex_bijective e hCompatible5 wi))).2 hs.symm, translate_variable_add]
    have h0 : ((fun π => (a : ℤ) * q (e.up π) * e.rescalingCarry a wi c π) +
        fun π => -((a : ℤ) * q (e.up π) * e.rescalingCarry a wi c π)) = 0 := by
      funext π; simp
    rw [h0, translate_variable_zero]
  have hLowerFilterBound : ∀ π, ((Finset.univ.filter fun b : Box (e.scaledModuli a Q) =>
      Q (e.lo π) < e.recoveredLowerValue a b π + q (e.lo π)).card : ℝ) ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.scaledModuli a Q)) := by
    intro π
    obtain ⟨M', hM'⟩ := hCompatible5.2 π
    obtain ⟨n', hn'⟩ := ha.2 π
    have hmM : e.scaledModuli a Q (e.lo π) = M' := by rw [scaled_modulus_lo e a Q π, hM', Nat.mul_div_cancel_left _ ha0]
    have hNPrimeLeMPrime : n' ≤ M' := by
      have := hSmallQLeQ (e.lo π); rw [hM', hn'] at this; exact Nat.le_of_mul_le_mul_left this ha0
    set V := (Finset.univ.filter fun v : ZMod (e.scaledModuli a Q (e.lo π)) => M' - n' ≤ v.val) with hV
    have hsub : (Finset.univ.filter fun b : Box (e.scaledModuli a Q) => Q (e.lo π) < e.recoveredLowerValue a b π + q (e.lo π)) ⊆
        Finset.univ.filter fun b : Box (e.scaledModuli a Q) => b (e.lo π) ∈ V := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV] at hb ⊢
      unfold PairDecomposition.recoveredLowerValue at hb
      rw [hM', hn'] at hb
      have hr : (b (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hlt : a * M' < a * ((b (e.lo π)).val + 1 + n') := by nlinarith
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have hLowerFiberCard : ∀ v : ZMod (e.scaledModuli a Q (e.lo π)),
        (Finset.univ.filter fun b : Box (e.scaledModuli a Q) => b (e.lo π) = v).card * e.scaledModuli a Q (e.lo π) =
          Fintype.card (Box (e.scaledModuli a Q)) := by
      intro v
      have := proj_balanced (Q := e.scaledModuli a Q) (e.lo π) v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at this
      exact this
    have hLowerPreimageCard : (Finset.univ.filter fun b : Box (e.scaledModuli a Q) => b (e.lo π) ∈ V).card * e.scaledModuli a Q (e.lo π) =
        V.card * Fintype.card (Box (e.scaledModuli a Q)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Box (e.scaledModuli a Q) => b (e.lo π)) (t := V)
        (s := Finset.univ.filter fun b : Box (e.scaledModuli a Q) => b (e.lo π) ∈ V)
        (by intro b hb; simpa using hb), Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => Fintype.card (Box (e.scaledModuli a Q))) (fun v hWitness => by
        rw [← hLowerFiberCard v]
        congr 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hWitness, h⟩⟩)]
      simp
    have hVc : V.card ≤ n' := by
      have := Finset.card_le_card_of_injOn (fun v : ZMod (e.scaledModuli a Q (e.lo π)) => v.val) (s := V)
        (t := Finset.Ico (M' - n') M')
        (by
          intro v hWitness
          simp only [hV, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.mem_coe] at hWitness
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe, Finset.mem_Ico]
          exact ⟨hWitness, by rw [← hmM]; exact ZMod.val_lt v⟩)
        (by intro v _ v' _ h; exact ZMod.val_injective _ h)
      simpa [Nat.card_Ico, Nat.sub_sub_self hNPrimeLeMPrime] using this
    have hMPrimePos : (0 : ℝ) < M' := by rw [← hmM]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hTTenthPos : (0 : ℝ) < sc.T ^ 10 := by rw [← hYNinthPower]; positivity
    have hQLowerIndex := hQ (e.lo π)
    rw [hn', hM'] at hQLowerIndex
    push_cast at hQLowerIndex
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
    have hNPrimeMulTPowLeMPrime : (n' : ℝ) * sc.T ^ 10 ≤ M' := le_of_mul_le_mul_left (by linarith [hQLowerIndex]) ha'
    calc ((Finset.univ.filter fun b : Box (e.scaledModuli a Q) => Q (e.lo π) < e.recoveredLowerValue a b π + q (e.lo π)).card : ℝ)
        ≤ (Finset.univ.filter fun b : Box (e.scaledModuli a Q) => b (e.lo π) ∈ V).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = V.card * Fintype.card (Box (e.scaledModuli a Q)) / M' := by
          rw [eq_div_iff hMPrimePos.ne', ← hmM]; exact_mod_cast hLowerPreimageCard
      _ ≤ n' * Fintype.card (Box (e.scaledModuli a Q)) / M' := by gcongr
      _ ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.scaledModuli a Q)) := by
          rw [div_le_iff₀ hMPrimePos]
          calc (n' : ℝ) * Fintype.card (Box (e.scaledModuli a Q))
              = ((n' : ℝ) * sc.T ^ 10) * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.scaledModuli a Q)) := by
                rw [mul_assoc (n' : ℝ) (sc.T ^ 10), mul_inv_cancel₀ hTTenthPos.ne', mul_one]
            _ ≤ M' * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.scaledModuli a Q)) := by gcongr
            _ = (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.scaledModuli a Q)) * M' := by ring
  have hPl : (Fintype.card Pl : ℝ) ≤ y := by
    have h1 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
      rw [hcard]; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (Fintype.card Rest) : (0 : ℝ) ≤ _)]
    linarith [hσ, hMean]
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hCardInvBound : (Fintype.card Pl : ℝ) * (sc.T ^ 10)⁻¹ ≤ (y⁻¹) ^ 88 := by
    rw [← hYNinthPower, ← pow_mul, inv_pow]
    calc (Fintype.card Pl : ℝ) * (y ^ (9 * 10))⁻¹ ≤ y * (y ^ (9 * 10))⁻¹ := by gcongr
      _ = (y ^ 88)⁻¹ * y⁻¹ := by field_simp
      _ ≤ (y ^ 88)⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hy1
      _ = (y ^ 88)⁻¹ := mul_one _
  have hτ1 : (y⁻¹) ^ 88 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hy0.le) (inv_le_one_of_one_le₀ hy1)
  refine le_mono_error2 (le_of_action_mostly_eq (act' := fun b c => translateSlot e 1 (forwardCarry e a b c) (liftAdd b c)) (τ := (y⁻¹) ^ 88)
    h (fun c => carry_corrected_add_bijective e c) (by positivity) hτ1 ?_ hM) ?_
  · calc _ ≤ ((Finset.univ.biUnion fun π : Pl => (Finset.univ.filter fun b : Box (e.scaledModuli a Q) =>
            Q (e.lo π) < e.recoveredLowerValue a b π + q (e.lo π)) ×ˢ (Finset.univ : Finset (Box (e.scaledModuli a q)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter,
              and_true]
            by_contra hcon
            push_neg at hcon
            apply hp
            rw [hBoxAddOfLowerLt p.1 p.2 fun π => by
              have h1 := hcon π
              have h2 := lower_digit_lt_modulus e ha p.2 π
              omega]
            simp only [Nat.cast_mul])
      _ ≤ ∑ π : Pl, (((Finset.univ.filter fun b : Box (e.scaledModuli a Q) =>
            Q (e.lo π) < e.recoveredLowerValue a b π + q (e.lo π)).card : ℝ) * Fintype.card (Box (e.scaledModuli a q))) := by
          have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun π : Pl =>
            (Finset.univ.filter fun b : Box (e.scaledModuli a Q) => Q (e.lo π) < e.recoveredLowerValue a b π + q (e.lo π)) ×ˢ
              (Finset.univ : Finset (Box (e.scaledModuli a q))))
          simp only [Finset.card_product, Finset.card_univ] at h
          exact_mod_cast h
      _ ≤ ∑ place4 : Pl, (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.scaledModuli a Q)) * Fintype.card (Box (e.scaledModuli a q)) := by
          gcongr with π
          exact hLowerFilterBound π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ *
            (Fintype.card (Box (e.scaledModuli a Q)) * Fintype.card (Box (e.scaledModuli a q))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (y⁻¹) ^ 88 * (Fintype.card (Box (e.scaledModuli a Q)) * Fintype.card (Box (e.scaledModuli a q))) := by
          gcongr
  · set m : ℝ := ((Fintype.card σ : ℕ) : ℝ) with hmEq2
    set z : ℝ := y⁻¹ with hzDef
    have hZNonneg : 0 ≤ z := inv_nonneg.2 hy0.le
    have hzy : z * y = 1 := inv_mul_cancel₀ hy0.ne'
    have hZLeInvFiftyOne : z ≤ 1 / 51 := by rw [hzDef, one_div]; exact inv_anti₀ (by norm_num) hFiftyOneLeY
    have hLowDigitSumOneEqZCube : PrimePowerApproximation.lowDigitSum sc 1 = z ^ 3 := by
      unfold PrimePowerApproximation.lowDigitSum
      rw [← hYNinthPower, ← Real.rpow_natCast y 9, ← Real.rpow_mul hy0.le,
        show ((9 : ℕ) : ℝ) * -((1 / 3 : ℝ) ^ 1) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hy0.le, Real.rpow_natCast, hzDef, inv_pow]
    have hκ : hKBound6 (z ^ 88) sc.T ≤ 2 * z ^ 33 := by
      have hZPowRpowEq : (z ^ 88) ^ ((3 : ℝ) / 4) = z ^ 66 := by
        rw [← Real.rpow_natCast z 88, ← Real.rpow_mul hZNonneg,
          show ((88 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hZPowMulTLe : z ^ 88 * sc.T ≤ z ^ 66 := by
        rw [← hYNinthPower]
        have hZPowMulYNinthEq : z ^ 88 * y ^ 9 = z ^ 79 := by
          rw [show z ^ 88 = z ^ 79 * z ^ 9 by ring, mul_assoc, ← mul_pow, hzy, one_pow, mul_one]
        rw [hZPowMulYNinthEq]
        exact pow_le_pow_of_le_one hZNonneg (by linarith) (by norm_num)
      unfold hKBound6
      rw [hZPowRpowEq]
      calc Real.sqrt (3 * z ^ 66 + z ^ 88 * sc.T) ≤ Real.sqrt ((2 * z ^ 33) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hZPowMulTLe, pow_nonneg hZNonneg 66])
        _ = 2 * z ^ 33 := Real.sqrt_sq (by positivity)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hMLeY : m ≤ y := hσ.trans hMean
    have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have hSqrtMSq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have hsy : Real.sqrt m ≤ y :=
      calc Real.sqrt m ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_sq hy0.le
    have hPow33Le : z ^ 33 ≤ z ^ 3 / 51 := by
      have hZPowThirtyLeZ : z ^ 30 ≤ z := by
        simpa using pow_le_pow_of_le_one hZNonneg (by linarith) (by norm_num : 1 ≤ 30)
      calc z ^ 33 = z ^ 30 * z ^ 3 := by ring
        _ ≤ z * z ^ 3 := by gcongr
        _ ≤ (1 / 51) * z ^ 3 := by gcongr
        _ = z ^ 3 / 51 := by ring
    have hScaledSqrtTermLeMZCube : 8 * m * hKBound6 (z ^ 88) sc.T ≤ m * z ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 8 * m)
      have h2 : m * z ^ 33 ≤ m * (z ^ 3 / 51) := mul_le_mul_of_nonneg_left hPow33Le hm0
      have h3 : 0 ≤ m * z ^ 3 := by positivity
      nlinarith [h1, h2, h3]
    have hfin : 2 * (m * z ^ 3) ≤ z * Real.sqrt m := by
      have hMZCubeEqSqrtMSqZCube : m * z ^ 3 = Real.sqrt m ^ 2 * z ^ 3 := by rw [hSqrtMSq]
      have h1 : Real.sqrt m ^ 2 * z ^ 3 ≤ Real.sqrt m * y * z ^ 3 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hs0) (pow_nonneg hZNonneg 3)
        nlinarith [this]
      have h2 : Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 := by
        rw [show Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 * (z * y) by ring, hzy, mul_one]
      have h3 : 2 * (Real.sqrt m * z ^ 2) ≤ z * Real.sqrt m := by
        nlinarith [mul_nonneg (mul_nonneg hs0 hZNonneg) (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
      linarith [hMZCubeEqSqrtMSqZCube, h1, h2, h3]
    have hWeightedLowDigitSumEq : (Fintype.card Pl : ℝ) * (PrimePowerApproximation.lowDigitSum sc 1 + PrimePowerApproximation.lowDigitSum sc 1) + Fintype.card Rest * PrimePowerApproximation.lowDigitSum sc 1 =
        m * z ^ 3 := by rw [hLowDigitSumOneEqZCube, hcard]; ring
    have hWeightedSqrtTermEq : ((Fintype.card Pl : ℝ) * (8 + 8) + Fintype.card Rest * 8) * hKBound6 (z ^ 88) sc.T =
        8 * m * hKBound6 (z ^ 88) sc.T := by rw [hcard]; ring
    have hLowDigitSumTwoMulSqrtM : PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt m = z * Real.sqrt m := by rw [hLowDigitSumAux]
    linarith [hWeightedLowDigitSumEq, hWeightedSqrtTermEq, hScaledSqrtTermLeMZCube, hfin, hLowDigitSumTwoMulSqrtM]

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.CarryActionTransfer
