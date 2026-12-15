/- Reading edition
Derives the upper coordinate congruence and exact carry identity for expansion, gives a
coordinate reconstruction criterion, and treats addition without lower overflow.
-/

module

public import P.Zeta.S.ScaledBoxExpansionAndCarryBijections

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

section Char
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  (e : PairDecomposition Pl Rest σ)

theorem scaled_up_dvd_expansion_difference {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (wi : ℤ)
    (X' : Box (e.scaledModuli a q)) (π : Pl) :
    ((a : ℤ) * q (e.up π)) ∣ (a : ℤ) * (((e.ex a wi X' (e.up π)).val : ℤ) + wi * ((e.ex a wi X' (e.lo π)).val : ℤ)) +
      ((e.ex a wi X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ) := by
  have hX : (e.ex a wi X' (e.lo π)).val = e.recoveredLowerValue a X' π := by
    rw [ex_apply_lo, ZMod.val_natCast_of_lt (lower_digit_lt_modulus e ha X' π)]
  have hY : ((e.ex a wi X' (e.up π)).val : ZMod (q (e.up π))) = ((e.recoveredUpperValue a wi X' π : ℤ) : ZMod (q (e.up π))) := by
    rw [ex_apply_up, ZMod.natCast_val, ZMod.cast_id]
  have hY' : (q (e.up π) : ℤ) ∣ ((e.ex a wi X' (e.up π)).val : ℤ) - e.recoveredUpperValue a wi X' π := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using hY.symm
  obtain ⟨k, hk⟩ := hY'
  refine ⟨k, ?_⟩
  rw [hX]
  have hL := Nat.div_add_mod (X' (e.up π)).val a
  unfold PairDecomposition.recoveredUpperValue at hk
  unfold PairDecomposition.recoveredLowerValue at hk ⊢
  generalize (X' (e.up π)).val / a = u at hk hL
  generalize (X' (e.up π)).val % a = r at hk hL ⊢
  rw [← hL]
  push_cast at hk ⊢
  linear_combination (a : ℤ) * hk

end Char

section WeightedIteration
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  (e : PairDecomposition Pl Rest σ)

theorem expand_eq_of_coordinates {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (wi : ℤ)
    (x : Box (e.scaledModuli a q)) (y : Box q)
    (affine_height_linear_forms_le_add_const : ∀ π, x (e.up π) = (((a : ℤ) * (((y (e.up π)).val : ℤ) + wi * ((y (e.lo π)).val : ℤ)) +
      ((y (e.lo π)).val : ℤ) : ℤ) : ZMod (e.scaledModuli a q (e.up π))))
    (hlo : ∀ π, (x (e.lo π)).val = (y (e.lo π)).val / a)
    (auxiliaryBlockCompatibility : ∀ j, (x (e (Sum.inr j))).val = (y (e (Sum.inr j))).val) : e.ex a wi x = y := by
  obtain ⟨x₀, rfl⟩ := (ex_bijective e ha wi).2 y
  congr 1
  have hOneLeA3 : 0 < a := ha.1
  have hxValEq : ∀ α, (x α).val = (x₀ α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, j⟩ | j
    · fin_cases j
      · show (x (e.up π)).val = (x₀ (e.up π)).val
        congr 1
        rw [affine_height_linear_forms_le_add_const π]
        obtain ⟨k, hk⟩ := scaled_up_dvd_expansion_difference e ha wi x₀ π
        have hN : ((e.scaledModuli a q (e.up π) : ℕ) : ℤ) = (a : ℤ) * q (e.up π) := by rw [scaled_modulus_up]; push_cast; ring
        rw [← ZMod.natCast_zmod_val (x₀ (e.up π)),
          show (((x₀ (e.up π)).val : ℕ) : ZMod (e.scaledModuli a q (e.up π))) =
            ((((x₀ (e.up π)).val : ℕ) : ℤ) : ZMod (e.scaledModuli a q (e.up π))) by simp,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
        exact ⟨-k, by linarith⟩
      · show (x (e.lo π)).val = (x₀ (e.lo π)).val
        rw [hlo π, ex_apply_lo, ZMod.val_natCast_of_lt (lower_digit_lt_modulus e ha x₀ π)]
        unfold PairDecomposition.recoveredLowerValue
        rw [Nat.mul_add_div hOneLeA3, Nat.div_eq_of_lt (Nat.mod_lt _ hOneLeA3), add_zero]
    · show (x (e (Sum.inr j))).val = (x₀ (e (Sum.inr j))).val
      rw [auxiliaryBlockCompatibility j, ex_apply_rest]
      exact ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_eq (scaled_modulus_rest e a q j))
  funext α
  exact ZMod.val_injective _ (hxValEq α)

end WeightedIteration

section Sum
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  (e : PairDecomposition Pl Rest σ)

theorem scaled_up_mul_expansion_carry {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (wi : ℤ)
    (c : Box (e.scaledModuli a q)) (π : Pl) :
    (a : ℤ) * q (e.up π) * e.rescalingCarry a wi c π = (a : ℤ) * (((e.ex a wi c (e.up π)).val : ℤ) +
      wi * ((e.ex a wi c (e.lo π)).val : ℤ)) + ((e.ex a wi c (e.lo π)).val : ℤ) - ((c (e.up π)).val : ℤ) := by
  unfold PairDecomposition.rescalingCarry
  rw [mul_comm]
  exact Int.ediv_mul_cancel (scaled_up_dvd_expansion_difference e ha wi c π)

theorem expand_add_of_no_low_overflow {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)]
    [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a q) (hCompatible5 : e.AdmissibleScale a Q) (hQLe18 : ∀ α, q α ≤ Q α) (wi : ℤ)
    (b : Box (e.scaledModuli a Q)) (c : Box (e.scaledModuli a q)) (hno : ∀ π, e.recoveredLowerValue a b π + e.recoveredLowerValue a c π < Q (e.lo π)) :
    e.ex (q := Q) a wi (translateSlot e 0 (fun π => (a : ℤ) * q (e.up π) * e.rescalingCarry a wi c π)
      (translateSlot e 1 (forwardCarry e a b c) (liftAdd b c))) = liftAdd (e.ex a wi b) (e.ex a wi c) := by
  have hOneLeA3 : 0 < a := ha.1
  have hExLoBVal : ∀ π, (e.ex (q := Q) a wi b (e.lo π)).val = e.recoveredLowerValue a b π := fun π => by
    rw [ex_apply_lo, ZMod.val_natCast_of_lt (lower_digit_lt_modulus e hCompatible5 b π)]
  have hExLoCVal : ∀ π, (e.ex (q := q) a wi c (e.lo π)).val = e.recoveredLowerValue a c π := fun π => by
    rw [ex_apply_lo, ZMod.val_natCast_of_lt (lower_digit_lt_modulus e ha c π)]
  have hLoVal : ∀ π, (liftAdd (e.ex (q := Q) a wi b) (e.ex (q := q) a wi c) (e.lo π)).val =
      e.recoveredLowerValue a b π + e.recoveredLowerValue a c π := fun π => by
    unfold liftAdd
    rw [ZMod.val_add, ZMod.val_natCast, hExLoBVal, hExLoCVal, Nat.mod_eq_of_lt ((lower_digit_lt_modulus e ha c π).trans_le (hQLe18 _)),
      Nat.mod_eq_of_lt (hno π)]
  apply expand_eq_of_coordinates e hCompatible5 wi
  · intro π
    set N := e.scaledModuli a Q (e.up π) with hNEq3
    have hN : (N : ℤ) = (a : ℤ) * Q (e.up π) := by rw [hNEq3, scaled_modulus_up]; push_cast; ring
    rw [translate_variable_up, translate_variable_up, if_pos rfl, if_neg (by decide), hLoVal π]
    unfold liftAdd
    have hvc : ((c (e.up π)).val : ZMod N) = ((((c (e.up π)).val : ℕ) : ℤ) : ZMod N) := by simp
    rw [← ZMod.natCast_zmod_val (b (e.up π)), hvc,
      show (((b (e.up π)).val : ℕ) : ZMod N) = ((((b (e.up π)).val : ℕ) : ℤ) : ZMod N) by simp,
      ← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt
      ((ZMod.val_lt (e.ex (q := q) a wi c (e.up π))).trans_le (hQLe18 _))]
    have hCLoSpec := scaled_up_mul_expansion_carry e ha wi c π
    obtain ⟨k₁, hk₁⟩ := scaled_up_dvd_expansion_difference e hCompatible5 wi b π
    rw [hExLoBVal] at hk₁
    rw [hExLoCVal] at hCLoSpec
    rw [hCLoSpec]
    set upperModulus := Q (e.up π)
    set upperValQ := (e.ex (q := Q) a wi b (e.up π)).val
    set upperValSmallQ := (e.ex (q := q) a wi c (e.up π)).val
    have hm : (((upperValQ + upperValSmallQ) % upperModulus : ℕ) : ℤ) = (upperValQ : ℤ) + upperValSmallQ - upperModulus * (((upperValQ + upperValSmallQ) / upperModulus : ℕ) : ℤ) := by
      have := Nat.mod_add_div (upperValQ + upperValSmallQ) upperModulus
      push_cast
      linarith [show ((upperValQ + upperValSmallQ : ℕ) : ℤ) = ((upperValQ + upperValSmallQ) % upperModulus : ℕ) + upperModulus * (((upperValQ + upperValSmallQ) / upperModulus : ℕ) : ℤ) by
        exact_mod_cast this.symm]
    rw [hm]
    refine ⟨k₁ - (((upperValQ + upperValSmallQ) / upperModulus : ℕ) : ℤ), ?_⟩
    push_cast at hk₁ ⊢
    linear_combination hk₁
  · intro π
    have h1 := hno π
    unfold PairDecomposition.recoveredLowerValue at h1
    rw [hLoVal π, translate_variable_lo, translate_variable_lo, if_neg (by decide), if_pos rfl]
    unfold liftAdd forwardCarry PairDecomposition.recoveredLowerValue
    set M := e.scaledModuli a Q (e.lo π) with hMDef
    have hM : Q (e.lo π) = a * M := by
      obtain ⟨m, hm⟩ := hCompatible5.2 π
      rw [hMDef, scaled_modulus_lo, hm, Nat.mul_div_cancel_left _ hOneLeA3]
    have hLoBoundLeM : e.scaledModuli a q (e.lo π) ≤ M := by
      rw [hMDef, scaled_modulus_lo, scaled_modulus_lo]
      exact Nat.div_le_div_right (hQLe18 _)
    set bLoVal := (b (e.lo π)).val
    set cLoVal := (c (e.lo π)).val
    set bUpRem := (b (e.up π)).val % a
    set cUpRem := (c (e.up π)).val % a
    have hcLoValLtM : cLoVal < M := (ZMod.val_lt _).trans_le hLoBoundLeM
    have hsum := Nat.div_add_mod (bUpRem + cUpRem) a
    have hlt : bLoVal + cLoVal + (bUpRem + cUpRem) / a < M := by
      rw [hM] at h1
      by_contra hcon
      push_neg at hcon
      have h2 : a * M ≤ a * (bLoVal + cLoVal + (bUpRem + cUpRem) / a) := Nat.mul_le_mul_left _ hcon
      have e1 : a * (bLoVal + cLoVal + (bUpRem + cUpRem) / a) + (bUpRem + cUpRem) % a = a * bLoVal + bUpRem + (a * cLoVal + cUpRem) := by
        rw [Nat.mul_add, Nat.mul_add, add_assoc, hsum]
        ring
      omega
    rw [Int.cast_natCast]
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hcLoValLtM,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hlt),
      Nat.mod_eq_of_lt hlt]
    have hr : a * bLoVal + bUpRem + (a * cLoVal + cUpRem) = a * (bLoVal + cLoVal + (bUpRem + cUpRem) / a) + (bUpRem + cUpRem) % a := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hr, Nat.mul_add_div hOneLeA3, Nat.div_eq_of_lt (Nat.mod_lt _ hOneLeA3), add_zero]
  · intro j
    rw [translate_variable_rest, translate_variable_rest]
    unfold liftAdd
    rw [ex_apply_rest, ex_apply_rest, ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
      ZMod.val_natCast]
    have hb := (ZMod.val_lt (b (e (Sum.inr j)))).trans_eq (scaled_modulus_rest e a Q j)
    have hc := (ZMod.val_lt (c (e (Sum.inr j)))).trans_eq (scaled_modulus_rest e a q j)
    generalize (b (e (Sum.inr j))).val = vb at hb ⊢
    generalize (c (e (Sum.inr j))).val = flattenMatrix at hc ⊢
    rw [scaled_modulus_rest e a Q j, Nat.mod_eq_of_lt (hc.trans_le (hQLe18 _)), Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (hc.trans_le (hQLe18 _))]

end Sum

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
