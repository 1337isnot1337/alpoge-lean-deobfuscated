/- Reading edition
Proves that admissible scaling preserves the modulus product, establishes bijectivity of
expansion and carry correction, and describes their coordinate behavior.
-/

module

public import P.Zeta.A.ActionReweightingAndCarryDefinitions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

section Change
variable {σ Pl Rest : Type} (e : PairDecomposition Pl Rest σ)

theorem scaled_modulus_up (a : ℕ) (q : σ → ℕ) (π : Pl) : e.scaledModuli a q (e.up π) = a * q (e.up π) := by
  simp [PairDecomposition.scaledModuli, PairDecomposition.up]

theorem scaled_modulus_lo (a : ℕ) (q : σ → ℕ) (π : Pl) : e.scaledModuli a q (e.lo π) = q (e.lo π) / a := by
  simp [PairDecomposition.scaledModuli, PairDecomposition.lo]

theorem scaled_modulus_rest (a : ℕ) (q : σ → ℕ) (i : Rest) : e.scaledModuli a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp [PairDecomposition.scaledModuli]

theorem ex_apply_up {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.recoveredUpperValue a w X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [PairDecomposition.ex, PairDecomposition.up]

theorem ex_apply_lo {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.recoveredLowerValue a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [PairDecomposition.ex, PairDecomposition.lo]

theorem ex_apply_rest {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) (i : Rest) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp [PairDecomposition.ex]

end Change

section ScaleEstimates4
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  (e : PairDecomposition Pl Rest σ)

theorem lower_digit_lt_modulus {q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (X' : Box (e.scaledModuli a q)) (π : Pl) :
    e.recoveredLowerValue a X' π < q (e.lo π) := by
  obtain ⟨hOneLeA3, hExistsM⟩ := ha
  obtain ⟨m, hm⟩ := hExistsM π
  have h1 := (ZMod.val_lt (X' (e.lo π))).trans_eq (scaled_modulus_lo e a q π)
  rw [hm, Nat.mul_div_cancel_left _ (by omega)] at h1
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by omega)
  unfold PairDecomposition.recoveredLowerValue
  rw [hm]
  nlinarith

theorem ex_injective2 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q)
    (wi : ℤ) : Function.Injective (e.ex (q := q) a wi) := by
  intro X' X'' h
  have hlo : ∀ π, e.recoveredLowerValue a X' π = e.recoveredLowerValue a X'' π := by
    intro π
    have h1 := congrFun h (e.lo π)
    rw [ex_apply_lo, ex_apply_lo] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (lower_digit_lt_modulus e ha X' π), ZMod.val_natCast_of_lt (lower_digit_lt_modulus e ha X'' π)] at h2
  have hOneLeA3 : 0 < a := ha.1
  have hsplit : ∀ π, (X' (e.lo π)).val = (X'' (e.lo π)).val ∧
      (X' (e.up π)).val % a = (X'' (e.up π)).val % a := by
    intro π
    have h1 := hlo π
    unfold PairDecomposition.recoveredLowerValue at h1
    have r1 : (X' (e.up π)).val % a < a := Nat.mod_lt _ hOneLeA3
    have r2 : (X'' (e.up π)).val % a < a := Nat.mod_lt _ hOneLeA3
    have d1 := congrArg (· / a) h1
    have m1 := congrArg (· % a) h1
    rw [Nat.mul_add_div hOneLeA3, Nat.mul_add_div hOneLeA3, Nat.div_eq_of_lt r1, Nat.div_eq_of_lt r2] at d1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod] at m1
    exact ⟨by simpa using d1, m1⟩
  have hXValsEq : ∀ α, (X' α).val = (X'' α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, i⟩ | i
    · fin_cases i
      ·
        have hu : e (Sum.inl (π, 0)) = e.up π := rfl
        have h1 := congrFun h (e.up π)
        rw [ex_apply_up, ex_apply_up] at h1
        have h2 := (ZMod.intCast_eq_intCast_iff' _ _ _).mp h1
        have hlt : ∀ X : Box (e.scaledModuli a q), (X (e.up π)).val / a < q (e.up π) := by
          intro X
          have := (ZMod.val_lt (X (e.up π))).trans_eq (scaled_modulus_up e a q π)
          exact Nat.div_lt_of_lt_mul this
        have hq : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        unfold PairDecomposition.recoveredUpperValue at h2
        rw [(hsplit π).1, hlo π] at h2
        have h3 : (((X' (e.up π)).val / a : ℕ) : ℤ) = (((X'' (e.up π)).val / a : ℕ) : ℤ) := by
          rw [sub_sub, sub_sub] at h2
          have h5 := (show Int.ModEq _ _ _ from h2).add_right (((X'' (e.lo π)).val : ℤ) + wi * ((e.recoveredLowerValue a X'' π : ℕ) : ℤ))
          rw [sub_add_cancel, sub_add_cancel] at h5
          unfold Int.ModEq at h5
          have l1 := hlt X'
          have hLogRatioLe6 := hlt X''
          rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hLogRatioLe6)] at h5
        have h4 : (X' (e.up π)).val / a = (X'' (e.up π)).val / a := by exact_mod_cast h3
        show (X' (e.up π)).val = (X'' (e.up π)).val
        rw [← Nat.div_add_mod (X' (e.up π)).val a, ← Nat.div_add_mod (X'' (e.up π)).val a, h4, (hsplit π).2]
      · exact (hsplit π).1
    · have h1 := congrFun h (e (Sum.inr i))
      rw [ex_apply_rest, ex_apply_rest] at h1
      have h2 := congrArg ZMod.val h1
      have l1 := (ZMod.val_lt (X' (e (Sum.inr i)))).trans_eq (scaled_modulus_rest e a q i)
      have hLogRatioLe6 := (ZMod.val_lt (X'' (e (Sum.inr i)))).trans_eq (scaled_modulus_rest e a q i)
      rwa [ZMod.val_natCast_of_lt l1, ZMod.val_natCast_of_lt hLogRatioLe6] at h2
  funext α
  exact ZMod.val_injective _ (hXValsEq α)

end ScaleEstimates4

section ParameterBounds2
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  (e : PairDecomposition Pl Rest σ)

theorem prod_scaled_modulus_eq {q : σ → ℕ} {a : ℕ} (ha : e.AdmissibleScale a q) : ∏ α, e.scaledModuli a q α = ∏ α, q α := by
  rw [← e.prod_comp (e.scaledModuli a q), ← e.prod_comp q]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 : e (Sum.inl (π, 0)) = e.up π := rfl
    have h1 : e (Sum.inl (π, 1)) = e.lo π := rfl
    rw [h0, h1, scaled_modulus_up, scaled_modulus_lo]
    obtain ⟨m, hm⟩ := ha.2 π
    rw [hm, Nat.mul_div_cancel_left _ (by have := ha.1; omega)]
    ring
  · exact Finset.prod_congr rfl fun i _ => scaled_modulus_rest e a q i

theorem ex_bijective {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q)
    (wi : ℤ) : Function.Bijective (e.ex (q := q) a wi) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨ex_injective2 e ha wi, ?_⟩
  simp only [Fintype.card_pi, ZMod.card]
  exact prod_scaled_modulus_eq e ha

end ParameterBounds2

section AuxiliaryLemmas3
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  (e : PairDecomposition Pl Rest σ)

theorem translate_variable_up {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    translateSlot e i c b (e.up π) = if (0 : Fin 2) = i then b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) else b (e.up π) := by
  simp [translateSlot, PairDecomposition.up]

theorem translate_variable_lo {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    translateSlot e i c b (e.lo π) = if (1 : Fin 2) = i then b (e.lo π) + ((c π : ℤ) : ZMod (Q' (e.lo π))) else b (e.lo π) := by
  simp [translateSlot, PairDecomposition.lo]

theorem translate_variable_rest {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (j : Rest) :
    translateSlot e i c b (e (Sum.inr j)) = b (e (Sum.inr j)) := by
  simp [translateSlot]

theorem translate_variable_add {Q' : σ → ℕ} (i : Fin 2) (c c' : Pl → ℤ) (b : Box Q') :
    translateSlot e i c' (translateSlot e i c b) = translateSlot e i (c + c') b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [translateSlot, Equiv.symm_apply_apply]
    split_ifs <;> simp [add_assoc]
  · simp [translateSlot]

theorem translate_variable_zero {Q' : σ → ℕ} (i : Fin 2) (b : Box Q') : translateSlot e i 0 b = b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [translateSlot, Equiv.symm_apply_apply]
    split_ifs <;> simp
  · simp [translateSlot]

theorem translate_slot_injective {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) : Function.Injective (translateSlot e (Q' := Q') i c) := by
  intro b b' h
  have := congrArg (translateSlot e i (-c)) h
  rwa [translate_variable_add, translate_variable_add, add_neg_cancel, translate_variable_zero, translate_variable_zero] at this

theorem reverse_carry_eq_forward_carry {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] [∀ α, NeZero (e.scaledModuli a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.scaledModuli a Q)) (c : Box (e.scaledModuli a q)) (π : Pl) :
    reverseCarry e a (translateSlot e 1 (forwardCarry e a b c) (liftAdd b c)) c π = forwardCarry e a b c π := by
  unfold reverseCarry forwardCarry
  rw [translate_variable_up]
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
  unfold liftAdd
  have hN : e.scaledModuli a Q (e.up π) = a * Q (e.up π) := scaled_modulus_up e a Q π
  have hc : (c (e.up π)).val < e.scaledModuli a Q (e.up π) := by
    have := (ZMod.val_lt (c (e.up π))).trans_eq (scaled_modulus_up e a q π)
    rw [hN]
    exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ (hq π))
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  have hdvd : (a : ℤ) ∣ (e.scaledModuli a Q (e.up π) : ℤ) := by rw [hN]; exact_mod_cast Dvd.intro _ rfl
  have key : ((((((b (e.up π)).val + (c (e.up π)).val) % e.scaledModuli a Q (e.up π) : ℕ) : ℤ) -
      ((c (e.up π)).val : ℤ)) % (a : ℤ)) = (((b (e.up π)).val % a : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.sub_emod, Int.emod_emod_of_dvd _ hdvd, ← Int.sub_emod]
    push_cast
    ring_nf
  rw [key, ← Nat.cast_add, ← Int.natCast_div]

end AuxiliaryLemmas3

section QuantitativeBounds2
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  (e : PairDecomposition Pl Rest σ)

theorem reverse_carry_cancels_translation {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] [∀ α, NeZero (e.scaledModuli a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.scaledModuli a Q)) (c : Box (e.scaledModuli a q)) :
    translateSlot e 1 (fun π => -reverseCarry e a (translateSlot e 1 (forwardCarry e a b c) (liftAdd b c)) c π)
      (translateSlot e 1 (forwardCarry e a b c) (liftAdd b c)) = liftAdd b c := by
  have h : (fun π => -reverseCarry e a (translateSlot e 1 (forwardCarry e a b c) (liftAdd b c)) c π) = -forwardCarry e a b c := by
    funext π
    rw [reverse_carry_eq_forward_carry e ha hq]
    rfl
  rw [h, translate_variable_add, add_neg_cancel, translate_variable_zero]

theorem add_box_bijective_left {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (c : Box q) :
    Function.Bijective fun b : Box Q => liftAdd b c := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [liftAdd] using this

theorem carry_corrected_add_bijective {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (c : Box (e.scaledModuli a q)) :
    Function.Bijective fun b : Box (e.scaledModuli a Q) => translateSlot e 1 (forwardCarry e a b c) (liftAdd b c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  dsimp only at h
  have hBUpEq : ∀ π, b (e.up π) = b' (e.up π) := by
    intro π
    have := congrFun h (e.up π)
    rw [translate_variable_up, translate_variable_up] at this
    simpa [liftAdd] using this
  have hκ : forwardCarry e a b c = forwardCarry e a b' c := by
    funext π
    simp [forwardCarry, hBUpEq π]
  rw [hκ] at h
  exact (add_box_bijective_left c).1 (translate_slot_injective e 1 _ h)

theorem erase_low_carry_corrected_add {Q q : σ → ℕ} {a : ℕ} (b : Box (e.scaledModuli a Q)) (c : Box (e.scaledModuli a q)) :
    e.nonLowerPart (translateSlot e 1 (forwardCarry e a b c) (liftAdd b c)) = liftAdd (e.nonLowerPart b) (e.nonLowerPart c) := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · fin_cases j
    · have hn : ¬ e.isLower (e.up π) := by
        rintro ⟨π', h'⟩
        have := e.injective h'
        simp at this
      show e.nonLowerPart (translateSlot e 1 (forwardCarry e a b c) (liftAdd b c)) (e.up π) =
        liftAdd (e.nonLowerPart b) (e.nonLowerPart c) (e.up π)
      simp only [PairDecomposition.nonLowerPart, hn, if_false, translate_variable_up, liftAdd]
      simp
    · have hl : e.isLower (e.lo π) := ⟨π, rfl⟩
      show e.nonLowerPart (translateSlot e 1 (forwardCarry e a b c) (liftAdd b c)) (e.lo π) =
        liftAdd (e.nonLowerPart b) (e.nonLowerPart c) (e.lo π)
      simp [PairDecomposition.nonLowerPart, hl, liftAdd]
  · have hn : ¬ e.isLower (e (Sum.inr j)) := by
      rintro ⟨π', h'⟩
      have := e.injective h'
      simp at this
    simp [PairDecomposition.nonLowerPart, hn, translate_variable_rest, liftAdd]

theorem initial_part_box_add {Q q : σ → ℕ} (b : Box Q) (c : Box q) :
    e.maskedBox (liftAdd b c) = liftAdd (e.maskedBox b) (e.maskedBox c) := by
  funext α
  by_cases h : e.isLower α <;> simp [PairDecomposition.maskedBox, h, liftAdd]

end QuantitativeBounds2

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
