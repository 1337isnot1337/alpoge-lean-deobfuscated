/- Reading edition
Develops carry arithmetic for natural division and modulus and uses it to compute the
expansion map on scaled boxes coordinatewise, proving its injectivity and that scaled and
original boxes have equal cardinality.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations

@[expose] public section

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxExpansion

open ZetaTheory.WeightedStepFiberCompatibility

theorem nat_add_div_eq_add_carry (L M a : ℕ) (ha : 0 < a) :
    (L + M) / a = L / a + M / a + (L % a + M % a) / a := by
  have h1 := Nat.div_add_mod L a
  have h2 := Nat.div_add_mod M a
  have h3 := Nat.div_add_mod (L % a + M % a) a
  have h : L + M = a * (L / a + M / a + (L % a + M % a) / a) + (L % a + M % a) % a := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [h, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), add_zero]

theorem add_mod_add_mul_carry (L M a : ℕ) : (L + M) % a + a * ((L % a + M % a) / a) = L % a + M % a := by
  rw [Nat.add_mod]
  exact Nat.mod_add_div _ _

theorem quotient_remainder_unique {a x y r s : ℕ} (ha : 0 < a) (hr : r < a) (hs : s < a)
    (h : a * x + r = a * y + s) : x = y ∧ r = s := by
  have h1 : (a * x + r) / a = x := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (a * y + s) / a = y := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, add_zero]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem addVal_val_of_no_wrap {σ : Type} {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (X : Box Q) (D : Box q) (α : σ)
    (h : (X α).val + (D α).val < Q α) : (liftAdd X D α).val = (X α).val + (D α).val := by
  have hD : (D α).val < Q α := by omega
  simp only [liftAdd]
  rw [ZMod.val_add_of_lt (by rwa [ZMod.val_natCast_of_lt hD]), ZMod.val_natCast_of_lt hD]

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : PairDecomposition Pl Rest σ)

theorem scaledModulus_up (a : ℕ) (q : σ → ℕ) (π : Pl) : e.scaledModuli a q (e.up π) = a * q (e.up π) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [PairDecomposition.scaledModuli, h] <;> rfl

theorem scaledModulus_lo (a : ℕ) (q : σ → ℕ) (π : Pl) : e.scaledModuli a q (e.lo π) = q (e.lo π) / a := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [PairDecomposition.scaledModuli, h] <;> rfl

theorem scaledModulus_rest (a : ℕ) (q : σ → ℕ) (i : Rest) : e.scaledModuli a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp only [PairDecomposition.scaledModuli, Equiv.symm_apply_apply]

variable {q : σ → ℕ}

theorem ex_up (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.recoveredUpperValue a w X' π : ℤ) : ZMod (q (e.up π))) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [PairDecomposition.ex, h] <;> rfl

theorem ex_lo (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.recoveredLowerValue a X' π : ℕ) : ZMod (q (e.lo π))) := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [PairDecomposition.ex, h] <;> rfl

theorem expand_rest (a : ℕ) (w : ℤ) (X' : Box (e.scaledModuli a q)) (i : Rest) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp only [PairDecomposition.ex, Equiv.symm_apply_apply]

theorem mergedLow_lt {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (X : Box (e.scaledModuli a q)) (π : Pl) :
    e.recoveredLowerValue a X π < q (e.lo π) := by
  have ha0 : 0 < a := ha.1
  have hx : (X (e.lo π)).val < q (e.lo π) / a := (ZMod.val_lt _).trans_eq (scaledModulus_lo e a q π)
  have hMulDiv3 : a * (q (e.lo π) / a) = q (e.lo π) := Nat.mul_div_cancel' (ha.2 π)
  have hr := Nat.mod_lt (X (e.up π)).val ha0
  have hm : a * ((X (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a hx
  rw [Nat.mul_add, hMulDiv3] at hm
  unfold PairDecomposition.recoveredLowerValue
  omega

theorem mergedLow_add_formula {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (X' : Box (e.scaledModuli a Q))
    (D : Box (e.scaledModuli a q)) (π : Pl) (affine_height_linear_forms_le_add_const : (X' (e.up π)).val + (D (e.up π)).val < e.scaledModuli a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.scaledModuli a Q (e.lo π)) :
    ((e.recoveredLowerValue a (liftAdd X' D) π : ℕ) : ℤ) = e.recoveredLowerValue a X' π +
      ((e.recoveredLowerValue a D π : ℤ) - a * ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)) := by
  have hm := congrArg (Nat.cast : ℕ → ℤ) (add_mod_add_mul_carry (X' (e.up π)).val (D (e.up π)).val a)
  push_cast at hm
  simp only [PairDecomposition.recoveredLowerValue, addVal_val_of_no_wrap X' D _ affine_height_linear_forms_le_add_const, addVal_val_of_no_wrap X' D _ hlo]
  push_cast
  linear_combination hm

variable [∀ α, NeZero (q α)]

theorem expand_injective2 {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (w : ℤ) :
    Function.Injective (e.ex (q := q) a w) := by
  have ha0 : 0 < a := ha.1
  intro X Y hXY
  funext α
  obtain ⟨s, rfl⟩ := Equiv.surjective e α
  apply ZMod.val_injective
  rcases s with ⟨π, i⟩ | j
  · have hlo := congrFun hXY (e.lo π)
    have affine_height_linear_forms_le_add_const := congrFun hXY (e.up π)
    rw [ex_lo, ex_lo] at hlo
    rw [ex_up, ex_up] at affine_height_linear_forms_le_add_const
    have hCoordEq : e.recoveredLowerValue a X π = e.recoveredLowerValue a Y π := by
      have h := congrArg ZMod.val hlo
      rwa [ZMod.val_natCast_of_lt (mergedLow_lt e ha X π), ZMod.val_natCast_of_lt (mergedLow_lt e ha Y π)] at h
    have hValDecomp : a * (X (e.lo π)).val + (X (e.up π)).val % a =
        a * (Y (e.lo π)).val + (Y (e.up π)).val % a := hCoordEq
    obtain ⟨hxy, hModEq⟩ := quotient_remainder_unique ha0 (Nat.mod_lt _ ha0) (Nat.mod_lt _ ha0) hValDecomp
    have e1 : (((X (e.up π)).val / a : ℕ) : ℤ) =
        e.recoveredUpperValue a w X π + (X (e.lo π)).val + w * (e.recoveredLowerValue a X π : ℤ) := by
      unfold PairDecomposition.recoveredUpperValue; ring
    have e2 : (((Y (e.up π)).val / a : ℕ) : ℤ) =
        e.recoveredUpperValue a w Y π + (Y (e.lo π)).val + w * (e.recoveredLowerValue a Y π : ℤ) := by
      unfold PairDecomposition.recoveredUpperValue; ring
    have key : ((((X (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) =
        ((((Y (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) := by
      rw [e1, e2, hxy, hCoordEq]
      push_cast
      rw [affine_height_linear_forms_le_add_const]
    rw [Int.cast_natCast, Int.cast_natCast] at key
    have hXUpLt : (X (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (scaledModulus_up e a q π)
    have hYUpLt : (Y (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (scaledModulus_up e a q π)
    have hMulDiv3 := congrArg ZMod.val key
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hXUpLt),
      ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hYUpLt)] at hMulDiv3
    have hL : (X (e.up π)).val = (Y (e.up π)).val := by
      calc (X (e.up π)).val = a * ((X (e.up π)).val / a) + (X (e.up π)).val % a :=
            (Nat.div_add_mod _ a).symm
        _ = a * ((Y (e.up π)).val / a) + (Y (e.up π)).val % a := by rw [hMulDiv3, hModEq]
        _ = (Y (e.up π)).val := Nat.div_add_mod _ a
    fin_cases i
    · exact hL
    · exact hxy
  · have hXYAt := congrFun hXY (e (Sum.inr j))
    rw [expand_rest, expand_rest] at hXYAt
    have hX : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (scaledModulus_rest e a q j)
    have hY : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (scaledModulus_rest e a q j)
    have h := congrArg ZMod.val hXYAt
    rwa [ZMod.val_natCast_of_lt hX, ZMod.val_natCast_of_lt hY] at h

theorem card_scaled_box_eq {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) :
    Fintype.card (Box (e.scaledModuli a q)) = Fintype.card (Box q) := by
  letI : Fintype Rest :=
    Fintype.ofInjective (fun j => e (Sum.inr j)) fun j k h => Sum.inr_injective (Equiv.injective e h)
  simp only [Fintype.card_pi, ZMod.card]
  rw [← Equiv.prod_comp e (e.scaledModuli a q), ← Equiv.prod_comp e q, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    change e.scaledModuli a q (e.up π) * e.scaledModuli a q (e.lo π) = q (e.up π) * q (e.lo π)
    rw [scaledModulus_up, scaledModulus_lo, mul_comm a, mul_assoc, Nat.mul_div_cancel' (ha.2 π)]
  · exact Finset.prod_congr rfl fun j _ => scaledModulus_rest e a q j

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxExpansion
