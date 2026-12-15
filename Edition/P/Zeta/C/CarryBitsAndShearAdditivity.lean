/- Reading edition
Analyzes carry digits of shears and scaled expansions, showing they take few values, are
rarely nonzero for nondegenerate inputs, have small entropy, and describe how expansion
and shear interact with shifted addition.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
import P.Zeta.M.ModularBoundaryProbabilityBounds
import P.Zeta.S.SparseColoringEntropyBound
import P.Zeta.S.ScaledBoxExpansionArithmetic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.PairDecomposition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : PairDecomposition Pl Rest σ)

section AffineCompatible

variable {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem carry_eq_zero_or_one2 {v : ℤ} (hWitness : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    e.auxiliaryIndex2 v X π = 0 ∨ e.auxiliaryIndex2 v X π = 1 := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ((X (e.up π)).val : ℤ) < q (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h2 : ((X (e.lo π)).val : ℤ) < q (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h3 : v * ((X (e.lo π)).val : ℤ) ≤ q (e.up π) := le_trans (mul_le_mul_of_nonneg_left h2.le hWitness) h
  have hNumeratorNonneg : 0 ≤ ((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ) :=
    add_nonneg (by positivity) (mul_nonneg hWitness (by positivity))
  have hQuotientNonneg := Int.ediv_nonneg hNumeratorNonneg hU.le
  have hQuotientLtTwo : (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ) < 2 :=
    Int.ediv_lt_of_lt_mul hU (by linarith)
  unfold auxiliaryIndex2
  omega

theorem carryBit_coe_eq_carry {v : ℤ} (hWitness : 0 ≤ v) (X : Box q) (π : Pl) (h : v * q (e.lo π) ≤ q (e.up π)) :
    ((e.shearCarryIndicator v X π : ℕ) : ℤ) = e.auxiliaryIndex2 v X π := by
  rcases e.carry_eq_zero_or_one2 hWitness X π h with h' | h' <;> simp [shearCarryIndicator, h']

theorem expand_bijective {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (wi : ℤ) :
    Function.Bijective (e.ex (q := q) a wi) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨ScaledBoxExpansion.expand_injective2 e ha wi, ScaledBoxExpansion.card_scaled_box_eq e ha⟩

private theorem scaled_moduli_up (a : ℕ) (π : Pl) : e.scaledModuli a q (e.up π) = a * q (e.up π) := by
  simp [scaledModuli, PairDecomposition.up]

private theorem scaled_moduli_lo (a : ℕ) (π : Pl) : e.scaledModuli a q (e.lo π) = q (e.lo π) / a := by
  simp [scaledModuli, PairDecomposition.lo]

private theorem ex_up_eq_intCast (a : ℕ) (wi : ℤ) (X' : Box (e.scaledModuli a q)) (π : Pl) :
    e.ex a wi X' (e.up π) = ((e.recoveredUpperValue a wi X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [ex, PairDecomposition.up]

private theorem ex_lo_eq_natCast (a : ℕ) (wi : ℤ) (X' : Box (e.scaledModuli a q)) (π : Pl) :
    e.ex a wi X' (e.lo π) = ((e.recoveredLowerValue a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [ex, PairDecomposition.lo]

private theorem expanded_lower_val_lt {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (X' : Box (e.scaledModuli a q)) (π : Pl) :
    e.recoveredLowerValue a X' π < q (e.lo π) := by
  have hLoValLtDiv : (X' (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.scaled_moduli_lo a π)
  unfold recoveredLowerValue
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by have := ha.1; omega)
  have h3 : a * ((X' (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ hLoValLtDiv
  have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
  rw [Nat.mul_add, mul_one] at h3
  omega

private theorem upperDigit_lt {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] {wi : ℤ} (hw : 0 ≤ wi) (X' : Box (e.scaledModuli a q))
    (π : Pl) : e.recoveredUpperValue a wi X' π < q (e.up π) := by
  have hL : (X' (e.up π)).val < a * q (e.up π) := lt_of_lt_of_eq (ZMod.val_lt _) (e.scaled_moduli_up a π)
  have hUpValDivLt : (X' (e.up π)).val / a < q (e.up π) := Nat.div_lt_of_lt_mul hL
  have hUpValDivIntLt : (((X' (e.up π)).val / a : ℕ) : ℤ) < q (e.up π) := by exact_mod_cast hUpValDivLt
  have h0 : (0 : ℤ) ≤ wi * (e.recoveredLowerValue a X' π : ℤ) := mul_nonneg hw (by positivity)
  unfold recoveredUpperValue
  have : (0 : ℤ) ≤ ((X' (e.lo π)).val : ℤ) := by positivity
  linarith

private theorem secondCarry_eq_neg_div {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (wi : ℤ) (X' : Box (e.scaledModuli a q))
    (π : Pl) : e.rescalingCarry a wi X' π = -(e.recoveredUpperValue a wi X' π / q (e.up π)) := by
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hAIntPos : (0 : ℤ) < a := by exact_mod_cast ha.1
  have hlo : ((e.ex a wi X' (e.lo π)).val : ℤ) = e.recoveredLowerValue a X' π := by
    rw [e.ex_lo_eq_natCast, ZMod.val_natCast_of_lt (e.expanded_lower_val_lt ha X' π)]
  have affine_height_linear_forms_le_add_const : ((e.ex a wi X' (e.up π)).val : ℤ) = e.recoveredUpperValue a wi X' π % q (e.up π) := by
    rw [e.ex_up_eq_intCast, ZMod.val_intCast]
  have hL : ((X' (e.up π)).val : ℤ) =
      a * (((X' (e.up π)).val / a : ℕ) : ℤ) + (((X' (e.up π)).val % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ _).symm
  unfold rescalingCarry
  rw [hlo, affine_height_linear_forms_le_add_const]
  have hnum : (a : ℤ) * (e.recoveredUpperValue a wi X' π % q (e.up π) + wi * e.recoveredLowerValue a X' π) + e.recoveredLowerValue a X' π -
      ((X' (e.up π)).val : ℤ) = ((a : ℤ) * q (e.up π)) * (-(e.recoveredUpperValue a wi X' π / q (e.up π))) := by
    rw [Int.emod_def, hL]
    simp only [recoveredUpperValue, recoveredLowerValue]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ (mul_pos hAIntPos hU).ne']

theorem secondCarry_mem_range_three {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.scaledModuli a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    0 ≤ e.rescalingCarry a wi X' π ∧ e.rescalingCarry a wi X' π ≤ 2 := by
  rw [e.secondCarry_eq_neg_div ha wi X' π]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hy1 := e.upperDigit_lt hw X' π
  have hx : (X' (e.lo π)).val < q (e.lo π) :=
    lt_of_lt_of_le (lt_of_lt_of_eq (ZMod.val_lt _) (e.scaled_moduli_lo a π)) (Nat.div_le_self _ _)
  have affine_height_le_projection_add_const := e.expanded_lower_val_lt ha X' π
  have hx' : ((X' (e.lo π)).val : ℤ) < q (e.up π) := by
    have h0 := lt_of_lt_of_le hx hq
    exact_mod_cast h0
  have hwl : wi * (e.recoveredLowerValue a X' π : ℤ) ≤ q (e.up π) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast affine_height_le_projection_add_const.le) hw) hwq
  have hy2 : -(2 * (q (e.up π) : ℤ)) < e.recoveredUpperValue a wi X' π := by
    unfold recoveredUpperValue
    have : (0 : ℤ) ≤ (((X' (e.up π)).val / a : ℕ) : ℤ) := by positivity
    linarith
  set y := e.recoveredUpperValue a wi X' π
  have hr0 : 0 ≤ y % (q (e.up π) : ℤ) := Int.emod_nonneg _ hU.ne'
  have hr1 : y % (q (e.up π) : ℤ) < q (e.up π) := Int.emod_lt_of_pos _ hU
  rw [Int.emod_def] at hr0 hr1
  set d := y / (q (e.up π) : ℤ)
  constructor
  · by_contra h
    have h1 : 1 ≤ d := by omega
    nlinarith
  · by_contra h
    have h1 : d ≤ -3 := by omega
    nlinarith

theorem ternaryCarry_coe_eq {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) {wi : ℤ} (hw : 0 ≤ wi)
    (X' : Box (e.scaledModuli a q)) (π : Pl) (hwq : wi * q (e.lo π) ≤ q (e.up π)) (hq : q (e.lo π) ≤ q (e.up π)) :
    ((e.rescalingCarryClass a wi X' π : ℕ) : ℤ) = e.rescalingCarry a wi X' π := by
  have h := e.secondCarry_mem_range_three ha hw X' π hwq hq
  have : e.rescalingCarry a wi X' π = 0 ∨ e.rescalingCarry a wi X' π = 1 ∨ e.rescalingCarry a wi X' π = 2 := by omega
  rcases this with h' | h' | h' <;> simp [rescalingCarryClass, h']

private theorem event_measure_congr {A B : SampleDomain → Prop} (h : ∀ o, A o ↔ B o) : prob A = prob B := by
  rw [show A = B from funext fun o => propext (h o)]

theorem prob_carry_ne_zero_le {v : ℤ} {Hn J : ℝ} (hWitness : 0 ≤ v) (hVLe4 : (v : ℝ) ≤ Hn) (hIndexJ : 1 ≤ J) (X : SampleDomain → Box q)
    (hX : Uniform2 X) (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    prob (fun o => e.auxiliaryIndex2 v (X o) π ≠ 0) ≤ 2 / J := by
  have hNonzero : e.up π ≠ e.lo π := by simp [PairDecomposition.up, PairDecomposition.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hToNatIntCast : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hWitness
  have hiff : ∀ o, e.auxiliaryIndex2 v (X o) π ≠ 0 ↔ q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val := by
    intro o
    have hnum : ((X o (e.up π)).val : ℤ) + v * ((X o (e.lo π)).val : ℤ) =
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) := by push_cast; rw [hToNatIntCast]
    unfold auxiliaryIndex2
    rw [hnum]
    constructor
    · intro hPremise
      by_contra hlt
      rw [not_le] at hlt
      exact hPremise (Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hlt))
    · intro hSumLe23 h0
      have h1 := Int.ediv_le_ediv hU (show ((q (e.up π) : ℕ) : ℤ) ≤
        (((X o (e.up π)).val + v.toNat * (X o (e.lo π)).val : ℕ) : ℤ) by exact_mod_cast hSumLe23)
      rw [Int.ediv_self hU.ne', h0] at h1
      omega
  have hcg : (fun o => e.auxiliaryIndex2 v (X o) π ≠ 0) =
      (fun o => q (e.up π) ≤ (X o (e.up π)).val + v.toNat * (X o (e.lo π)).val) :=
    funext fun o => propext (hiff o)
  rw [hcg]
  refine (ModularBoundaryBounds.prob_modular_overflow_le (fun o => X o (e.up π)) (fun o => X o (e.lo π))
    (ModularBoundaryBounds.nondegenerate_pair_of_ne5 X hX hNonzero) (fun b => v.toNat * b.val) (G := v.toNat * q (e.lo π))
    (fun b => Nat.mul_le_mul_left _ (ZMod.val_lt b).le)).trans ?_
  have hToNatRealCast : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast hToNatIntCast
  have hJNonneg : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  rw [div_le_div_iff₀ hU' hJNonneg]
  push_cast
  rw [hToNatRealCast]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hVLe4 (mul_nonneg hlo hJNonneg.le)]

theorem prob_secondCarry_ne_zero_le {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (hALeTwo2 : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn5 : 1 ≤ Hn) (hIndexJ : 1 ≤ J) (X' : SampleDomain → Box (e.scaledModuli a q))
    (hX : Uniform2 X') (π : Pl) (hq : Hn * J * q (e.lo π) ≤ q (e.up π)) :
    prob (fun o => e.rescalingCarry a wi (X' o) π ≠ 0) ≤ 2 / J := by
  have hNonzero : e.up π ≠ e.lo π := by simp [PairDecomposition.up, PairDecomposition.lo]
  have hU : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ha0 : 0 < a := ha.1
  have hwn : ((wi.toNat : ℕ) : ℤ) = wi := Int.toNat_of_nonneg hw
  set w' := wi.toNat
  have hP : ∀ o, e.rescalingCarry a wi (X' o) π ≠ 0 →
      (X' o (e.up π)).val < ((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a)) * a := by
    intro o h
    rw [e.secondCarry_eq_neg_div ha wi (X' o) π] at h
    have hy1 := e.upperDigit_lt hw (X' o) π
    have hneg : e.recoveredUpperValue a wi (X' o) π < 0 := by
      by_contra hSumLe23
      rw [not_lt] at hSumLe23
      exact h (by rw [Int.ediv_eq_zero_of_lt hSumLe23 hy1, neg_zero])
    have affine_height_le_projection_add_const : e.recoveredLowerValue a (X' o) π ≤ a * (X' o (e.lo π)).val + a := by
      unfold recoveredLowerValue
      have := Nat.mod_lt (X' o (e.up π)).val ha0
      omega
    have hWiMulLe : wi * (e.recoveredLowerValue a (X' o) π : ℤ) ≤ wi * ((a * (X' o (e.lo π)).val + a : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast affine_height_le_projection_add_const) hw
    unfold recoveredUpperValue at hneg
    have hUpDivLtLoSum : (X' o (e.up π)).val / a < (X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) := by
      have : ((((X' o (e.up π)).val / a : ℕ) : ℤ)) <
          (((X' o (e.lo π)).val + w' * (a * (X' o (e.lo π)).val + a) : ℕ) : ℤ) := by
        push_cast
        rw [hwn]
        push_cast at hWiMulLe hneg ⊢
        linarith
      exact_mod_cast this
    exact (Nat.div_lt_iff_lt_mul ha0).1 hUpDivLtLoSum
  have hg : ∀ x : ZMod (e.scaledModuli a q (e.lo π)),
      (x.val + w' * (a * x.val + a)) * a ≤ (q (e.lo π) + w' * q (e.lo π)) * a := by
    intro x
    have h1 : x.val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (e.scaled_moduli_lo a π)
    have h2 : a * (x.val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left _ h1
    have h3 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    have h4 : x.val ≤ q (e.lo π) := le_trans h1.le (Nat.div_le_self _ _)
    rw [Nat.mul_add, mul_one] at h2
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add h4 (Nat.mul_le_mul_left _ (by omega))
  refine (ModularBoundaryBounds.prob_le_of_val_lt_threshold (fun o => X' o (e.up π)) (fun o => X' o (e.lo π))
    (ModularBoundaryBounds.nondegenerate_pair_of_ne5 X' hX hNonzero) _ hg hP).trans ?_
  rw [e.scaled_moduli_up a π]
  have hwr : ((w' : ℕ) : ℝ) = (wi : ℝ) := by exact_mod_cast hwn
  have hJNonneg : (0 : ℝ) < J := by linarith
  have hU' : (0 : ℝ) < q (e.up π) := by exact_mod_cast hU
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haU : (0 : ℝ) < ((a * q (e.up π) : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (a : ℝ) * q (e.up π) := mul_pos (by linarith) hU'
    exact_mod_cast h0
  rw [div_le_div_iff₀ haU hJNonneg]
  push_cast
  rw [hwr]
  have hlo : (0 : ℝ) ≤ q (e.lo π) := Nat.cast_nonneg _
  have h1 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * Hn * ((q (e.lo π) : ℝ) * J) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlo hJNonneg.le)
  have h2 : (1 + (wi : ℝ)) * ((q (e.lo π) : ℝ) * J) ≤ 2 * (q (e.up π) : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)]

theorem entropy_carryBits_le {v : ℤ} {Hn J : ℝ} (hWitness : 0 ≤ v) (hVLe4 : (v : ℝ) ≤ Hn) (hIndexJ : 4 ≤ J) (X : SampleDomain → Box q)
    (hX : Uniform2 X) (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.shearCarryIndicator v (X o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine SparseColoringEntropy.entropy_le_of_coordinate_bounds (c := 1) (by norm_num) (fun o => e.shearCarryIndicator v (X o)) (hX.1.comp (e.shearCarryIndicator v)) hIndexJ
    fun π => ?_
  rw [event_measure_congr (fun o => show e.shearCarryIndicator v (X o) π ≠ 0 ↔ e.auxiliaryIndex2 v (X o) π ≠ 0 by
    unfold shearCarryIndicator; split_ifs with h <;> simp [h])]
  exact e.prob_carry_ne_zero_le hWitness hVLe4 hJ1 X hX π (hq π)

theorem entropy_ternaryCarries_le {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] (ha : e.AdmissibleScale a q) (hALeTwo2 : a ≤ 2) {wi : ℤ}
    {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn5 : 1 ≤ Hn) (hIndexJ : 4 ≤ J) (X' : SampleDomain → Box (e.scaledModuli a q))
    (hX : Uniform2 X') (hq : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) :
    H (fun o => e.rescalingCarryClass a wi (X' o)) ≤ Fintype.card Pl * (10 * Real.log J / J) := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  refine SparseColoringEntropy.entropy_le_of_coordinate_bounds (c := 2) le_rfl (fun o => e.rescalingCarryClass a wi (X' o)) (hX.1.comp (e.rescalingCarryClass a wi)) hIndexJ
    fun π => ?_
  rw [event_measure_congr (fun o => show e.rescalingCarryClass a wi (X' o) π ≠ 0 ↔ e.rescalingCarry a wi (X' o) π ≠ 0 by
    unfold rescalingCarryClass; split_ifs <;> simp_all)]
  exact e.prob_secondCarry_ne_zero_le ha hALeTwo2 hw hwH hOneLeHn5 hJ1 X' hX π (hq π)

end AffineCompatible

section Action

variable {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem shear_add_of_not_top (v : ℤ) (B : Box Q) (D : Box q) (α : σ) (hα : ¬ e.IsUpperIndex α) :
    e.shearMatrix v (liftAdd B D) α = liftAdd (e.shearMatrix v B) (e.shearMatrix v D) α := by
  simp only [e.shear_matrix_of_not_upper v _ α hα, liftAdd]

theorem shear_add_top_with_carry (v : ℤ) (B : Box Q) (D : Box q) (π : Pl)
    (hlo : (B (e.lo π)).val + (D (e.lo π)).val < Q (e.lo π)) :
    e.shearMatrix v (liftAdd B D) (e.up π) =
      e.shearMatrix v B (e.up π) + (((e.shearMatrix v D (e.up π)).val : ℕ) : ZMod (Q (e.up π))) +
        ((((q (e.up π) : ℤ) * e.auxiliaryIndex2 v D π : ℤ)) : ZMod (Q (e.up π))) := by
  rw [e.shear_matrix_up, e.shear_matrix_up, e.shear_matrix_up]
  simp only [liftAdd]
  have hDLoValLtQ : (D (e.lo π)).val < Q (e.lo π) := by omega
  have hLoAddValEq : (B (e.lo π) + (((D (e.lo π)).val : ℕ) : ZMod (Q (e.lo π)))).val =
      (B (e.lo π)).val + (D (e.lo π)).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hDLoValLtQ]
    omega
  rw [hLoAddValEq]
  set z : ℤ := ((D (e.up π)).val : ℤ) + v * ((D (e.lo π)).val : ℤ) with hz
  have hUpAddEqCastZ : D (e.up π) + (((v * ((D (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) = ((z : ℤ) : ZMod (q (e.up π))) := by
    rw [hz]; push_cast; rw [ZMod.natCast_zmod_val]
  have hQuotientEqZDiv : e.auxiliaryIndex2 v D π = z / (q (e.up π) : ℤ) := rfl
  rw [hUpAddEqCastZ, hQuotientEqZDiv]
  have hv' : (((((z : ℤ) : ZMod (q (e.up π))).val : ℕ)) : ZMod (Q (e.up π))) = ((z % (q (e.up π) : ℤ) : ℤ) : ZMod (Q (e.up π))) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  rw [hv']
  have key : ((z % (q (e.up π) : ℤ) + (q (e.up π) : ℤ) * (z / (q (e.up π) : ℤ)) : ℤ) : ZMod (Q (e.up π))) = ((z : ℤ) : ZMod (Q (e.up π))) := by
    rw [Int.emod_def]; ring_nf
  rw [hz] at key
  push_cast at key ⊢
  linear_combination -key

def digitCarry (a : ℕ) (X' : Box (e.scaledModuli a Q)) (D : Box (e.scaledModuli a q)) (π : Pl) : ℤ :=
  ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)

theorem expand_add_lo {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] [∀ α, NeZero (e.scaledModuli a q α)] (hAdmissible38 : e.AdmissibleScale a Q)
    (haq : e.AdmissibleScale a q) (wi : ℤ) (X' : Box (e.scaledModuli a Q)) (D : Box (e.scaledModuli a q)) (π : Pl)
    (affine_height_linear_forms_le_add_const : (X' (e.up π)).val + (D (e.up π)).val < e.scaledModuli a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.scaledModuli a Q (e.lo π)) :
    e.ex a wi (liftAdd X' D) (e.lo π) =
      e.ex a wi X' (e.lo π) + ((((e.recoveredLowerValue a D π : ℕ) : ℤ) - a * e.digitCarry a X' D π : ℤ) : ZMod (Q (e.lo π))) := by
  rw [ScaledBoxExpansion.ex_lo2, ScaledBoxExpansion.ex_lo2, ← Int.cast_natCast (e.recoveredLowerValue a (liftAdd X' D) π),
    ScaledBoxExpansion.mergedLow_add_formula e X' D π affine_height_linear_forms_le_add_const hlo]
  unfold digitCarry
  push_cast
  ring

theorem expand_add_up {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] [∀ α, NeZero (e.scaledModuli a q α)] (hAdmissible38 : e.AdmissibleScale a Q)
    (haq : e.AdmissibleScale a q) (wi : ℤ) (X' : Box (e.scaledModuli a Q)) (D : Box (e.scaledModuli a q)) (π : Pl)
    (affine_height_linear_forms_le_add_const : (X' (e.up π)).val + (D (e.up π)).val < e.scaledModuli a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.scaledModuli a Q (e.lo π)) :
    e.ex a wi (liftAdd X' D) (e.up π) =
      e.ex a wi X' (e.up π) + ((e.recoveredUpperValue a wi D π + e.digitCarry a X' D π * (1 + wi * a) : ℤ) : ZMod (Q (e.up π))) := by
  have ha0 : 0 < a := hAdmissible38.1
  have hd := congrArg (Nat.cast : ℕ → ℤ) (ScaledBoxExpansion.nat_add_div_eq_add_carry (X' (e.up π)).val (D (e.up π)).val a ha0)
  push_cast at hd
  rw [ScaledBoxExpansion.ex_up, ScaledBoxExpansion.ex_up]
  have hU : e.recoveredUpperValue a wi (liftAdd X' D) π =
      e.recoveredUpperValue a wi X' π + (e.recoveredUpperValue a wi D π + e.digitCarry a X' D π * (1 + wi * a)) := by
    simp only [recoveredUpperValue, ScaledBoxExpansion.mergedLow_add_formula e X' D π affine_height_linear_forms_le_add_const hlo, ScaledBoxExpansion.addVal_val_of_no_wrap X' D _ affine_height_linear_forms_le_add_const,
      ScaledBoxExpansion.addVal_val_of_no_wrap X' D _ hlo]
    unfold digitCarry
    push_cast at hd ⊢
    linear_combination hd
  rw [hU]
  push_cast
  ring

theorem expand_add_rest {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] [∀ α, NeZero (e.scaledModuli a q α)] (wi : ℤ)
    (X' : Box (e.scaledModuli a Q)) (D : Box (e.scaledModuli a q)) (i : Rest)
    (h : (X' (e (Sum.inr i))).val + (D (e (Sum.inr i))).val < e.scaledModuli a Q (e (Sum.inr i))) :
    e.ex a wi (liftAdd X' D) (e (Sum.inr i)) =
      e.ex a wi X' (e (Sum.inr i)) + (((D (e (Sum.inr i))).val : ℕ) : ZMod (Q (e (Sum.inr i)))) := by
  have hD : (D (e (Sum.inr i))).val < e.scaledModuli a Q (e (Sum.inr i)) := by omega
  simp only [ex, Equiv.symm_apply_apply, liftAdd]
  rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast_of_lt hD]
  · push_cast; rfl
  · exact h

end Action

theorem carry_measure_le_div {Q q : ℕ} [NeZero Q] [NeZero q] (B : SampleDomain → ZMod Q) (D : SampleDomain → ZMod q)
    (h : Uniform2 fun o => (B o, D o)) : prob (fun o => Q ≤ (B o).val + (D o).val) ≤ (q : ℝ) / Q := by
  exact ModularBoundaryBounds.prob_modular_overflow_le B D h (fun d => d.val) (G := q) (fun d => (ZMod.val_lt d).le)

end ZetaTheory.WeightedStepFiberCompatibility.PairDecomposition
