/- Reading edition
Collects height estimates over a number field, including cast identities, the height of
integers, ratio bounds, subadditivity across coordinates, and growth bounds on evaluating
bounded integer polynomials.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.H.HypersurfaceModelStatementsGeneric
set_option autoImplicit false

attribute [local irreducible] SupplementaryConsequences.slotDegree

namespace ValuationHeights3.Setting
end ValuationHeights3.Setting
namespace DynamicalHeightDescent.Setting
open ValuationHeights3 ValuationHeights3.Setting
variable [HeightEliminationData]
open MvPolynomial Height Matrix
open ArithmeticBackground (Qbar)
noncomputable section

theorem cast_div2 (a b : BaseField) : ((a / b : BaseField) : Qbar) = (a : Qbar) / (b : Qbar) := map_div₀ (algebraMap BaseField Qbar) a b
theorem cast_ne_zero2 {a : BaseField} (h : a ≠ 0) : (a : Qbar) ≠ 0 := (map_ne_zero (algebraMap BaseField Qbar)).2 h
theorem smul_eq_cast_mul (a : BaseField) (x : Qbar) : a • x = (a : Qbar) * x := Algebra.smul_def a x
theorem cast_finrank_pos : (0 : ℝ) < Module.finrank ℚ BaseField := Nat.cast_pos.2 Module.finrank_pos

theorem logHouse_pair_one_eq (x : BaseField) : SupplementaryConditions.logHouse ![1, x] = logHeight₁ x / Module.finrank ℚ BaseField := by
  rw [SupplementaryConditions.logHouse, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem logHeight_natCast_le9 (n : ℕ) : logHeight₁ (n : BaseField) ≤ Module.finrank ℚ BaseField * n := by
  have := logHeight₁_sum_le (Finset.range n) fun _ => (1 : BaseField)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_one, logHeight₁_one, smul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) cast_finrank_pos.le)

theorem hint (k : ℤ) : logHeight₁ (k : BaseField) ≤ Module.finrank ℚ BaseField * k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, Int.natAbs_natCast]; exact logHeight_natCast_le9 n
  · rw [Int.cast_neg, logHeight₁_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact logHeight_natCast_le9 n

theorem log_house_one_div_le {κ : Type} [Fintype κ] (r : κ → BaseField) (i j : κ) : SupplementaryConditions.logHouse ![1, r i / r j] ≤ SupplementaryConditions.logHouse r := by
  rw [logHouse_pair_one_eq, logHeight₁_div_eq_logHeight, SupplementaryConditions.logHouse]
  refine div_le_div_of_nonneg_right ?_ cast_finrank_pos.le
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem two_add_sq_mul_two_pow_le_T (g : ℕ) : (2 + g * g) * 2 ^ g ≤ SupplementaryConsequences.T 6 g := by
  have a0 : SupplementaryConsequences.Le 0 (SupplementaryConsequences.T 0 g) g := SupplementaryConsequences.Le.pairSub (SupplementaryConsequences.self_le_T 0 g)
  have h2 : SupplementaryConsequences.Le 2 (SupplementaryConsequences.T 0 g) (2 + g * g) := (SupplementaryConsequences.Le.discriminant_estimates_le_bound (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : SupplementaryConsequences.Le 2 (SupplementaryConsequences.T 0 g) (2 ^ g) := (SupplementaryConsequences.Le.discriminant_estimates_le_bound (j := 0) (a := 2)).pow a0
  exact SupplementaryConsequences.boostedConfig 3 0 (h2.mul h3)

theorem two_mul_sq_le_T (n : ℕ) : 2 * n * n ≤ SupplementaryConsequences.T 10 n := by
  have a0 : SupplementaryConsequences.Le 0 (SupplementaryConsequences.T 0 n) n := SupplementaryConsequences.Le.pairSub (SupplementaryConsequences.self_le_T 0 n)
  have h1 : SupplementaryConsequences.Le 1 (SupplementaryConsequences.T 0 n) (2 * n) := (SupplementaryConsequences.Le.discriminant_estimates_le_bound (j := 0) (a := 2)).mul a0
  exact SupplementaryConsequences.boostedConfig 2 0 (h1.mul (a0.mono (k := 1)))

theorem logHeight_le_sum_logHeight_one {κ : Type} [Fintype κ] (x : κ → BaseField) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → BaseField := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := BaseField) (x := t) t0
  let f : κ → κ → Fin 2 := fun l l' => if l' = l then 1 else 0
  have hx : x = (fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f := by
    funext l
    simp only [Function.comp, f, t]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc logHeight x = logHeight ((fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f) := congrArg logHeight hx
    _ ≤ _ := logHeight_comp_le _ _
    _ = ∑ l, logHeight (t l) := e
    _ = ∑ l, logHeight₁ (x l) := Finset.sum_congr rfl fun l _ => by
        rw [logHeight₁_eq_logHeight, logHeight_swap]

theorem log_house_aeval_le (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → BaseField) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : ArithmeticCore.V.Vojta.Bounded2 g R) (hU : 1 ≤ U) (hc : DynamicalHeightDescent.M.Lower U c) :
    SupplementaryConditions.logHouse ![1, aeval c R] ≤ (SupplementaryConsequences.T 6 g : ℕ) * U := by
  classical
  obtain ⟨hRBound, hsum⟩ := hR
  rw [logHouse_pair_one_eq, div_le_iff₀ cast_finrank_pos, mul_assoc]
  have hc' : ∀ i, logHeight₁ (c i) ≤ U * Module.finrank ℚ BaseField := fun i => (div_le_iff₀ cast_finrank_pos).1 (logHouse_pair_one_eq (c i) ▸ hc i)
  have hd : (Module.finrank ℚ BaseField : ℝ) ≤ U * Module.finrank ℚ BaseField := le_mul_of_one_le_left cast_finrank_pos.le hU
  clear hc hU
  generalize U * Module.finrank ℚ BaseField = U at hc' hd ⊢
  have hUNonneg : (0 : ℝ) ≤ U := cast_finrank_pos.le.trans hd
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have hTermHeightLe : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : BaseField) * ∏ i, c i ^ a i) ≤
      U * (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add ((hint _).trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans hRBound)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) hUNonneg)
      _ = g * g * U := by ring
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank]
  have hs := Finset.sum_le_sum hTermHeightLe
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have hLogCardLe : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hUNonneg
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (SupplementaryConsequences.T 6 g : ℕ) := by exact_mod_cast two_add_sq_mul_two_pow_le_T g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h1 := mul_le_mul hd (hLogCardLe.trans hA) (Real.log_natCast_nonneg _) hUNonneg
  have h2 := mul_le_mul_of_nonneg_left hS1 hUNonneg
  have hTU := mul_le_mul_of_nonneg_right hT hUNonneg
  linarith

theorem ev : DynamicalHeightDescent.M.LogHouseArithmeticBounds := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => log_house_aeval_le γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [logHouse_pair_one_eq, logHouse_pair_one_eq, logHouse_pair_one_eq, ← add_div, div_eq_mul_inv a]
    exact div_le_div_of_nonneg_right ((logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])) cast_finrank_pos.le
  · rw [logHouse_pair_one_eq, div_le_iff₀' cast_finrank_pos]; exact logHeight_natCast_le9 n

end
end DynamicalHeightDescent.Setting
