/- Reading edition
Defines row profiles, routed values and address weights for the square step, chooses an
optimal orientation, and bounds the resulting squared weight by quadratic estimates over
640 and 1279.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D depth4 : Type} [Fintype D] [Fintype depth4]

def permuteTaggedIndex (b : Bool) (p : Fin 5) (g : TaggedIndex D depth4) : TaggedIndex D depth4 :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma reorient_involutive (b p) : Function.Involutive (permuteTaggedIndex (D := D) (depth4 := depth4) b p) := by
  intro g; cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool :=
  ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev rowProfile := (ℕ × ℕ) × (Bool → ℕ)
def quarterMin (s : ℕ × ℕ) := min s.1 s.2 / 4
def routedValue (b : Bool) (s : rowProfile) : Fin 5 → ℕ :=
  ![quarterMin s.1 * 4, quarterMin s.1 * 4, s.2 (!b), s.1.1 - quarterMin s.1 * 4, s.1.2 - quarterMin s.1 * 4]
def crossSideTotal (μ : TaggedIndex D depth4 → rowProfile) (b : Bool) (g : TaggedIndex D depth4) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else routedValue b (μ (permuteTaggedIndex b p g)) p : ℕ) : ℝ)
def endpointCutWeight (μ : TaggedIndex D depth4 → rowProfile) (b : Bool) : ℝ := ∑ g, crossSideTotal μ b g ^ 2
def opt (μ : TaggedIndex D depth4 → rowProfile) : Bool := decide (endpointCutWeight μ true < endpointCutWeight μ false)
lemma quarterMin_mul_le (s : ℕ × ℕ) : quarterMin s * 4 ≤ min s.1 s.2 := by
  exact Nat.div_mul_le_self _ _
lemma opt_le (μ : TaggedIndex D depth4 → rowProfile) (b : Bool) : endpointCutWeight μ (opt μ) ≤ endpointCutWeight μ b := by
  by_cases h : endpointCutWeight μ true < endpointCutWeight μ false <;> cases b <;> simp [opt, h] <;> linarith
lemma quadratic_budget_ineq {c J w s : ℝ} (hIndexJ : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 +
      17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  rcases h with h | h <;>
    nlinarith [mul_nonneg hIndexJ (sub_nonneg.2 hc), mul_nonneg hIndexJ hw, mul_nonneg hIndexJ hs,
    mul_nonneg (hIndexJ.trans hc) hIndexJ, mul_nonneg (hIndexJ.trans hc) hw, mul_nonneg (hIndexJ.trans hc) hs,
    mul_nonneg (sub_nonneg.2 h) hw, mul_nonneg (sub_nonneg.2 h) hs, sq_nonneg (w - 8),
    sq_nonneg (s - 8),
    sq_nonneg c, sq_nonneg w, sq_nonneg s]
lemma potential_true_le (μ : TaggedIndex D depth4 → rowProfile) :
    4 * endpointCutWeight μ true ≤ ∑ g, 17 / 2 * ((routedValue true (μ g) 1 : ℝ) ^ 2 +
      ((routedValue true (μ g) 2 : ℝ) ^ 2 + 16 * (routedValue true (μ g) 3 : ℝ) ^ 2) +
      16 * (routedValue true (μ g) 4 : ℝ) ^ 2) := by
  have cs (a b c d x : ℝ) (h : x = a + b + c + d) :
      4 * x ^ 2 ≤ 17 / 2 * (a ^ 2 + b ^ 2 + 16 * c ^ 2 + 16 * d ^ 2) := by
    subst h
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 16 * c), sq_nonneg (a - 16 * d),
      sq_nonneg (b - 16 * c), sq_nonneg (b - 16 * d), sq_nonneg (c - d)]
  rw [endpointCutWeight, Finset.mul_sum]
  refine (Finset.sum_le_sum fun g _ => cs (routedValue true (μ g) 1) (routedValue true (μ (permuteTaggedIndex true 2 g)) 2)
    (routedValue true (μ (permuteTaggedIndex true 3 g)) 3) (routedValue true (μ (permuteTaggedIndex true 4 g)) 4) _ ?_).trans_eq ?_
  · simp [crossSideTotal, Fin.sum_univ_five, sd, permuteTaggedIndex]
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc,
      fun p => (reorient_involutive (D := D) (depth4 := depth4) true p).bijective.sum_comp
        fun g => (routedValue true (μ g) p : ℝ) ^ 2]
lemma optimal_cost_le_sum_sq (μ : TaggedIndex D depth4 → rowProfile)
    (h : ∀ g, ∃ J : ℕ, J ≤ quarterMin (μ g).1 ∧ (μ g).2 true + J = 8 * quarterMin (μ g).1 ∧
    (μ g).2 false = 3 * quarterMin (μ g).1 + 5 * J) : endpointCutWeight μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (TaggedIndex D depth4) := by
  have k2 : 316 * endpointCutWeight μ false + 4 * endpointCutWeight μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add le_rfl (potential_true_le μ)).trans ?_
    rw [endpointCutWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨J, hIndexJ, h1, h2⟩ := h g
    have := quadratic_budget_ineq (c := quarterMin (μ g).1) (J := J) (w := ((μ g).1.1 - quarterMin (μ g).1 * 4 : ℕ))
      (s := ((μ g).1.2 - quarterMin (μ g).1 * 4 : ℕ)) (by positivity) (by exact_mod_cast hIndexJ) (by positivity)
      (by positivity) (by unfold quarterMin; norm_cast; omega)
    simp [crossSideTotal, Fin.sum_univ_five, sd, routedValue, permuteTaggedIndex, h2, show (μ g).2 true = 8 * quarterMin (μ g).1 - J by omega,
      Nat.cast_sub (by omega : J ≤ 8 * quarterMin (μ g).1),
      Nat.cast_sub ((quarterMin_mul_le (μ g).1).trans (min_le_left _ _)),
      Nat.cast_sub ((quarterMin_mul_le (μ g).1).trans (min_le_right _ _))] at this ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at k2
  linarith [opt_le μ true, opt_le μ false, (by positivity : (0 : ℝ) ≤ card (TaggedIndex D depth4))]
def trimProfile (s : rowProfile) (f : ℕ) : rowProfile := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma rowWeight_le_trim (μ : TaggedIndex D depth4 → rowProfile) (f : TaggedIndex D depth4 → ℕ) (b g) :
    crossSideTotal μ b g ≤ crossSideTotal (fun g => trimProfile (μ g) (f g)) b g + 5 * f (permuteTaggedIndex b 2 g) := by
  unfold crossSideTotal
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, routedValue, trimProfile] <;> omega
lemma sq_add_le_weighted {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  nlinarith [mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b)), (by
    linear_combination (δ * a ^ 2 - 2 * a * b) * inv_mul_cancel₀ hδ.ne' :
      δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2)]
lemma opt_potential_le {δ : ℝ} (hδ : 0 < δ) (μ : TaggedIndex D depth4 → rowProfile) (f : TaggedIndex D depth4 → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ quarterMin (μ g).1 ∧ (μ g).2 true + J = 8 * quarterMin (μ g).1 ∧
      (μ g).2 false = 3 * quarterMin (μ g).1 + 5 * J + 5 * f g) : endpointCutWeight μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (TaggedIndex D depth4)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  have hTrimProfileSpec := optimal_cost_le_sum_sq (fun g => trimProfile (μ g) (f g)) fun g => by
    obtain ⟨J, h1, h2, h3⟩ := h g
    exact ⟨J, h1, h2, by simp only [trimProfile, cond_false]; omega⟩
  have k2 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (rowWeight_le_trim μ f (opt fun g => trimProfile (μ g) (f g)) g) 2).trans
    (sq_add_le_weighted hδ)
  have hOptTrimSpec := opt_le μ (opt fun g => trimProfile (μ g) (f g))
  simp only [endpointCutWeight, trimProfile, Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow,
    fun b => (reorient_involutive (D := D) (depth4 := depth4) b 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    at hTrimProfileSpec k2 hOptTrimSpec ⊢
  nlinarith [k2, mul_le_mul_of_nonneg_left hTrimProfileSpec (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_nonneg (by linarith [inv_pos.2 hδ] : (0 : ℝ) ≤ 1 + δ⁻¹)
      (by positivity : (0 : ℝ) ≤ ∑ g, (f g : ℝ) ^ 2)]
end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
