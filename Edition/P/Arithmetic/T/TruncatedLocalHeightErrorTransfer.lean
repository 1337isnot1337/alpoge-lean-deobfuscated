/- Reading edition
Transfers a truncated sum inequality between locally comparable height functions, using a
lower bound to enlarge the height coefficient and tracking the resulting logarithmic
errors.
-/

module
public import P.Arithmetic.S.SummedPlaceErrorBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2

theorem truncated_height_sum_le (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (N N'' : ℕ+) (lK2 lA2 factorialBoundedForms hFixPair onePlusLogAbsDiscriminant weightedDirectionalDerivative : IndexSet F → ℝ)
    (T : Finset (IndexSet F)) (m g : ℕ) (ε E₀ : ℝ) (hm : 0 < m) (hε : 1 / ((g : ℝ) + 1) ≤ ε)
    (hfK : factorialBoundedForms.support.Finite) (hfA : hFixPair.support.Finite) (hK : ∀ w, |lK2 w - factorialBoundedForms w| ≤ Real.log (w.bound N))
    (hA : ∀ w, |lA2 w - hFixPair w| ≤ Real.log (w.bound N)) (hD : ∀ w ∈ T, onePlusLogAbsDiscriminant w ≤ weightedDirectionalDerivative w + Real.log (w.bound N))
    (hB : (∑ᶠ w, factorialBoundedForms w) + ∑ w ∈ T, (weightedDirectionalDerivative w - w.logNorm2) ≤ 1 / ((g : ℝ) + 1) * ∑ᶠ w, hFixPair w + E₀)
    (hSetAux : -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w, hFixPair w) :
    (∑ᶠ w, lK2 w) + ∑ w ∈ T, (onePlusLogAbsDiscriminant w - w.logNorm2) ≤
      E₀ + ε * ∑ᶠ w, lA2 w + 2 * finrank ℚ F * ((2 + ε) * Real.log (N : ℕ) + ε * Real.log (N'' : ℕ)) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := Real.log (N : ℕ) with hLDef
  set L'' : ℝ := Real.log (N'' : ℕ) with hLogDef2
  set S : ℝ := ∑ᶠ w, hFixPair w with hS
  have hLBound : 0 ≤ L := Real.log_natCast_nonneg _
  have hLogNonneg31 : 0 ≤ L'' := Real.log_natCast_nonneg _
  have hdNonneg : 0 ≤ d := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hKs := (finite_support_and_finsum_error hL N lK2 factorialBoundedForms hfK hK).2
  have hAs := (finite_support_and_finsum_error hL N lA2 hFixPair hfA hA).2
  rw [abs_le] at hKs hAs
  have hT : ∑ w ∈ T, (onePlusLogAbsDiscriminant w - w.logNorm2) ≤ ∑ w ∈ T, (weightedDirectionalDerivative w - w.logNorm2) + 2 * d * L := by
    have h1 : ∑ w ∈ T, (onePlusLogAbsDiscriminant w - w.logNorm2) ≤ ∑ w ∈ T, ((weightedDirectionalDerivative w - w.logNorm2) + Real.log (w.bound N)) :=
      Finset.sum_le_sum fun w hw => by linarith [hD w hw]
    rw [Finset.sum_add_distrib] at h1
    linarith [sum_log_bound_le hL N T]
  have hSAux6 : 1 / ((g : ℝ) + 1) * S ≤ ε * S + 2 * ε * d * L'' := by
    rcases le_or_gt 0 S with h0 | h0
    · have : 0 ≤ 2 * ε * d * L'' := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hPowLeS : (m : ℝ) * S ≤ S := by nlinarith
      have hneg : 1 / ((g : ℝ) + 1) * S < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      have : -(2 * d * L'') ≤ S := le_trans hSetAux hPowLeS
      nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  have hSumBound17 : ε * S ≤ ε * ∑ᶠ w, lA2 w + 2 * ε * d * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show S ≤ ∑ᶠ w, lA2 w + 2 * d * L by linarith) hε0.le]
  nlinarith

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
