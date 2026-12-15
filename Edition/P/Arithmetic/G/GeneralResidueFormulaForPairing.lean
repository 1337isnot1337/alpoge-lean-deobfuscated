/- Reading edition
Shows quadratic differentials in R 2 0 have order at least −2K_P everywhere and uses this
to extend the residue formula for the pairing to arbitrary admissible pole data.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace ResidueFormula

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem order_bound_of_mem_quadratic_sections (hC : FunctionFieldInputs) (X : Frame k F) (P : Place5 k F) {q : F} (hq : q ∈ X.R 2 0) :
    P.OrderAtLeast3 (0 - 2 * X.K P) q := by
  have h := (hC.spaceMono k F _ q).1 hq P
  simpa [Finsupp.add_apply, Finsupp.smul_apply] using h

end ResidueFormula

open ResidueFormula in
theorem residue_formula_general : ResidueFormulaStep := by
  intro hC hConsequence hExtra k F _ _ _ _ X d a D z N hl hp q hq
  have hM := hC.existence3
  unfold derivationResidueSum
  rw [finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have hz := (hp.1 P hP).1
    obtain ⟨localData, -, -, -, hValCrit, -, -, -, hK, hres⟩ := hConsequence k F X P (z P) hz
    have hEvalPt := P.order_uniformizer hC.valNeZero
    have hdiff := ((hExtra k F X d a hl).2 P (z P) hz).2.2.1 P.uniformizer5 hEvalPt
    have hTail25 := order_bound_of_mem_quadratic_sections hC X P hq
    have hOrderDiff : P.OrderAtLeast3 (0 - 1 * X.K P) (q * (a P.uniformizer5 / X.D P.uniformizer5 - a (z P) / X.D (z P))) := by
      have := P.bounded_mul67 hM hTail25 hdiff
      convert this using 1; ring
    have hreg := (hK 1 0 _).1 hOrderDiff
    have hValNeg := (hValCrit 0 _).1 (by simpa using hreg) (-1) (by norm_num)
    rw [hres]
    have key : q * a P.uniformizer5 / X.D P.uniformizer5 / X.D (z P) = q / X.D (z P) ^ 2 * a (z P) +
        q * (a P.uniformizer5 / X.D P.uniformizer5 - a (z P) / X.D (z P)) / X.D (z P) := by
      ring
    rw [key, localData, hValNeg, add_zero]
  · intro P hP
    by_contra hPD
    apply hP
    have hEvalPt := P.order_uniformizer hC.valNeZero
    obtain ⟨-, -, -, -, -, -, -, -, hK, -⟩ := hConsequence k F X P P.uniformizer5 hEvalPt
    have hTail25 := (hK 2 0 q).1 (order_bound_of_mem_quadratic_sections hC X P hq)
    have h1 : P.OrderAtLeast3 0 (q / X.D P.uniformizer5 ^ (2 : ℤ) * a P.uniformizer5) := by
      simpa using P.bounded_mul67 hM hTail25 (hp.2 P hPD)
    have h2 : P.OrderAtLeast3 (0 - 1 * X.K P) (q * a P.uniformizer5 / X.D P.uniformizer5) := by
      refine (hK 1 0 _).2 ?_
      convert h1 using 1; simp only [zpow_one, zpow_two]; ring
    exact hC.basisSpec k F X P _ (by simpa using h2)

end ArithmeticCore.ValuedFunctionFields.Conjugation
