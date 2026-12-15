/- Reading edition
Computes the dimension of the c-th pluricanonical space as (2c−1)(g−1) for genus at least
two and uses it to prove the short off diagonal reduction step.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module

namespace PluricanonicalDimension2

theorem finrank_pluricanonical_eq (hL : FunctionFieldInputs) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (X : Frame Ω F) (hg : 2 ≤ genus2 Ω F) {c : ℤ} (hc : 2 ≤ c) :
    (finrank Ω (X.R c 0) : ℝ) = (2 * c - 1) * ((genus2 Ω F : ℝ) - 1) := by
  have hK := hL.degreeAdd Ω F X
  have hDegEq : (c • X.K + 0).indexWeight = c * (2 * (genus2 Ω F : ℤ) - 2) := by
    rw [add_zero, Divisor2.degree_zsmul, hK]
  have hlt : 2 * (genus2 Ω F : ℤ) - 2 < (c • X.K + 0).indexWeight := by
    rw [hDegEq]
    have : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
    nlinarith
  have h := hL.weightData Ω F (c • X.K + 0) hlt
  rw [hDegEq] at h
  have h' : ((finrank Ω (X.R c 0) : ℤ) : ℝ) =
      ((c * (2 * (genus2 Ω F : ℤ) - 2) + 1 - genus2 Ω F : ℤ) : ℝ) := by
    rw [← h]; rfl
  push_cast at h'
  rw [h']
  ring

end PluricanonicalDimension2

theorem height_bound_of_local_estimates3 : ShortOffDiagonalStep := by
  intro hL hA hB hM L Ω F _ _ _ _ _ _ t ht hg C c hc
  have hr := PluricanonicalDimension2.finrank_pluricanonical_eq hL C.X hg hc
  have hpos : (0 : ℝ) < finrank Ω (C.X.R c 0) := by
    rw [hr]
    have : (2 : ℝ) ≤ genus2 Ω F := by exact_mod_cast hg
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have hRNeBot : C.X.R c 0 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    simp at hpos
  obtain ⟨hPairForm, -⟩ := hB L Ω F t ht hg C c hc
  obtain ⟨v, hv, hHeightLe, hEvalSmul⟩ := (hA.degree L Ω t ht F F F).small (C.ν c) (C.X.R c 0) 1 hPairForm hRNeBot one_pos
  refine ⟨v, hv, hHeightLe, ?_⟩
  rw [← (hM L Ω F t ht hg C).2.2 c hc, ← hr]
  rw [div_sub_one hpos.ne', div_le_iff₀ hpos] at hEvalSmul
  linarith

end ArithmeticCore.ValuedFunctionFields.Height
