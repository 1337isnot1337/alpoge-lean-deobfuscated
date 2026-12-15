/- Reading edition
Defines the one-variable complex with differential X and a nonzero Čech cochain given by
the inverse monomial, showing it is bounded and supported, illustrating sharpness of a
twist hypothesis.
-/

module
public import P.AbelianHeights.L.LaurentCechComplexSetup

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial

variable (B : Type*) [CommRing B]

def koszulOneVariable : GradedFreeComplex (Fin 1) B where
  rank j := if j ≤ 1 then 1 else 0
  twist j _ := j
  diff j := Matrix.of fun _ _ => if j = 0 then X 0 else 0
  homogeneous j k l h := by
    by_cases hj : j = 0
    · subst hj
      exact ⟨1, by simp, by simpa using isHomogeneous_X B (0 : Fin 1)⟩
    · exact absurd (by simp [hj]) h
  diff_mul_diff j := Matrix.ext fun k l => by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp

theorem koszulOneVariable_diff_ne_zero [Nontrivial B] :
    (koszulOneVariable B).diff 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by simp [koszulOneVariable]⟩)
    ⟨0, by simp [koszulOneVariable]⟩
  simp [koszulOneVariable, X_ne_zero] at this

def inverseXCochain : Finset (Fin 1) → Unit → LaurentRing (Fin 1) B :=
  fun J _ => if J = {0} then AddMonoidAlgebra.single (fun _ => -1) 1 else 0

theorem inverseXCochain_bounded_ne_zero [Nontrivial B] :
    IsCochainSupported 1 (inverseXCochain B) ∧ inverseXCochain B {0} () ≠ 0 := by
  refine ⟨⟨fun J hIndexJ => ?_, fun J l a ha i hi => ?_⟩, by simp [inverseXCochain]⟩
  · by_contra hc
    exact hIndexJ (funext fun _ => by simp [inverseXCochain, show J ≠ {0} from
      fun h => hc (by simp [h])])
  · have hIndexJ : J = {0} := by
      by_contra hIndexJ
      simp [inverseXCochain, hIndexJ] at ha
    exact absurd (by fin_cases i; simp [hIndexJ]) hi

end ArithmeticCore.AbelianHeights2.AlgebraicTools
