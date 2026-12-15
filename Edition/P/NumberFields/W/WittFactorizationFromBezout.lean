/- Reading edition
Uses a Bézout identity and compatibility of evaluation at (0, 1) with coefficient maps to
obtain a Witt factorization with distinct zeroth root coordinates.
-/

import P.NumberFields.B.BinaryFormRadicalReductionStatements
import P.Arithmetic.W.WittVectorBinaryFormSplitting
import P.Arithmetic.B.BinaryDehomogenizationCoefficients

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open MvPolynomial ArithmeticCore.SquarefreeHomogeneousForm

namespace WittFactorizationOfBezout

theorem eval_zero_one_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end WittFactorizationOfBezout

open WittFactorizationOfBezout in
theorem exists_witt_factorization : WittFactorizationOfBezout := by
  intro F _ _ p _ σ q G Target2 u w hq hG hrel hg hΔ
  have hRealization : evalBinaryForm (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_zero_one_map σ G
  have hMapEq12 : u.map σ * dehomogenizeAtFirstOne (map σ G) + w.map σ * Polynomial.derivative (dehomogenizeAtFirstOne (map σ G)) =
      Polynomial.C (σ Target2) := by
    rw [DehomogenizationIdentities.dehomogenize_first_map, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := witt_form_splitting p q (map σ G) hq (hG.map σ) (hRealization ▸ hg) (σ Target2) (u.map σ) (w.map σ) hΔ hMapEq12
  exact ⟨θ, hinj, by rw [hfac, hRealization]; rfl⟩

end ArithmeticCore.NumberFields.CoordDual
