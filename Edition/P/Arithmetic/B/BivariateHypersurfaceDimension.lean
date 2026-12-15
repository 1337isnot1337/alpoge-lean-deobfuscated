/- Reading edition
Shows the multivariate image of a nonzero bivariate polynomial is nonzero and, since the
polynomial ring in two variables has Krull dimension 2, its quotient has dimension at most
one.
-/

module
public import P.Arithmetic.C.CurveCountingReductionStatements
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

namespace BivariateQuotientDimLeOne

theorem aeval_toMv_eq_self (G : ℚ[X][X]) :
    MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X]) (doublingHom G) = G := by
  unfold doublingHom
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom
    (MvPolynomial.X 1)
  have hC : ((MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] : Fin 2 → ℚ[X][X])).toRingHom.comp
      (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) = Polynomial.C := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h hC
  rw [h, hC]
  simp

theorem toMv_ne_zero {G : ℚ[X][X]} (hG : G ≠ 0) : doublingHom G ≠ 0 := by
  intro h
  apply hG
  rw [← aeval_toMv_eq_self G, h, map_zero]

theorem krullDim_bivariate_eq_two : ringKrullDim (MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

end BivariateQuotientDimLeOne

open BivariateQuotientDimLeOne in
theorem hypersurface_dim_le_one : BivariateQuotientDimLeOne := by
  intro G hG
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (toMv_ne_zero hG))
  rw [krullDim_bivariate_eq_two] at h
  generalize ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {doublingHom G}) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have ha : a + 1 ≤ 2 := WithBot.coe_le_coe.mp h
    have hb : a ≤ 1 := (ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rwa [one_add_one_eq_two])
    exact_mod_cast hb

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
