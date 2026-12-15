/- Reading edition
Shows that shifting both variables of a rational bivariate polynomial commutes with base
change to ℂ as a ring equivalence, so absolute irreducibility is preserved under
translation.
-/

module
public import P.Arithmetic.C.CurveCountingInputStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

namespace ShiftPreservesAbsIrreducible

def shiftEquiv {R : Type*} [CommRing R] (a b : R) : R[X][X] ≃+* R[X][X] :=
  (mapEquiv (algEquivAevalXAddC a).toRingEquiv).trans (algEquivAevalXAddC (C b)).toRingEquiv

theorem translate_equiv_apply {R : Type*} [CommRing R] (a b : R) (G : R[X][X]) :
    shiftEquiv a b G = (G.map (compRingHom (X + C a))).comp (X + C (C b)) := by
  have h : ((algEquivAevalXAddC a).toRingEquiv : R[X] →+* R[X]) = compRingHom (X + C a) := by
    refine RingHom.ext fun p => ?_
    simp [algEquivAevalXAddC_apply, comp_eq_aeval]
  simp [shiftEquiv, mapEquiv_apply, h, algEquivAevalXAddC_apply, comp_eq_aeval]

theorem complex_map_comp_translate (a : ℚ) :
    (mapRingHom (algebraMap ℚ ℂ)).comp (compRingHom (X + C a)) =
      (compRingHom (X + C (algebraMap ℚ ℂ a))).comp (mapRingHom (algebraMap ℚ ℂ)) := by
  refine RingHom.ext fun p => ?_
  simp [map_comp]

theorem map_shift_eq_shift_equiv (G : ℚ[X][X]) (a b : ℚ) :
    (shift G a b).map (mapRingHom (algebraMap ℚ ℂ)) =
      shiftEquiv (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b) (G.map (mapRingHom (algebraMap ℚ ℂ))) := by
  rw [translate_equiv_apply, shift, map_comp, map_map, complex_map_comp_translate, ← map_map]
  simp

end ShiftPreservesAbsIrreducible

open ShiftPreservesAbsIrreducible in
theorem shift_preserves_abs_irreducible : ShiftPreservesAbsIrreducible := by
  intro G a b hG
  unfold absolutelyIrreducible at hG ⊢
  rw [map_shift_eq_shift_equiv]
  exact (MulEquiv.irreducible_iff (shiftEquiv (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b))).2 hG

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
