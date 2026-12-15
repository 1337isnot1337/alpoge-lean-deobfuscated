/- Reading edition
Uses local generators of the marked ideal and closure of local units under multiplication
and division to establish compatibility of the family equations.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry WeightedCopyFamily NodalFamily2 Filter

namespace pointed_family_equation_compatibility
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem is_unit_div (h : IsUnitAt2 y f) (h' : IsUnitAt2 y g) : IsUnitAt2 y (f / g) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem mul (h : IsUnitAt2 y f) (h' : IsUnitAt2 y g) : IsUnitAt2 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

end pointed_family_equation_compatibility
open pointed_family_equation_compatibility

theorem pointed_family_equation_compatibility : MarkedTransitionInput := by
  intro b Φ
  have l := b.localEquation Φ.X
  have co : HasLocallyUnitRatios Φ.f := fun y => by
    obtain ⟨U, h, a, m, -, u⟩ := Φ.equation2 y
    filter_upwards [U.1.2.mem_nhds m, (l.1 _).2.1.mem_nhds (u y m)] with z hz e
    have := is_unit_div (u z hz) e
    rwa [div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 (u y m).1).1] at this
  refine ⟨co, fun y => ?_, fun y => ?_⟩
  · filter_upwards [co y, (b.almostSuperadditive Φ.toNodalFamily2 y).2.1] with z e e'
    have := is_unit_div e' e
    rwa [div_div_div_comm] at this
  obtain ⟨U, h, a, m, k, u⟩ := Φ.equation2 y
  obtain ⟨n, n'⟩ := div_ne_zero_iff.1 (u y m).1
  obtain ⟨r, r'⟩ := l.2.2 U h a y m
  refine ⟨?_, ?_⟩
  · have := mul_mem r (u y m).2.2
    rwa [← div_eq_mul_inv, div_div_cancel₀ n] at this
  · have s : y ∈ Set.range Φ.z ↔ y ∉ Φ.X.basicOpen a := by
      rw [← Φ.z.isClosedEmbedding.isClosed_range.closure_eq, ← Φ.z.support_ker, SetLike.mem_coe,
        Scheme.IdealSheafData.mem_support_iff_of_mem m, k, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
      rfl
    rw [s, not_not, ← r']
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := mul (u y m) e
      rwa [div_mul_cancel₀ _ n'] at this
    · have := is_unit_div e (u y m)
      rwa [div_div_cancel₀ n] at this

end ArithmeticCore.SmoothCurveData.MainAssembly
