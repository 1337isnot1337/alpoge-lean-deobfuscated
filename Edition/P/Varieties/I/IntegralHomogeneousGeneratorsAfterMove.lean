/- Reading edition
Shows that after a suitable linear change of coordinates a homogeneous ideal admits degree
D generators with integral coefficients over a valuation ring, using spans of integral
homogeneous generators.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.I.IntegralGeneratorsOfHomogeneousIdeals
import P.Varieties.N.NumberFieldCoefficientLemmas

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.B ProjectiveVarieties2.B.IntegralGenerators

namespace ProjectiveVarieties2.D

theorem ValuationIdeal.up {N D : ℕ} {K J : Type} [Field K] [Fintype J] {O : ValuationSubring K} {I : Ideal (Poly2 N K)} {G : J → Poly2 N O}
    (h : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous D) : spansDegreePart D I (quarterMin O.subtype G) := fun f => by
  have a := fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨fun m => (Submodule.span_le (p := I.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K D)).2
    (Set.range_subset_iff.2 fun j => ⟨(a j).1, (a j).2.map _⟩) m, fun m => ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) f.coeffs
  obtain ⟨f₀, e⟩ := ProjectiveVarieties2.E.NumberFieldCoefficientLemmas.lift O.subtype (p := C (b.1 : K) * f) fun α => by
    rw [coeff_C_mul]
    by_cases z : f.coeff α = 0
    · exact ⟨0, by rw [z, mul_zero, map_zero]⟩
    · exact hb _ (coeff_mem_coeffs α z)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 ((h f₀).2 ⟨by rw [e]; exact I.mul_mem_left _ m.1,
    .of_map O.subtype_injective (by rw [e]; exact m.2.C_mul _)⟩)
  rw [← Submodule.smul_mem_iff _ (show (b.1 : K) ≠ 0 from fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)), smul_eq_C_mul, ← e, ← hc, map_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem exists_integral_generators_after_move : GeometricHypotheses → homogeneousIntegralSpan → residueGeneratorsClosed → uniformGeneratorDegree := by
  intro o hFirst ⟨boundFn, _, hSection9⟩ N n d
  have k := o.toDirectionsIncluded.toFormLaws.toEquationLaws
  obtain ⟨hBound, hSection9⟩ := hSection9 (N + d)
  generalize boundFn (N + d) = D at hBound hSection9
  refine ⟨D, (degreeMonomials N D).card, fun K _ _ T I ⟨hT, cut, gt, red⟩ => ?_⟩
  have m₀ : importedIsModel n d 0 0 I := ⟨cut, hT.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (hT.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.additionLawsExistIff N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans hBound)
  refine ⟨fun g G h => ?_, fun O t => ?_⟩
  · obtain ⟨e, -, f, pr⟩ := generators_saturate_and_stay_prime k o.saturation6 ((k.hEquationTransfer N n 0 0 K I g).2 D m₁) (G := G) (fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩))
      fun f p => mem_gen_of_mem_span ((h f).2 p)
    obtain ⟨R, _, _, x, hX, hStage, ge⟩ := o.periodExport N n D K _ _ f (pr _)
    exact ⟨e, f, R, _, _, x, hX, hStage, ge, gt R _ (isFunctionField_mulVec_of_move k e hX)⟩
  · obtain ⟨g, h⟩ := red O t
    obtain ⟨G, e⟩ := (hFirst N D K O (move g I)).1
    exact ⟨g, _, ValuationIdeal.up e, G, rfl, (hSection9 N n d 0 0 K O _ le_rfl ((k.hEquationTransfer N n 0 0 K I g).2 d m₀) h _ G e).1⟩

end ProjectiveVarieties2.D
