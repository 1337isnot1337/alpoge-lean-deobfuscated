/- Reading edition
Proves a function regular at a point of an affine open is a fraction of functions regular
on that open with denominator a unit at the point, using germs at primes.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements
import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory ArithmeticCore.V.SchemeSetting2

namespace RegularFractionOnAffine

private theorem isUnit_germ_of_not_mem {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) {s : Γ(X, U)} (hs : s ∉ p.asIdeal) :
    IsUnit (X.presheaf.germ U (hU.fromSpec p) (from_spec_mem hU p) s) := by
  have hx : hU.fromSpec p ∈ U := from_spec_mem hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  exact IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec p))
    (⟨s, hs⟩ : p.asIdeal.primeCompl)

end RegularFractionOnAffine

open RegularFractionOnAffine in
theorem regular_fraction_on_affine : RegularFractionOnAffine := by
  intro k _ V U x f hx hf
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨s, hs, a, ha⟩ := (is_regular_at_from_spec_iff hU p f).1 hf
  have hreg : ∀ c : Γ(V.X, U.1), ∀ y ∈ U.1, IsRegularAt2 y (V.X.germToFunctionField U.1 c) :=
    fun c ↦ (mem_range_germ_to_function_field_iff hU _).1 ⟨c, rfl⟩
  refine ⟨V.X.germToFunctionField U.1 a, V.X.germToFunctionField U.1 s,
    fun y hy ↦ ⟨hreg a y hy, hreg s y hy⟩, ?_, ha.symm⟩
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (from_spec_mem hU p) s,
    Variety2.isUnitAt_algebraMap_iff]
  exact isUnit_germ_of_not_mem hU p hs

end ArithmeticCore.Complete2
