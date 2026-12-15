/- Reading edition
Derives that a function of polynomial growth on a prime variety locus with u nonvanishing
agrees with a ratio f/g of polynomials. It combines a left terminal condition with a
paired pointwise condition.
-/

import P.Varieties.A.AlgebraicOrLogFormsAlternative
import P.Varieties.P.PolynomialGrowthAndAlgebraicSpecialization

set_option autoImplicit false
namespace ProjectiveVarieties2
open MvPolynomial ArithmeticCore ArithmeticCore.Hyperbolic2

theorem polynomial_growth_rationality : ExistsPeriodRepresentationWithDenominator → polynomialGrowthRepresentation → PolynomialGrowthRationality := by
  intro hSiegelLemma hgProfile N P u y B k pr hUnit hHolo hGraph
  obtain ⟨K, _, _, π, hPiIff, fr⟩ := Analytic7.field P pr
  obtain ⟨n, ξ, hXiSpec⟩ := Analytic7.exists_transcendenceBasis_fin fr
  obtain ⟨x, x0, x1, hTransport⟩ := Analytic7.transportModel fr
  obtain ⟨t, Δ, Z, ⟨hd, ⟨Q, hQ, -, hCoordWeight⟩, -⟩, hS⟩ := hSiegelLemma ℂ K (Option (Fin N)) n ξ (fun o => o.elim (π u)⁻¹ fun i => π (X i))
    ⟨⟨N, x, x0, x1, hTransport⟩⟩ hXiSpec
  choose S hS using hS
  have hd' : Δ = Z.additional_joint_input_proof := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _))).symm
  subst hd' hQ'
  obtain ⟨h, h1, h2, h3⟩ := Analytic7.exists_algebraic_function_representation fr (W := Z.periodPoints2) (Ω := {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0}) Z.monic ((map_ne_zero_iff _ hXiSpec.1).2 Z.hDisc7) hCoordWeight
    (fun z => hUnit ((hPiIff u).1 z)) (fun i => hS (some i)) (hS none) (fun _ => Iff.rfl) (fun x a b => ⟨fun f m => a f ((hPiIff f).2 m), b⟩) hHolo
    fun x m => hGraph x m.1 m.2
  obtain ⟨e, he⟩ := hgProfile n Z
  obtain ⟨F, -, hF⟩ := he h (fun U σ s => h1 U σ s.2.1 s.2.2) h2
  obtain ⟨f, g, hfg, H⟩ := h3 F e hF
  exact ⟨f, g, fun m => hfg ((hPiIff g).2 m), fun z hz => H z fun f a => hz f ((hPiIff f).1 a)⟩

end ProjectiveVarieties2
