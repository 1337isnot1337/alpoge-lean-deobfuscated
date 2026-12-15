/- Reading edition
Produces computable irredundant enumerations of abelian varieties up to isomorphism, for
each degree bound under the Gaussian hypothesis and uniformly under effective tangent
bounds, and transfers this to equivalent form finiteness.
-/

import P.Periods.C.ComputableThetaPresentationBounds
import P.Periods.C.CertificateComparisonAndIsomorphism
import P.Periods.C.ComputableEquivariantFormComparison
import P.Periods.C.ComputableCertificateEquationSearch
import P.AdditionalResults.I.IrredundantEnumerationTransfer

namespace PeriodLatticeRealization

open AbelianVarietyGalois

variable [Primcodable AlgNumbers]

theorem EffectiveEightfoldThetaHeight.computable_enumerations_of_bounds (field : fieldOpsComputable) {β : ℕ → ℕ} (h : EffectiveEightfoldThetaHeight β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsIrredundantPeriodEnumeration R b := by
  have covers := padded_refines_of_polarization exists_period_data_and_finite_fixers (h.period_descent_of_effective_height hβ)
  obtain ⟨q, H, hq, hH, q₀, hQ0Spec⟩ := exists_computable_presentation_bounds hβ exists_period_data_and_finite_fixers galois_descent_of_period_matrices covers
    (transfer_effective_cover_theta_bound hβ (h.auxiliary_bound_of_effective_height hβ)) theta_reduction_criterion inertia_discriminant_criterion lattice_theta_spanning
  obtain ⟨B, hB, small⟩ := exists_computable_equivariant_bound hβ (transfer_computable_period_bounds hβ h)
  exact exists_computable_equation_search field (D := fun n q => 4 ^ B n (q * q))
    (Computable2.tailComplementSum.pow (.const 4) (hB.comp .fst (Computable2.tailComplementSum.mul .snd .snd))) hH hq q₀ covers isomorphic_of_linked_certificates small.comparison_bound_of_power_bound hQ0Spec

theorem exists_computable_irredundant_enumeration (field : fieldOpsComputable) (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) (b : ℕ) :
    ∃ R, Computable R ∧ IsIrredundantPeriodEnumeration R b :=
  have ⟨_, _, h, level⟩ := exists_divisible_theta_estimates h
  ((eightfold_height_of_divisible_levels h level b).computable_enumerations_of_bounds field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgNumbers] in
theorem computable_irredundant_enumerations : irredundantEnumerationStatement := fun field => ⟨fun h => exists_computable_irredundant_enumeration field (.inl h), fun h =>
  ((eightfold_height_of_effective_tangent h).computable_enumerations_of_bounds field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end PeriodLatticeRealization

theorem PeriodLatticeMain.computable_irredundant_enumerations : PeriodLatticeMain.irredundantEnumerationStatement :=
  PeriodLatticeMain.irredundant_enumeration_of_bridge PeriodLatticeRealization.computable_irredundant_enumerations
