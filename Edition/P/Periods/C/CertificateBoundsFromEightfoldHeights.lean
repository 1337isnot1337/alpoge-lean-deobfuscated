/- Reading edition
Combines Galois descent of period matrices, polarization refinement, cover theta bounds,
theta reduction and inertia criteria to turn a computable effective eightfold theta height
into computable certificate bounds.
-/

import P.Periods.E.EffectiveThetaCertificateConstruction
import P.Periods.P.ParityClassThetaReduction
import P.Periods.C.ComputableAlgebraicNumbersAndSearch
import P.Periods.T.TorsionClassLatticeCriterion
import P.Periods.T.ThetaSpanningProof
import P.Periods.D.DecidingInertiaFixityByDiscriminants
import P.Periods.C.ConstantBoundConsequences

namespace PeriodLatticeRealization

open AbelianVarietyGalois

theorem EffectiveEightfoldThetaHeight.certificate_bound_of_eightfold_height {β : ℕ → ℕ} (h : EffectiveEightfoldThetaHeight β) (hβ : Computable β) :
    HasComputableCertificateBound β :=
  computable_certificate_bound2 hβ exists_period_data_and_finite_fixers galois_descent_of_period_matrices (padded_refines_of_polarization exists_period_data_and_finite_fixers (h.period_descent_of_effective_height hβ))
    (transfer_effective_cover_theta_bound hβ (h.auxiliary_bound_of_effective_height hβ)) theta_reduction_criterion inertia_discriminant_criterion lattice_theta_spanning

theorem constant_bound_of_gaussian_or_theta [Primcodable AlgNumbers] (field : fieldOpsComputable) (search : HasComputableEncodingSearch)
    (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) (b : ℕ) : abelianVarietyEnumeration fun _ => b :=
  have ⟨_, _, h, level⟩ := exists_divisible_theta_estimates h
  bound_of_soundness_completeness field (.const b) (statement_of_good_tables theta_reduction_criterion)
    ((eightfold_height_of_divisible_levels h level b).certificate_bound_of_eightfold_height (.const b)) search

theorem main_of_search (search : HasComputableEncodingSearch) : enumerationStatement :=
  ⟨exists_computable_algebraic_encoding, fun field => ⟨fun h => constant_bound_of_gaussian_or_theta field search (.inl h), fun h =>
    bound_of_soundness_completeness field .id (statement_of_good_tables theta_reduction_criterion) ((eightfold_height_of_effective_tangent h).certificate_bound_of_eightfold_height .id) search⟩⟩

end PeriodLatticeRealization
