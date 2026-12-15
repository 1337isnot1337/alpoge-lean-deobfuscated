/- Reading edition
Proves that a common period polynomial encoding implies isomorphism and assembles
computable encoding searches under alternative height hypotheses.
-/

import P.Periods.C.CertificatePredicateComputability
import P.Periods.C.ComputablePeriodEncodingSearch
import P.Periods.C.CertificateBoundsFromEightfoldHeights
import P.Periods.A.AbelianVarietyIsomorphismFromCharts

namespace PeriodLatticeRealization

open AbelianVarietyGalois

theorem QuotientRepresentation.isomorphic_of_equivariant_period_equiv {K : ComplexSubfield} {x : VarietyEncoding} {A B : AbelianVariety3 K} (h : QuotientRepresentation x A) (k : QuotientRepresentation x B) :
    Isomorphic2 A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact isomorphic_of_same_chart_points c c' (fun y => (h y).trans (k y).symm) z z'

theorem computable_period_encoding_search : HasComputableEncodingSearch := encoding_search_of_computable_preds computable_certificate_predicates

theorem encoding_search_of_height_criteria : enumerationStatement := main_of_search computable_period_encoding_search

theorem fixed_bound_search_of_discr_bound [Primcodable AlgNumbers] (field : fieldOpsComputable) (h : ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) (b : ℕ) :
    abelianVarietyEnumeration fun _ => b := constant_bound_of_gaussian_or_theta field computable_period_encoding_search (.inr h) b

end PeriodLatticeRealization
