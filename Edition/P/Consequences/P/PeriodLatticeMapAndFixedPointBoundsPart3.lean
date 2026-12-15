/- Reading edition
Combines integrality of j at nonsquare determinant fixed points with the lattice formula
for j and auxiliary bounds to treat nonzero maps between period lattices.
-/

module
public import P.Consequences.D.DescentOfLatticeMultipliersPart3
public import P.Consequences.C.CongruentCurvesWithRelatedPeriodsPart3
public import P.Consequences.N.NoCMFromSingleEmbeddingPart3

@[expose] public section

namespace ArithmeticResults

open Module

theorem lattice_map_bound_of_fixed_point_j (hFixedPointIntegral : NonsquareFixedPointJIntegrality) (hIndexJ : latticeJEqJ) :
    PeriodAndScalarBoundReduction := by
  intro hU hF hS F _ _ W₁ W₂ p hΔ₁ hDiscTwo hp hEstimate hcong hExistsX hPowLe
  simp only [HasNoNonzeroLatticeMap, not_forall] at hExistsX
  obtain ⟨σ, L₁, L₂, hL₁, hL₂, α, hα, hα0⟩ := hExistsX
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hFiveLe : 5 ≤ p := by omega
  by_cases hIsogenyProperty : HasOnlyIntegerLatticeEndomorphisms W₁ σ
  · exact descend_multiplier_of_torsion_congr hU hF W₁ W₂ hΔ₁ hDiscTwo hp hFiveLe hcong σ hL₁ hL₂ hα hα0 hIsogenyProperty
      (hPowLe (no_cm_of_no_cm_at_embedding hU hF W₁ hΔ₁ σ hIsogenyProperty))
  · exact curve_relation_of_congr_and_periods hU hF hS hFixedPointIntegral hIndexJ W₁ W₂ hΔ₁ hDiscTwo hp hEstimate hcong σ hL₁ hL₂ hα hα0 hIsogenyProperty

end ArithmeticResults
