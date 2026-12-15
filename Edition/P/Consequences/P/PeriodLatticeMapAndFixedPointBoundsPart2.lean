/- Reading edition
Combines integrality of j at nonsquare determinant fixed points with the lattice formula
for j and auxiliary bounds to treat nonzero maps between period lattices.
-/

module
public import P.Consequences.D.DescentOfLatticeMultipliersPart2
public import P.Consequences.C.CongruentCurvesWithRelatedPeriodsPart2
public import P.Consequences.N.NoCMFromSingleEmbeddingPart2

@[expose] public section

namespace ArithmeticResults

open Module

theorem lattice_map_bound_of_fixed_point_j (hFP : NonsquareFixedPointJIntegrality) (hIndexJ : latticeJEqJ) :
    PeriodAndScalarBoundReduction := by
  intro hU hF hS F _ _ W₁ W₂ p hΔ₁ hDisc hp hEstimate4 hcong hExistsX hPowLe
  simp only [HasNoNonzeroLatticeMap, not_forall] at hExistsX
  obtain ⟨σ, L₁, L₂, hL₁, hL₂, α, hα, hα0⟩ := hExistsX
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hFifth : 5 ≤ p := by omega
  by_cases hExpFactor : HasOnlyIntegerLatticeEndomorphisms W₁ σ
  · exact descend_multiplier_of_torsion_congr hU hF W₁ W₂ hΔ₁ hDisc hp hFifth hcong σ hL₁ hL₂ hα hα0 hExpFactor
      (hPowLe (no_cm_of_no_cm_at_embedding hU hF W₁ hΔ₁ σ hExpFactor))
  · exact curve_relation_of_congr_and_periods hU hF hS hFP hIndexJ W₁ W₂ hΔ₁ hDisc hp hEstimate4 hcong σ hL₁ hL₂ hα hα0 hExpFactor

end ArithmeticResults
