/- Reading edition
Combines bounded Frobenius prime, domain automorphism and arithmetic hypotheses with a
Galois trace descent argument to establish the required domain estimate.
-/

import P.SpecialPoints.S.ScaleDataFromBoundedInputs
import P.SpecialPoints.K.KillingFormPositivityConstants
import P.PureShimura.H.HalfBallEquivalenceBounds
import P.PureShimura.E.ExplicitLatticeConstants
import P.PureShimura.E.ExplicitExponentFinitenessBounds
import P.PureShimura.G.GrowthBoundsForAdjointCoordinates
import P.PureShimura.L.LevelSeventyBoundAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.H.G
open PureShimura2 PureShimura2.H PureShimura2.FinitenessEstimates PureShimuraBounds2.K encodedChartWitness Ab
theorem complex_rho_grade_one_blocks : FiniteFormSpecializationsReduction := fun ch idealUnit lv overflowLeCapacity hStep hTenStep threeBallSmallness graphSubgroup D R c₀ h l => by
  have z := traceOrthogonalCenter h
  have b := Setup6.hundred_le_lam h.hundred_le_lam (j := 6)
  have le : ∀ {P : ℕ → Prop} {c}, P c → c ≤ (hcLe3 b).affineLineGrading 99 → Le R 120 P := fun p q => ⟨_, q.trans (Setup6.A_comp_eq_add.le.trans (Setup6.ack_iterate_mono_index (by decide))), p⟩
  have := z.levelPowerOperator_dim
  have := z.dt
  have : levelPowerOperator (hcLe3 b) c₀ 0 := ⟨Setup6.standardProductBasis (j := 6) l⟩
  obtain ⟨g, g1, g2⟩ := ofE (graphSubgroup (Fin D.n × Fin D.n) _ (Setup6.hundred_le_lam b (j := 1)) (le_affineLineGrading_of_le (hcLe3 b) _ 1))
  have : levelPowerOperator (hcLe3 b) g 9 := ⟨g1.trans (Setup6.A_comp_eq_add.le.trans (Setup6.ack_iterate_mono_index (by decide)))⟩
  have : levelPowerOperator (hcLe3 b) (Module.finrank ℝ (SquareMatrix D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) 9 := ⟨by
    rw [Module.finrank_matrix, Module.finrank_self]; exact le_affineLineGrading_of_le _ _ _⟩
  obtain ⟨u, u1, hUSpec⟩ := z.us
  have : levelPowerOperator (hcLe3 b) u 0 := ⟨u1⟩
  obtain ⟨e, _, e2⟩ := killing_positivity_const_bound z
  obtain ⟨p, _, p2⟩ := of_level lv z
  obtain ⟨t, _, t2⟩ := congruence_bound_at_level15 z
  obtain ⟨n, _, hNSpec⟩ := secondary_bound_at_level25 (s := hcLe3 b) lv (stabilizer_reduction D) g2
  obtain ⟨k, _, hKSpec⟩ := combined_bound_at_level_seventy (s := hcLe3 b) (c₀ := c₀) overflowLeCapacity threeBallSmallness e2 (chainBound_of_ballEquivalence hUSpec) p2 (frobenius_bound_at_level25 ch idealUnit z) hNSpec
  exact ⟨le e2 (le_affineLineGrading_of_le _ _ _), le (stabilizer_reduction D) (le_affineLineGrading_of_le _ _ _), le (gram_reduction g2) (le_affineLineGrading_of_le _ _ _), le (of_components lv gram_bound_holds unique_up_to_congruence (stabilizer_reduction D) t2) (le_affineLineGrading_of_le _ _ _),
    le (bound_doubling_of_energy_minimal lv hStep hTenStep (GradingEigenBounds.det_based_constant_holds D)) (le_affineLineGrading_of_le _ _ _), le (chainBound_of_ballEquivalence hUSpec) (le_affineLineGrading_of_le _ _ _), le hKSpec (le_affineLineGrading_of_le _ _ _)⟩
end PureShimuraBounds2.H.G
