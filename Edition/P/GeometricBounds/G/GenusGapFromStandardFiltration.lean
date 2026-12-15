/- Reading edition
Derives genus gap properties, monic element existence, subalgebra codimension behavior and
normalization, from the standard filtration span facts.
-/

import P.GeometricBounds.S.StandardCurveRingGenusGap
import P.GeometricBounds.G.GenusUnderFiniteCodimension
import P.GeometricBounds.G.GenusGapPoleApproximation
import P.GeometricBounds.N.NormalizationOfGenusGapAlgebras

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem genus_gap_properties_holds : StandardToGenusGap := by
  refine fun hL => ⟨fun g C hC => standard_ring_is_genus_gap hL hC, fun A γ h => ⟨fun j hj => h.exists_monicPole_of_two_mul_le hj, ?_, ?_, ?_⟩⟩
  · rintro rfl
    exact h.eq_adjoin_of_zero_gaps
  · intro A' hle δ hδ
    refine ⟨h.of_subalgebra_rank_quotient hle hδ, fun y _ => ?_⟩
    obtain ⟨y', hy', hp⟩ := (h.of_subalgebra_rank_quotient hle hδ).exists_approx_pole_le_twice_genus_sub_one y
    exact ⟨y', hy', fun n hn => hp n (by push_cast at hn ⊢; omega)⟩
  · obtain ⟨B, hB⟩ := exists_integralClosure A
    obtain ⟨γ', hγ⟩ := hB.exists_genus_gap_algebra h
    exact ⟨B, γ', hB, hB.le, hγ, hB.isIntegrallyClosed2, hB.integrally_closed_iff_eq_self⟩

end ArithmeticCore.MilnorWood2.LaurentBasics
