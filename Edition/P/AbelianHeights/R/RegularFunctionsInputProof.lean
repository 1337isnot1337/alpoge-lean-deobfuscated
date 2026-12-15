/- Reading edition
Verifies the regular functions input by combining a bounded frame-lift datum, growth
hypotheses and cardinality bounds into the required regularity conclusion.
-/

module
public import P.AbelianHeights.C.ConeBoundFromFrameLift
public import P.AbelianHeights.G.GrowthFunctionElementaryBounds
public import P.AbelianHeights.E.ExplicitPrimeThresholdAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.AbelianHeights2 Fintype
open scoped Nat TensorProduct

theorem regular_functions_input_holds : WittLiftFromSpecialization := by
  intro G G' hGroup hT hProductLe g M s T hGood hs
  obtain ⟨N, F, hN₀, hNBound, hBadCard, hrank, correlationForm, hcard, hCoord, ⟨hF⟩⟩ := hProductLe g M s T hGood hs
  obtain ⟨hg2, -⟩ := hGood
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos hNBound (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := lift_bounds_combined hGroup hgs hNBound hBadCard hrank correlationForm hN₀
  refine ⟨_, hb.1, ?_⟩
  have hA := cone_bound_of_frame_lift hGroup.1 hT T hs hg hN hN₀ hNBound hF hCoord hcard
  have hη : card T.cone.η ≤ s := by
    obtain ⟨_, _, _, _, hSizedSpec⟩ := hs.sized
    have := hSizedSpec.2.1
    simp only [Fintype.card_sum] at this
    omega
  have hc : T.cone.hasWeightZeroDegreeBound (s * s) := by
    obtain ⟨f, hf, -, hq, -⟩ := hs.toChartAtlas
    refine WittVectors2.integrality_bound_of_monic_relations hη fun y => ?_
    obtain ⟨q, hqm, hqb, hqSpec⟩ := hq y
    refine ⟨q, hqm, hqb.1, ?_⟩
    exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1) hqSpec
  exact WittVectors2.formsExist_mono_bound (fun _ => hb.2) (WittVectors2.explicit_bounds_at_frame_exponent hg hA hc le_rfl)

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
