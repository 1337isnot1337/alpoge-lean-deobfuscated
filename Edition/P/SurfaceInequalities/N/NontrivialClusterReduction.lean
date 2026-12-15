/- Reading edition
Proves the nontrivial cluster reduction from closure, section divisor, and related inputs,
using a lower bound and inverse relations for the representation map.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem nontrivial_cluster_reduction_proof : nontrivialClusterReduction := by
  intro k hC hH hD hN hV L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d z e hd hz hLowerBound m1 rhoInvMulRho canonicalHeight
  have hChar := k.hMoment3 hb
  obtain ⟨⟨hHeight0, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, s1⟩, ⟨hGrowth0, g1⟩, -⟩ := hh n d hd
  obtain ⟨c1, c2, hConstBound⟩ := hN L Ω F t hb hg ρ r E η ξ hE K hK B hI
  have hn : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast (hC L Ω F t hb hg ρ r E η ξ hE).2.1
  have dot := hD L Ω F t hb hg ρ r E η ξ hE K hK B hI n d hd
  have d1 := dot _ _ _ z hGrowth0 g1 hz m1
  have d2 := dot _ _ _ 0 s0 s1 hasFiniteDegreeSteps_zero rhoInvMulRho
  have d3 := dot _ _ _ 0 hHeight0 l1 hasFiniteDegreeSteps_zero canonicalHeight
  rw [hChar.linear2.map_zero10] at d2 d3
  have hNonneg61 : ∀ (ι : Type) [Fintype ι] (s : ι → K), s ≠ 0 → isNef L Ω B (localSelection s) := fun ι _ s hs => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [localSelection, dif_pos ⟨s i, by simp, hi⟩]
    exact hI.hNonneg61 _
  have hWeightLevelSet : ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → isNef L Ω B (localSelection (algebraMap F K ∘ s)) := fun ι _ s hs =>
    hNonneg61 _ _ fun h => hs (funext fun i => by simpa using congrFun h i)
  have hf : isNef L Ω B (eval2 K t) := hNonneg61 _ _ (Function.ne_iff.2 ⟨0, by simp⟩)
  have hDegPairZero : B (hCompatR2 K d) (generatorDefectDivisor t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d2 hn) (hWeightLevelSet _ _ s0 _ hLowerBound)
  have lF : B (localSelection (algebraMap F K ∘ fun q : E.l => q.1)) (generatorDefectDivisor t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d3 hn) (hWeightLevelSet _ _ hHeight0 _ hLowerBound)
  have hFibrePairZero : B (eval2 K t) (generatorDefectDivisor t K E d) = 0 := by
    have f1 := (hI.saturated_of_lift_base F _ rfl _ _ s0).fibre
    have f2 := (hI.saturated_of_lift_base F _ rfl _ _ hGrowth0).fibre
    rw [s1, Divisor2.degree_zsmul, k.saturated_of_lift_base.degreeAdd] at f1
    rw [g1, Divisor2.degree_zsmul, k.saturated_of_lift_base.degreeAdd] at f2
    refine mul_left_cancel₀ hn.ne' ?_
    rw [generatorDefectDivisor, map_sub, map_add, mul_sub, mul_add, hConstBound, hCompatR2, f1, f2]
    push_cast
    ring
  have hCanonPairZero : B (c1_2 t K E) (generatorDefectDivisor t K E d) = 0 := by
    rw [c1_2, LinearMap.map_smul₂, LinearMap.map_sub₂, LinearMap.map_smul₂, lF, hFibrePairZero]
    simp
  have hχ : (0 : ℝ) < 2 * genus2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus2 Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨C, hC'⟩ := k.family L Ω F t hb E.X
  refine ⟨fun N hN' => ?_, c1, c2, (mul_pos_iff_of_pos_left hn).1 (hConstBound ▸ hχ), ?_, hFibrePairZero, ?_, hCanonPairZero, ?_⟩
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂]
    exact add_nonneg (hWeightLevelSet _ _ s0 _ hN') (smul_nonneg (Nat.cast_nonneg e) (hf _ hN'))
  · exact nonneg_of_mul_nonneg_right
      ((k.positivity L Ω F t hb hg C).1.trans (hV L Ω F t hb hg ρ r E η ξ hE K hK B hI C hC')) hn
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂, hDegPairZero, hFibrePairZero]
    simp
  · have : B (generatorDefectDivisor t K E d) (generatorDefectDivisor t K E d) = -B (generatorDefectDivisor t K E d) (localSelection (algebraMap F K ∘ fun i : d => i.1.g.2)) := by
      nth_rewrite 2 [generatorDefectDivisor]
      rw [map_sub, map_add, hI.symm _ (hCompatR2 K d), hI.symm _ (c1_2 t K E), hDegPairZero, hCanonPairZero]
      ring
    rw [this, neg_le_neg_iff, le_div_iff₀' hn]
    exact d1

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
