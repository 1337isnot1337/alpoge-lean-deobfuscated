/- Reading edition
Combines section, frame, relation and dimension estimates with auxiliary parameter bounds
to obtain a height inequality controlled by nine successive growth jumps.
-/

import P.Arithmetic.E.ExplicitConeAndHeightWitnessesPart2
import P.AbelianHeights.T.ThetaHeightBoundAssemblyPart3

namespace ArithmeticCore.Effective.TwoPoleHeights
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.VectorFiltrationSystem ArithmeticCore.AbelianHeights2.CyclotomicSpecialization ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 PeriodLatticeRealization Finset NumberField Height Module

def sectionBound2 : ℕ → ℕ → ℕ → ℕ :=
  effectiveBound E.importedConstantZero Specialization12.sixfoldJumpGrowth (jump2 (jump2 Specialization12.sixfoldJumpGrowth)) Specialization12.sixfoldJumpGrowth

structure RationalPairAbove (B : ℕ → ℕ) : Prop where
  good : Good B
  auxiliaryValue2 : HoldsAbove B ShiftedDimensionBounds
  hEEBound : ∀ b, Specialization12.sixfoldJumpGrowth b ≤ B b
  sections : ∀ i j k, sectionBound2 i j k ≤ B (i + j + k)
  frames : ∀ g n M, thetaFrameHeightComparison g M (n + 1) ≤ B (g + n + M)
  relations : ∀ i j k, BoundedDifferenceChartEquations.cumulativeTowerBudget vanishingOrderSlopeBound i ≤ B (i + j + k)

theorem lift_jump {G : ℕ → ℕ} (h : Good G) : Lift G (jump2 G) :=
  ⟨h, fun b => by simpa using h.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b⟩

theorem height_bounds_of_growth_lift {B : ℕ → ℕ} (hB : RationalPairAbove B) {M₃ : ℕ → ℕ → ℕ} (hA : SeparationWithHeights M₃) : HoldsAbove (jump2^[3] B)
    (Inputs levelBoundGrowth (fun g n => 4 * heightBoundConstant2 g (n + 1)) M₃) := by
  intro G hG
  have h₀ := hB.good
  have up : ∀ i ≤ 3, ∀ b, jump2^[i] B b ≤ G b := fun i hi b => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    exact (h₀.jump_iterate_mono i j b).trans (hj ▸ hG b)
  have hMono : HoldsAbove B IsAdmissibleGrowth := fun G' h =>
    QuantitativeInputAssembly.jump_iterate_property.2.2.2.2 G' fun b => (hB.hEEBound b).trans (h b)
  have J : IteratedLift 1 B G := ⟨h₀, up 1 (by norm_num)⟩
  have L : Lift B G := ((growth_closure_properties_hold _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ J).1
  have t₀ := hMono _ fun _ => le_rfl
  have hSmall := hMono G (up 0 (by norm_num))
  have l := (QuantitativeInputAssembly.jump_iterate_property.2.2.2.2 _ fun _ => le_rfl).2.1
  refine ⟨⟨hSmall.1, hSmall.2.1, hSmall.2.2, Specialization12.relative_normalization_of_size_estimates _ _ J t₀.1.1.1 t₀.1.1.2.2.2.1,
    Specialization12.primitive_element_of_size_estimates _ _ L t₀.1.1.2.1 t₀.1.1.2.2.2.1, Specialization12.polynomial_bound_of_lift2 _ _ L⟩, cech_vanishing_step_holds _ _ J t₀, ?_,
    hB.auxiliaryValue2 G (up 0 (by norm_num)), ?_, ?_, hA.1, (hA.2 _ _ J).1, (hA.2 _ _ J).2⟩
  · intro 𝒞 g e b N p₀ hs hg hGE he hb hBP d n hp K K' _ _ _ _ _ hd t y hI hΔ ht
    refine (effectiveBound_valid uniform_integer_vanishing l.2.2.2.2.1 l.2.2.1
      (QuantitativeInputAssembly.dual_core_package QuantitativeInputAssembly.jump_iterate_property.2.1 _ fun _ => le_rfl)
        𝒞 g e b N p₀ hs hg hGE he hb hBP d n hp K K' hd t y hI hΔ ht).trans ?_
    beta_reduce
    gcongr
    exact (hB.sections N d n).trans (up 0 (by norm_num) _)
  · intro g hg
    have hL := levelConditions_of_dvd g hg
    have hR := BoundedDifferenceChartEquations.uniformRelationBounds_of_uniform uniform_fourier_determination_holds g
    refine ⟨Nat.mul_pos hL.1 hR.1, fun M hM hd => ?_⟩
    have hMDvd := hL.2 M hM ((Dvd.intro _ rfl).trans hd)
    refine ⟨hMDvd, fun s₀ => ?_⟩
    have h₁ := h₀.jump2
    have h₂ := h₁.jump2
    have L₀ := lift_jump h₀
    have L₁ := lift_jump h₁
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hG
    have t₁ := hMono _ h₀.le_jump
    have le : ∀ b, B b ≤ jump2 (jump2 B) b := fun b => (h₀.le_jump b).trans (h₁.le_jump b)
    generalize jump2 (jump2 B) = H at h₂ L₁ le hG
    have lt := h₂.lowerTail (g + M + s₀)
    have hrel : allThetaRelationsBounded g M (H (g + M + s₀)) := thetaRelationsBounded_mono ((hB.relations (g + M) s₀ 0).trans (le _))
      (hR.2 M hM ((Dvd.intro_left _ rfl).trans hd))
    have lt₁ := h₂.lowerTail (H (g + M + s₀))
    have lt₂ := h₂.lowerTail (H (H (g + M + s₀)))
    have hIterate4 := h₂.lowerTail (H (H (H (g + M + s₀))))
    obtain ⟨P, hP⟩ := cotangent_realization_reduction modular_field_generated_holds _ _ L₁ t₁ g M _ hMDvd (by omega)
      (bounded_growth_property_holds _ _ L₁ g M _ hMDvd (by omega) hrel)
    refine ⟨_, by omega, ?_, lift_pair_implication _ _ L₁ t₁ (growth_lift_of_bounded_presentation _ _ L₀ t₀) g M _ P hMDvd hP⟩
    refine le_trans (h₂.iterate_growth_le_tower (i := 4) (j := 99 ^ 1) (by norm_num) le_rfl)
      ((h₂.iterate_le_of_le_ninety_nine (by norm_num) _).trans (hG _))
  · intro g hg n
    refine ⟨(frame_comparison_constants_admissible g hg n).1, fun M hM hd τ hτ K K' _ _ _ _ _ i y w hy hw => ?_⟩
    refine ((frame_comparison_constants_admissible g hg n).2 M hM hd τ hτ K K' i y w hy hw).trans ?_
    beta_reduce
    gcongr
    exact (hB.frames g n M).trans (up 0 (by norm_num) _)

def reductionDepthIndex (M₃ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := depthIndex levelBoundGrowth (fun g n => 4 * heightBoundConstant2 g (n + 1)) M₃

theorem height_bound_of_nine_jumps {B : ℕ → ℕ} (hB : RationalPairAbove B) (S : AuxiliaryParameterEstimates) {M₃ : ℕ → ℕ → ℕ} (hA : SeparationWithHeights M₃) :
    thetaHeightDiscriminantBound2 (reductionDepthIndex M₃) fun g n M d => jump2^[6] (jump2^[3] B) (g + n + M + d) :=
  theta_height_bound_of_inputs S (hB.good.jump_iterate_step_bounded 3) (height_bounds_of_growth_lift hB hA)

end ArithmeticCore.Effective.TwoPoleHeights
