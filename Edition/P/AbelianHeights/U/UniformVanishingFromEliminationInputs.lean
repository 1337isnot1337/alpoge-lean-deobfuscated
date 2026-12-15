/- Reading edition
Derives uniform vanishing from its packaged inputs by applying assumed degree and constant
bounds to each system's dependent variables, equations and discriminant, then assembling
the resulting certificates.
-/

module
public import P.AbelianHeights.E.EffectiveSaturationAndIdealMembership

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

theorem uniform_vanishing_of_inputs : uniformVanishingOfInputs := by
  intro hEvalZero hExp hHomogenize ι _ _ V
  obtain ⟨T, p₁, hT⟩ := hExp ι V.dependent V.eqn V.Δ
  obtain ⟨C, p₂, hC⟩ := hHomogenize ι V.dependent V.eqn
  refine ⟨T, C + T * V.Δ.totalDegree, max p₁ p₂, fun p _ hp K _ _ f hf => ?_⟩
  have hmem := hT p (lt_of_le_of_lt (le_max_left _ _) hp) K f (hEvalZero ι V K f hf)
  obtain ⟨c, hcSpec, hc⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) K _ hmem
  refine ⟨c, fun i => ?_, hc⟩
  have h1 : (map (Int.castRingHom K) V.Δ ^ T * f).totalDegree ≤
      T * V.Δ.totalDegree + f.totalDegree := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sup_mono (support_map_subset _ _)
  have := hcSpec i
  omega

end ArithmeticCore.AbelianHeights2
