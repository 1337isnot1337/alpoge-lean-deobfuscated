/- Reading edition
Shows that any admissible energy constant is at least one, by testing the energy bound on
the weight concentrated at a single unit vector on the sphere of radius one.
-/

module
public import P.Arithmetic.S.SphereExponentialSumMoments

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.LevelBounds
open ArithmeticCore.IntegralPointCounting2 ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

namespace EnergyConstantAtLeastOne

private def firstUnitVector : Fin 4 → ℤ := Pi.single 0 1

private def unitVectorWeight : (Fin 4 → ℤ) → ℂ := fun x => if x = firstUnitVector then 1 else 0

private lemma unit_vector_mem_sphere_one : firstUnitVector ∈ spherePoints 4 1 := by
  simp [spherePoints, normSq4, firstUnitVector, dotProduct, Fin.sum_univ_four, Fintype.mem_piFinset, Fin.forall_fin_succ,
    Pi.single_apply]

private lemma weight_norm_unit_eq_one : sphereL2NormSq 4 1 unitVectorWeight = 1 := by
  unfold sphereL2NormSq
  rw [Finset.sum_eq_single_of_mem firstUnitVector unit_vector_mem_sphere_one]
  · simp [unitVectorWeight]
  · intro x _ hx
    simp [unitVectorWeight, hx]

private lemma energy_unit_weight_eq_one : sphereAdditiveEnergy 4 1 unitVectorWeight = 1 := by
  unfold sphereAdditiveEnergy quadrupleSum
  have h0 : ∀ x, x ≠ firstUnitVector → ‖unitVectorWeight x‖ = 0 := fun x hx => by simp [unitVectorWeight, hx]
  rw [Finset.sum_eq_single_of_mem firstUnitVector unit_vector_mem_sphere_one (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem firstUnitVector unit_vector_mem_sphere_one (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem firstUnitVector unit_vector_mem_sphere_one (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem firstUnitVector unit_vector_mem_sphere_one (fun x _ hx => by simp [h0 x hx])]
  simp [unitVectorWeight]

end EnergyConstantAtLeastOne

open EnergyConstantAtLeastOne in
theorem energy_constant_ge_one_holds : EnergyConstantAtLeastOne := by
  intro K hK ε hε
  have h := hK ε hε 1 unitVectorWeight le_rfl
  rw [energy_unit_weight_eq_one, weight_norm_unit_eq_one] at h
  norm_num at h
  linarith

end ArithmeticCore.IntegralPointCounting2.LevelBounds
