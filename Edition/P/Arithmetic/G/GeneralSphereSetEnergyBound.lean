/- Reading edition
Bounds the additive energy of weighted finite sets of integer vectors in ℤ⁴ with fixed
squared length m by m^{1/(n+1)} times the squared ℓ² mass of the weights, via
quadruple-sum comparison.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy
open ArithmeticCore.IntegralPointCounting2 ArithmeticCore.IntegralPointCounting2.MainBound

namespace SphereSetEnergyBound

private lemma mem_sphere_of_dot_self_eq {m : ℕ} {x : Fin 4 → ℤ} (hx : x ⬝ᵥ x = m) : x ∈ spherePoints 4 m := by
  have hsq : ∀ i, x i ^ 2 ≤ m := fun i => by
    rw [← hx, dotProduct]
    simpa [sq] using Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩, hx⟩
  · have h := Int.le_self_sq (-x i)
    rw [neg_sq] at h
    linarith [hsq i]
  · exact (Int.le_self_sq (x i)).trans (hsq i)

private lemma quadruple_sum_mono_subset {S L : Finset (Fin 4 → ℤ)} (h : S ⊆ L)
    (g : (Fin 4 → ℤ) → (Fin 4 → ℤ) → (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (hg : ∀ x₁ x₂ x₃ x₄, 0 ≤ g x₁ x₂ x₃ x₄) :
    ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S, g x₁ x₂ x₃ x₄ ≤
      ∑ x₁ ∈ L, ∑ x₂ ∈ L, ∑ x₃ ∈ L, ∑ x₄ ∈ L, g x₁ x₂ x₃ x₄ := by
  have h4 : ∀ x₁ x₂ x₃, 0 ≤ ∑ x₄ ∈ L, g x₁ x₂ x₃ x₄ := fun _ _ _ => Finset.sum_nonneg fun _ _ => hg _ _ _ _
  have h3 : ∀ x₁ x₂, 0 ≤ ∑ x₃ ∈ L, ∑ x₄ ∈ L, g x₁ x₂ x₃ x₄ := fun _ _ => Finset.sum_nonneg fun _ _ => h4 _ _ _
  have h2 : ∀ x₁, 0 ≤ ∑ x₂ ∈ L, ∑ x₃ ∈ L, ∑ x₄ ∈ L, g x₁ x₂ x₃ x₄ :=
    fun _ => Finset.sum_nonneg fun _ _ => h3 _ _
  refine (Finset.sum_le_sum fun x₁ _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => h2 _)
  refine (Finset.sum_le_sum fun x₂ _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => h3 _ _)
  refine (Finset.sum_le_sum fun x₃ _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => h4 _ _ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => hg _ _ _ _

private lemma sum_conv_sq_le_quadruple_energy (S : Finset (Fin 4 → ℤ)) (a : (Fin 4 → ℤ) → ℂ) :
    ∑ y ∈ (S ×ˢ S).image (fun p => p.1 + p.2), ‖∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), a p.1 * a p.2‖ ^ 2 ≤
      ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
        if x₁ + x₂ = x₃ + x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0 := by
  set b : (Fin 4 → ℤ) × (Fin 4 → ℤ) → ℝ := fun p => ‖a p.1‖ * ‖a p.2‖ with hb
  have hConvolutionNormBound : ∀ y, ‖∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), a p.1 * a p.2‖ ^ 2 ≤
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), b p) ^ 2 := fun y => by
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [hb]
  refine (Finset.sum_le_sum fun y _ => hConvolutionNormBound y).trans (le_of_eq ?_)
  have hsq : ∀ y, (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), b p) ^ 2 =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y),
        b p * ∑ q ∈ S ×ˢ S, if p.1 + p.2 = q.1 + q.2 then b q else 0 := fun y => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2, Finset.sum_filter]
    simp_rw [eq_comm (a := y)]
  simp_rw [hsq]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp), Finset.sum_product]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  split_ifs
  · simp only [hb]
    ring
  · simp

end SphereSetEnergyBound

open SphereSetEnergyBound in
theorem sphere_set_energy_bound_holds : SphereSetEnergyBound := by
  intro K hK n m hm S a hS
  classical
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  have hEpsilonPos : 0 < ε := by positivity
  have hsub : S ⊆ spherePoints 4 m := fun x hx => mem_sphere_of_dot_self_eq (hS x hx)
  set a' : (Fin 4 → ℤ) → ℂ := fun x => if x ∈ S then a x else 0 with ha'
  have hNormSumEq : sphereL2NormSq 4 m a' = ∑ x ∈ S, ‖a x‖ ^ 2 := by
    unfold sphereL2NormSq
    rw [← Finset.sum_subset hsub fun x _ hx => by simp [ha', hx]]
    exact Finset.sum_congr rfl fun x hx => by simp [ha', hx]
  have hQuadrupleSum : ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
      (if x₁ + x₂ = x₃ + x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0) ≤ sphereAdditiveEnergy 4 m a' := by
    unfold sphereAdditiveEnergy quadrupleSum
    refine le_trans (le_of_eq ?_) (quadruple_sum_mono_subset hsub _ fun x₁ x₂ x₃ x₄ => ?_)
    · refine Finset.sum_congr rfl fun x₁ h₁ => Finset.sum_congr rfl fun x₂ h₂ =>
        Finset.sum_congr rfl fun x₃ h₃ => Finset.sum_congr rfl fun x₄ h₄ => ?_
      split_ifs <;> simp [ha', h₁, h₂, h₃, h₄]
    · split_ifs <;> positivity
  have hbound := hK ε hEpsilonPos m a' (by exact_mod_cast hm)
  rw [hNormSumEq] at hbound
  have hceil : K ε ≤ (⌈K ε⌉₊ : ℝ) := Nat.le_ceil _
  have hScaledNormNonneg : 0 ≤ (m : ℝ) ^ ε * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2 := by positivity
  show _ ≤ (⌈K ε⌉₊ : ℝ) * (m : ℝ) ^ ε * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2
  calc _ ≤ _ := sum_conv_sq_le_quadruple_energy S a
    _ ≤ sphereAdditiveEnergy 4 m a' := hQuadrupleSum
    _ ≤ K ε * (m : ℝ) ^ ε * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2 := hbound
    _ ≤ (⌈K ε⌉₊ : ℝ) * (m : ℝ) ^ ε * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil hScaledNormNonneg

end ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy
