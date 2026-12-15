/- Reading edition
Uses a rational projection of ℝ onto ℚ to show real linear relations between rational maps
descend to rational solutions, placing real preimages inside the corresponding real span.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms

namespace PeriodLatticeRealization.ConcreteEstimates.SubsystemIsogenyLift

open Transcendence.K Torsion5

variable {g g' G : ℕ}

theorem span_withTensor_eq_top : Submodule.span ℝ (Set.range (withTensor : RatCharSpace (Fin g) → V (Fin g))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hVDecomp : v = ∑ i, (v.1 i • withTensor ((Pi.single i 1, 0) : RatCharSpace (Fin g)) +
      v.2 i • withTensor ((0, Pi.single i 1) : RatCharSpace (Fin g))) := by
    ext j <;> simp [withTensor, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      apply_ite ((↑) : ℚ → ℝ)]
  rw [hVDecomp]
  exact Submodule.sum_mem _ fun i _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private def rationalProjection2 {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) : V (Fin n) →ₗ[ℚ] RatCharSpace (Fin n) where
  toFun v := (fun i => π (v.1 i), fun i => π (v.2 i))
  map_add' u v := by ext <;> simp
  map_smul' t v := by ext <;> simp

private theorem coordProj_smul_withTensor {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (q : RatCharSpace (Fin n)) :
    rationalProjection2 π (r • withTensor q) = π r • q := by
  ext i
  · change π (r * (q.1 i : ℝ)) = π r * q.1 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  · change π (r * (q.2 i : ℝ)) = π r * q.2 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem coordProj_comm_linear {n m : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (ratMap : RatCharSpace (Fin n) →ₗ[ℚ] RatCharSpace (Fin m))
    (realMap : V (Fin n) →ₗ[ℝ] V (Fin m)) (hT : ∀ a, realMap (withTensor a) = withTensor (ratMap a)) (v : V (Fin n)) :
    rationalProjection2 π (realMap v) = ratMap (rationalProjection2 π v) := by
  have key : ∀ u ∈ Submodule.span ℝ (Set.range (withTensor : RatCharSpace (Fin n) → V (Fin n))),
      ∀ r : ℝ, rationalProjection2 π (realMap (r • u)) = ratMap (rationalProjection2 π (r • u)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, rfl⟩ := hu
      intro r
      rw [realMap.map_smul, hT, coordProj_smul_withTensor, coordProj_smul_withTensor, map_smul]
    | zero => intro r; simp
    | add u w _ _ hu hw =>
      intro r
      simp only [smul_add, map_add]
      rw [hu r, hw r]
    | smul s u _ hu =>
      intro r
      rw [smul_smul]
      exact hu (r * s)
  simpa using key v (by rw [span_withTensor_eq_top]; exact Submodule.mem_top) 1

theorem exists_rational_difference_preimage (coordMap3 : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin G)) (linearMap4 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, linearMap4 (withTensor a) = withTensor (coordMap3 a)) (φQ : RatCharSpace (Fin g') →ₗ[ℚ] RatCharSpace (Fin G)) (liftMap4 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, liftMap4 (withTensor a) = withTensor (φQ a)) (w : RatCharSpace (Fin G)) (x : V (Fin g)) (y : V (Fin g'))
    (h : linearMap4 x - liftMap4 y = withTensor w) : ∃ x₀ y₀, coordMap3 x₀ - φQ y₀ = w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  refine ⟨rationalProjection2 π x, rationalProjection2 π y, ?_⟩
  rw [← coordProj_comm_linear π coordMap3 linearMap4 hψ, ← coordProj_comm_linear π φQ liftMap4 hφ, ← map_sub, h, ← one_smul ℝ (withTensor w),
    coordProj_smul_withTensor, h1, one_smul]

theorem mem_span_of_real_image_eq (coordMap3 : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin G)) (linearMap4 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, linearMap4 (withTensor a) = withTensor (coordMap3 a)) (φQ : RatCharSpace (Fin g') →ₗ[ℚ] RatCharSpace (Fin G)) (liftMap4 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, liftMap4 (withTensor a) = withTensor (φQ a)) (x : V (Fin g)) (y : V (Fin g')) (h : linearMap4 x = liftMap4 y) :
    x ∈ Submodule.span ℝ (withTensor '' ((LinearMap.range φQ).comap coordMap3 : Set (RatCharSpace (Fin g)))) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hU : ∀ b, rationalProjection2 (B.coord b) x ∈ (LinearMap.range φQ).comap coordMap3 := fun b =>
    Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨rationalProjection2 (B.coord b) y, by
      rw [← coordProj_comm_linear _ φQ liftMap4 hφ, ← h, coordProj_comm_linear _ coordMap3 linearMap4 hψ]⟩)
  let S := Finset.univ.biUnion fun j => (B.repr (x.1 j)).support ∪ (B.repr (x.2 j)).support
  have key : ∀ t : ℝ, (B.repr t).support ⊆ S → t = ∑ b ∈ S, B b * (B.repr t b : ℝ) := by
    intro t ht
    conv_lhs => rw [← B.linearCombination_repr t, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ ht (fun i a => a • B i) (fun i _ => zero_smul ℚ (B i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  have hx : x = ∑ b ∈ S, B b • withTensor (rationalProjection2 (B.coord b) x) := by
    ext j
    · simpa [rationalProjection2, withTensor, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.1 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hb⟩
    · simpa [rationalProjection2, withTensor, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.2 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hb⟩
  rw [hx]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hU b, rfl⟩)

end PeriodLatticeRealization.ConcreteEstimates.SubsystemIsogenyLift
