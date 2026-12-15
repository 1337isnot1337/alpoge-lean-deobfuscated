/- Reading edition
Proves that if every pair of sphere points has at most K related partner pairs, then the
relational energy is at most K times the squared ℓ² mass, by a Schur-type double sum
argument.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

open Classical in
private theorem double_sum_ite_le_mul_sum {β : Type*} (T : Finset β) (P : β → β → Prop) (u : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (K : ℝ) (h : ∀ x ∈ T, ((T.filter (P x)).card : ℝ) ≤ K) :
    ∑ x ∈ T, ∑ y ∈ T, (if P x y then u x else 0) ≤ K * ∑ x ∈ T, u x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (hu x)

private theorem sum_product_norm_sq_eq_sq (d n : ℕ) (a : (Fin d → ℤ) → ℂ) :
    ∑ x ∈ spherePoints d n ×ˢ spherePoints d n, ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2 = sphereL2NormSq d n a ^ 2 := by
  rw [Finset.sum_product, sphereL2NormSq, sq (∑ x ∈ spherePoints d n, ‖a x‖ ^ 2), Finset.sum_mul_sum]

open Classical in
private theorem pair_set_ncard_eq_filter_card (d n : ℕ) (Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop) :
    {project2 : (Fin d → ℤ) × (Fin d → ℤ) | project2.1 ∈ spherePoints d n ∧ project2.2 ∈ spherePoints d n ∧ Q project2}.ncard =
      ((spherePoints d n ×ˢ spherePoints d n).filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext project2
  simp [Finset.mem_product, and_assoc]

open Classical in
private theorem energy_eq_pair_sum (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ) :
    quadrupleSum d n R a = ∑ x ∈ spherePoints d n ×ˢ spherePoints d n, ∑ y ∈ spherePoints d n ×ˢ spherePoints d n,
      (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0) := by
  simp only [quadrupleSum, Finset.sum_product]

theorem relation_fiber_bound_holds : QuadrupleSumBoundOfFiberBounds := by
  classical
  intro d n R K a h₁ h₂
  set T := spherePoints d n ×ˢ spherePoints d n
  set u : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2
  have hu : ∀ x, 0 ≤ u x := fun x => by positivity
  have hsum : ∑ x ∈ T, u x = sphereL2NormSq d n a ^ 2 := sum_product_norm_sq_eq_sq d n a
  have hAbsBound : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0) ≤ K * sphereL2NormSq d n a ^ 2 := by
    rw [← hsum]
    refine double_sum_ite_le_mul_sum T (fun x y => R x.1 x.2 y.1 y.2) u hu K fun x hx => ?_
    rw [Finset.mem_product] at hx
    have hx' := h₁ x.1 hx.1 x.2 hx.2
    simpa only [pair_set_ncard_eq_filter_card] using hx'
  have hLogLe : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0) ≤ K * sphereL2NormSq d n a ^ 2 := by
    rw [Finset.sum_comm, ← hsum]
    refine double_sum_ite_le_mul_sum T (fun y x => R x.1 x.2 y.1 y.2) u hu K fun y hy => ?_
    rw [Finset.mem_product] at hy
    have hy' := h₂ y.1 hy.1 y.2 hy.2
    simpa only [pair_set_ncard_eq_filter_card] using hy'
  rw [energy_eq_pair_sum]
  calc ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0)
      ≤ ∑ x ∈ T, ∑ y ∈ T, (2⁻¹ * (if R x.1 x.2 y.1 y.2 then u x else 0) +
          2⁻¹ * (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · nlinarith [two_mul_le_add_sq (‖a x.1‖ * ‖a x.2‖) (‖a y.1‖ * ‖a y.2‖)]
        · simp
    _ = 2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0)) +
          2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2⁻¹ * (K * sphereL2NormSq d n a ^ 2) + 2⁻¹ * (K * sphereL2NormSq d n a ^ 2) := by gcongr
    _ = K * sphereL2NormSq d n a ^ 2 := by ring

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
