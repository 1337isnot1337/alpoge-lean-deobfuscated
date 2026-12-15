/- Reading edition
Shows that integer polynomials lifting elements of the radical of a frame-generated ideal
acquire, after multiplication by a positive integer, membership in radicals of
kernel-plus-generator ideals.
-/

module
public import P.AbelianHeights.W.WeightedThetaPresentationPolynomialsPart2
public import P.AbelianHeights.E.EvenThetaProductRadicalMembership

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

namespace NormalThetaPresentation

variable (P : NormalThetaPresentation g M)

private theorem natCast_mul_mem_of_mem {σ : Type*} {I : Ideal (MvPolynomial σ ℤ)} {a : ℕ} (b : ℕ)
    {x : MvPolynomial σ ℤ} (hx : C (a : ℤ) * x ∈ I) : C ((a * b : ℕ) : ℤ) * x ∈ I := by
  have h : C ((a * b : ℕ) : ℤ) * x = C (b : ℤ) * (C (a : ℤ) * x) := by
    rw [Nat.cast_mul, C_mul]
    ring
  rw [h]
  exact I.mul_mem_left _ hx

private theorem exists_nat_mul_mem_radical_of_lift {α : Type*} (F : α → thetaJacobianAlgebra g M) {c : ℕ} (hc : 0 < c)
    (W : α → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (F f).1)
    {y : thetaJacobianAlgebra g M} (hy : y ∈ (Ideal.span (Set.range F)).radical) {q : MvPolynomial P.PresentationVariable2 ℤ}
    (hq : aeval P.generator4 q = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) y.1) :
    ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * q ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range W)).radical := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hm
  choose n G hn hG using fun i => P.exists_pos_nat_mul_eq_aeval2 (a i).2
  set L : ℕ := ∏ i ∈ a.support, n i with hLDef
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  set H : α → MvPolynomial P.PresentationVariable2 ℤ := fun i => C ((L / n i : ℕ) : ℤ) * G i with hHDef
  have hH : ∀ i ∈ a.support, aeval P.generator4 (H i) =
      L * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (a i).1 := by
    intro i hi
    have hdvd : n i ∣ L := Finset.dvd_prod_of_mem n hi
    simp only [hHDef, map_mul, map_natCast, hG]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  let φ : thetaJacobianAlgebra g M →+* FunctionField3 g :=
    (algebraMap (SiegelChartAlgebra g) (FunctionField3 g)).comp (thetaJacobianAlgebra g M).val.toRingHom
  have hφ : ∀ z : thetaJacobianAlgebra g M, φ z = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) z.1 := fun _ => rfl
  have hsum : φ (y ^ m) = ∑ i ∈ a.support, φ (a i) * φ (F i) := by
    rw [← ha, Finsupp.sum, map_sum]
    simp only [map_mul]
  set Q : MvPolynomial P.PresentationVariable2 ℤ :=
    C ((c * L : ℕ) : ℤ) * q ^ m - ∑ i ∈ a.support, H i * W i with hQDef
  have hQ : Q ∈ P.relationIdeal2 := by
    change Q ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have e1 : aeval P.generator4 (∑ i ∈ a.support, H i * W i) =
        ∑ i ∈ a.support, (c * L : FunctionField3 g) * (φ (a i) * φ (F i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hH i hi, hW i, ← hφ, ← hφ]
      ring
    rw [hQDef, map_sub, e1, ← Finset.mul_sum, ← hsum, map_mul, map_pow, hq, ← hφ, map_pow]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  refine ⟨c * L, Nat.mul_pos hc hL, m + 1, ?_⟩
  have hmem : C ((c * L : ℕ) : ℤ) * q ^ m ∈ P.relationIdeal2 ⊔ Ideal.span (Set.range W) := by
    have h : C ((c * L : ℕ) : ℤ) * q ^ m = Q + ∑ i ∈ a.support, H i * W i := by
      rw [hQDef, sub_add_cancel]
    rw [h]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hQ) (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h : (C ((c * L : ℕ) : ℤ) * q) ^ (m + 1) =
      (C ((c * L : ℕ) : ℤ) ^ m * q) * (C ((c * L : ℕ) : ℤ) * q ^ m) := by
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ hmem

theorem exists_nat_mul_mem_both_radicals (hAdmissible49 : ThetaProductRadicalMembership g M) {c : ℕ} (hc : 0 < c)
    (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    (D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ)
    (hD : ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ)
    (hch : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ,
      (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
        aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  choose n hn hnq using hch
  let y : Fin r → thetaJacobianAlgebra g M := fun k => ∑ σ, (n k σ : thetaJacobianAlgebra g M) * selectedThetaProduct M σ
  have hy : ∀ k, aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (y k).1 := by
    intro k
    rw [hnq k, thetaProductLinearCombination]
    congr 1
    simp [y]
  have hmem : ∀ k (S : Set (thetaJacobianAlgebra g M)),
      (∀ σ, IsParityLift σ → selectedThetaProduct M σ ∈ (Ideal.span S).radical) →
        y k ∈ (Ideal.span S).radical := by
    intro k S hS
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases h0 : n k σ = 0
    · simp [h0]
    · exact Ideal.mul_mem_left _ _ (hS σ (hn k σ h0))
  have hRadicalW : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range W)).radical :=
    fun k => P.exists_nat_mul_mem_radical_of_lift (fun f => ⟨frameJacobianForm M f, frame_jacobian_form_mem_algebra M f⟩) hc W hW
      (hmem k _ fun σ hσ => (hAdmissible49.1 σ hσ).1) (hy k)
  have hRadicalD : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range D)).radical :=
    fun k => P.exists_nat_mul_mem_radical_of_lift (fun E => ⟨scaledGradientDet M E, scaled_gradient_mem_jacobian_algebra M E⟩) hc D hD
      (hmem k _ fun σ hσ => (hAdmissible49.1 σ hσ).2) (hy k)
  choose crossPairing hMPos12 hnD using hRadicalW
  choose nFactor2 hNPos20 hnAux2 using hRadicalD
  refine ⟨∏ k, crossPairing k * nFactor2 k, Finset.prod_pos fun k _ => Nat.mul_pos (hMPos12 k) (hNPos20 k), fun k => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => crossPairing k * nFactor2 k) (Finset.mem_univ k)
  constructor
  · have h := natCast_mul_mem_of_mem (nFactor2 k * e) (hnD k)
    rwa [← mul_assoc, ← he] at h
  · have h := natCast_mul_mem_of_mem (crossPairing k * e) (hnAux2 k)
    rwa [← mul_assoc, mul_comm (nFactor2 k), ← he] at h

end NormalThetaPresentation

end ArithmeticCore.AbelianHeights2
