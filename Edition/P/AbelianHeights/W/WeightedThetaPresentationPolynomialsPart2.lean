/- Reading edition
Constructs weighted homogeneous polynomials for theta products, clears denominators in
homogeneous presentations and proves integrality of polynomial evaluations over the theta
Jacobian algebra image.
-/

module
public import P.AbelianHeights.N.NormalGradedThetaGeneratorsPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

def selectedThetaMonomial {η : Type} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) :
    MvPolynomial (ThetaCharacteristic g M ⊕ η) ℤ :=
  ∏ s, X (Sum.inl (σ s))

def thetaProductPolynomial {η : Type} (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) :
    MvPolynomial (ThetaCharacteristic g M ⊕ η) ℤ :=
  ∑ σ, C (n σ) * selectedThetaMonomial σ

namespace NormalThetaPresentation

variable (P : NormalThetaPresentation g M)

private theorem card_level_two_characteristics : Fintype.card (ThetaCharacteristic g 2) = 4 ^ g := by
  simp only [ThetaCharacteristic, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem generator_homogeneous_fraction (i : P.PresentationVariable2) : IsHomogeneousFraction (P.lossWeight i) (P.generator4 i) := by
  rcases i with a | y
  · exact homogeneous_fraction_of_algebra_map (scaled_theta_constant_homogeneous M a)
  · exact P.weightSpec y

private theorem thetaFraction_mem_jacobian_image (a : ThetaCharacteristic g M) : thetaFraction M a ∈ thetaJacobianAlgebraImage g M :=
  Subalgebra.mem_map.2 ⟨thetaGenerator M a, theta_constant_mem_jacobian_algebra M a, rfl⟩

private theorem generator_mem_jacobian_field (i : P.PresentationVariable2) : P.generator4 i ∈ thetaJacobianField g M := by
  rcases i with a | y
  · exact algebra_image_subset_jacobian_field g M (thetaFraction_mem_jacobian_image a)
  · exact P.memAmbient y

private theorem generator_isIntegral (i : P.PresentationVariable2) : IsIntegral (thetaJacobianAlgebraImage g M) (P.generator4 i) := by
  rcases i with a | y
  · exact isIntegral_algebraMap (x := (⟨thetaFraction M a, thetaFraction_mem_jacobian_image a⟩ : thetaJacobianAlgebraImage g M))
  · obtain ⟨q, hq, e⟩ := P.integral y
    let φ : MvPolynomial (ThetaCharacteristic g M) ℤ →+* thetaJacobianAlgebraImage g M :=
      eval₂Hom (Int.castRingHom _) fun a => ⟨thetaFraction M a, thetaFraction_mem_jacobian_image a⟩
    have hφ : (algebraMap (thetaJacobianAlgebraImage g M) (FunctionField3 g)).comp φ =
        eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M) :=
      MvPolynomial.ringHom_ext (fun r => by simp [φ]) (fun a => by simp [φ])
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact e

private theorem exists_int_aeval_eq_nat_mul (Q : MvPolynomial P.PresentationVariable2 ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial P.PresentationVariable2 ℤ), 0 < n ∧ aeval P.generator4 G = n * aeval P.generator4 Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_pos, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, ← map_natCast (algebraMap ℚ (FunctionField3 g)), ← map_mul,
      mul_comm, Rat.mul_den_eq_num, map_intCast]
  | add p q hp hq =>
    obtain ⟨n₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨n₂, G₂, h₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * G₁ + C (n₁ : ℤ) * G₂, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, e₁, e₂, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, G, h, e⟩ := hp
    exact ⟨n, G * X i, h, by rw [map_mul, map_mul, e, aeval_X, aeval_X, mul_assoc]⟩

theorem thetaProductPolynomial_homogeneous (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) :
    (thetaProductPolynomial (η := P.η) n).IsWeightedHomogeneous P.lossWeight (4 ^ g) := by
  unfold thetaProductPolynomial
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => IsWeightedHomogeneous.C_mul ?_ _
  have h := IsWeightedHomogeneous.prod (w := P.lossWeight) Finset.univ
    (fun s => (X (Sum.inl (σ s)) : MvPolynomial P.PresentationVariable2 ℤ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℤ P.lossWeight (Sum.inl (σ s))
  rw [Finset.sum_const, Finset.card_univ, card_level_two_characteristics, smul_eq_mul, mul_one] at h
  exact h

theorem aeval_selectedThetaMonomial (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) :
    aeval P.generator4 (selectedThetaMonomial (η := P.η) σ) =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1 := by
  simp [selectedThetaMonomial, selectedThetaProduct, generator4, thetaFraction, map_prod]

theorem aeval_thetaProductPolynomial (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) :
    aeval P.generator4 (thetaProductPolynomial (η := P.η) n) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n) := by
  simp only [thetaProductPolynomial, thetaProductLinearCombination, map_sum, map_mul, aeval_selectedThetaMonomial, eq_intCast, map_intCast]

theorem weighted_component_mem_kernel {G : MvPolynomial P.PresentationVariable2 ℤ} (hG : G ∈ P.relationIdeal2) (m : ℕ) :
    weightedHomogeneousComponent P.lossWeight m G ∈ P.relationIdeal2 := by
  exact RingHom.mem_ker.2 (aeval_weighted_component_eq_zero P.generator_homogeneous_fraction (RingHom.mem_ker.1 hG) m)

theorem homogeneous_fraction_aeval {G : MvPolynomial P.PresentationVariable2 ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous P.lossWeight d) : IsHomogeneousFraction d (aeval P.generator4 G) := by
  exact _root_.ArithmeticCore.AbelianHeights2.homogeneous_fraction_aeval P.generator_homogeneous_fraction hG

theorem exists_pos_nat_mul_eq_aeval2 {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M) :
    ∃ (n : ℕ) (G : MvPolynomial P.PresentationVariable2 ℤ), 0 < n ∧
      aeval P.generator4 G = n * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F := by
  have hmem : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F ∈ P.ring :=
    P.containsSubalgebra (Subalgebra.mem_map.2 ⟨F, hF, rfl⟩)
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨n, G, hn, e⟩ := P.exists_int_aeval_eq_nat_mul Q
  exact ⟨n, G, hn, by rw [e, ← hQ]; rfl⟩

theorem exists_homogeneous_int_presentation {F : SiegelChartAlgebra g} (hF : F ∈ thetaJacobianAlgebra g M) {d : ℕ}
    (hd : isHomogeneousInScale d F) :
    ∃ (n : ℕ) (G : MvPolynomial P.PresentationVariable2 ℤ), 0 < n ∧ G.IsWeightedHomogeneous P.lossWeight d ∧
      aeval P.generator4 G = n * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F := by
  obtain ⟨n, G, hn, e⟩ := P.exists_pos_nat_mul_eq_aeval2 hF
  refine ⟨n, weightedHomogeneousComponent P.lossWeight d G, hn,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  set y := algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F
  let s := insert d (Finset.range (weightedTotalDegree P.lossWeight G + 1))
  let x : ℕ → FunctionField3 g := fun m => aeval P.generator4 (weightedHomogeneousComponent P.lossWeight m G) +
    if m = d then ((-1 : ℤ) : FunctionField3 g) * (((n : ℤ) : FunctionField3 g) * y) else 0
  have hx : ∀ m ∈ s, IsHomogeneousFraction m (x m) := by
    intro m _
    have hc := P.homogeneous_fraction_aeval
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := P.lossWeight) (φ := G) m)
    simp only [x]
    split_ifs with h
    · subst h
      exact hc.add (((homogeneous_fraction_of_algebra_map hd).int_cast_mul2 n).int_cast_mul2 (-1))
    · rwa [add_zero]
  have hsupp : (Function.support fun m => weightedHomogeneousComponent P.lossWeight m G) ⊆ (s : Set ℕ) := by
    intro m hm
    by_contra hms
    apply hm
    apply weightedHomogeneousComponent_eq_zero
    simp only [s, Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio, not_or] at hms
    omega
  have hsum : ∑ m ∈ s, weightedHomogeneousComponent P.lossWeight m G = G := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp, sum_weightedHomogeneousComponent]
  have hds : d ∈ s := Finset.mem_insert_self _ _
  have hSumXZero : ∑ m ∈ s, x m = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum, hsum, e, hds, ↓reduceIte]
    push_cast
    ring
  have h := IsHomogeneousFraction.eq_zero_of_sum_eq_zero hx hSumXZero d hds
  simp only [x] at h
  push_cast at h
  linear_combination h

theorem aeval_mem_ring2 (G : MvPolynomial P.PresentationVariable2 ℤ) : aeval P.generator4 G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem aeval_mem_field_and_isIntegral (G : MvPolynomial P.PresentationVariable2 ℤ) :
    aeval P.generator4 G ∈ thetaJacobianField g M ∧ IsIntegral (thetaJacobianAlgebraImage g M) (aeval P.generator4 G) := by
  refine ⟨?_, ?_⟩
  · induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.generator_mem_jacobian_field i)
  · suffices h : aeval P.generator4 G ∈ integralClosure (thetaJacobianAlgebraImage g M) (FunctionField3 g) from h
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.generator_isIntegral i)

end NormalThetaPresentation

end ArithmeticCore.AbelianHeights2
