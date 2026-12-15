/- Reading edition
Shows integer-to-rational maps commute with weighted homogeneous components, that theta
products are weighted homogeneous of weight 4^g, and derives a regularity criterion for
plane model relations.
-/

module
public import P.AbelianHeights.P.PlaneModelPairCriterion

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_map_rat_eq_aeval2 (P : NormalThetaPresentation g M) (G : MvPolynomial P.PresentationVariable2 ℤ) :
    aeval P.generator4 (castPoly2 ℚ G) = aeval P.generator4 G := by
  change aeval P.generator4 (map (algebraMap ℤ ℚ) G) = _
  exact aeval_map_algebraMap ℚ _ _

private theorem exists_clear_denominators_C {τ : Type} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ, castPoly2 ℚ z = C (N : ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [castPoly2, map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, C (N₂ : ℤ) * z₁ + C (N₁ : ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, castPoly2, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring

private theorem map_weightedHomogeneousComponent {τ : Type} (w : τ → ℕ) (m : ℕ)
    (z : MvPolynomial τ ℤ) :
    castPoly2 ℚ (weightedHomogeneousComponent w m z) = weightedHomogeneousComponent w m (castPoly2 ℚ z) := by
  ext e
  simp only [castPoly2, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem aeval_weighted_component_eq_zero2 (P : NormalThetaPresentation g M)
    {k : MvPolynomial P.PresentationVariable2 ℚ} (hk : aeval P.generator4 k = 0) (m : ℕ) :
    aeval P.generator4 (weightedHomogeneousComponent P.lossWeight m k) = 0 := by
  obtain ⟨N, hN, z, hz⟩ := exists_clear_denominators_C k
  have hZMemKer : z ∈ P.relationIdeal2 := by
    rw [NormalThetaPresentation.relationIdeal2, RingHom.mem_ker, ← aeval_map_rat_eq_aeval2, hz, map_mul, hk, mul_zero]
  have h := P.weighted_component_mem_kernel hZMemKer m
  rw [NormalThetaPresentation.relationIdeal2, RingHom.mem_ker, ← aeval_map_rat_eq_aeval2, map_weightedHomogeneousComponent, hz,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact (map_ne_zero (algebraMap ℚ (FunctionField3 g))).mpr (Nat.cast_ne_zero.mpr hN.ne')

private theorem weightedComponent_zero_mul_positive {τ : Type} {w : τ → ℕ} {T : MvPolynomial τ ℚ} {d : ℕ}
    (hT : T.IsWeightedHomogeneous w d) (hd : 0 < d) (y : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w 0 (T * y) = 0 := by
  classical
  ext e
  have hz : (0 : MvPolynomial τ ℚ).coeff e = 0 := by simp
  rw [coeff_weightedHomogeneousComponent, hz, coeff_mul]
  split_ifs with he
  · refine Finset.sum_eq_zero fun antidiagPair hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : T.coeff antidiagPair.1 = 0
    · rw [ha, zero_mul]
    · have h1 : Finsupp.weight w antidiagPair.1 = d := hT ha
      have h2 : Finsupp.weight w antidiagPair.1 + Finsupp.weight w antidiagPair.2 = 0 := by rw [← map_add, hab, he]
      omega
  · rfl

private theorem thetaProduct_isWeightedHomogeneous (P : NormalThetaPresentation g M)
    (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) :
    (castPoly2 ℚ (selectedThetaMonomial (η := P.η) σ₀)).IsWeightedHomogeneous P.lossWeight (4 ^ g) := by
  have h := IsWeightedHomogeneous.prod (w := P.lossWeight) Finset.univ
    (fun s => (X (Sum.inl (σ₀ s)) : MvPolynomial P.PresentationVariable2 ℚ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℚ P.lossWeight (Sum.inl (σ₀ s))
  have hcard : Fintype.card (ThetaCharacteristic g 2) = 4 ^ g := by
    simp only [ThetaCharacteristic, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at h
  simpa [selectedThetaMonomial, castPoly2, map_prod] using h

theorem plane_model_regular_criterion {P : NormalThetaPresentation g M} {m : ℕ} (f : Fin m → MvPolynomial P.PresentationVariable2 ℤ)
    (hf : ∀ j, f j ∈ P.relationIdeal2) (hSpanTop7 : ∀ F ∈ P.relationIdeal2, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ)
    (hreg : ∀ x, castPoly2 ℚ (thetaProductPolynomial (η := P.η) n) * x ∈ eliminationIdeal P f σ₀ → x ∈ eliminationIdeal P f σ₀) :
    thetaProductLinearCombination M n ≠ 0 := by
  intro h0
  have hch : thetaProductPolynomial (η := P.η) n ∈ P.relationIdeal2 := by
    rw [NormalThetaPresentation.relationIdeal2, RingHom.mem_ker, P.aeval_thetaProductPolynomial, h0, map_zero]
  obtain ⟨N, hN, hNMem⟩ := hSpanTop7 _ hch
  have h1 : castPoly2 ℚ (N • thetaProductPolynomial (η := P.η) n) ∈ eliminationIdeal P f σ₀ := by
    have h := Ideal.mem_map_of_mem (castPoly2 ℚ) hNMem
    rw [Ideal.map_span] at h
    refine Ideal.span_mono ?_ h
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨some j, rfl⟩
  rw [map_nsmul] at h1
  have h2 := Submodule.smul_of_tower_mem _ ((N : ℚ)⁻¹) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')] at h2
  have hOneMem : (1 : MvPolynomial P.PresentationVariable2 ℚ) ∈ eliminationIdeal P f σ₀ := hreg 1 (by rwa [mul_one])
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hOneMem
  rw [Fintype.sum_option] at hc
  have hw := congrArg (fun p => aeval P.generator4 (weightedHomogeneousComponent P.lossWeight 0 p)) hc
  simp only [map_add, map_sum] at hw
  rw [(isWeightedHomogeneous_one (R := ℚ) P.lossWeight).weightedHomogeneousComponent_same, map_one] at hw
  have hT : weightedHomogeneousComponent P.lossWeight 0
      (c none * Option.elim none (castPoly2 ℚ (selectedThetaMonomial (η := P.η) σ₀)) fun j => castPoly2 ℚ (f j)) = 0 := by
    rw [Option.elim_none, mul_comm]
    exact weightedComponent_zero_mul_positive (thetaProduct_isWeightedHomogeneous P σ₀)
      (by positivity) _
  have hAevalDegZero : ∀ j, aeval P.generator4 (weightedHomogeneousComponent P.lossWeight 0
      (c (some j) * Option.elim (some j) (castPoly2 ℚ (selectedThetaMonomial (η := P.η) σ₀)) fun j => castPoly2 ℚ (f j))) = 0 := by
    intro j
    refine aeval_weighted_component_eq_zero2 P ?_ 0
    rw [Option.elim_some, map_mul, aeval_map_rat_eq_aeval2, RingHom.mem_ker.mp (hf j), mul_zero]
  simp only [hT, map_zero, zero_add, hAevalDegZero, Finset.sum_const_zero] at hw
  exact one_ne_zero hw.symm

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
