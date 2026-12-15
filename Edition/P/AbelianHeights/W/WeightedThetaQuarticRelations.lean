/- Reading edition
Combines signed Hadamard transformations and parity cancellation to derive quartic theta
identities with cyclotomic coefficients relating products of first weights to second
weights.
-/

module
public import P.AbelianHeights.R.RiemannQuarticThetaRelations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem collect_cyclotomic_coefficients {ι Q : Type*} [Fintype ι] [Fintype Q] {M : ℕ} (q : ι → Q) (l : ι → ℂ)
    (hl : ∀ p, l p ∈ cyclotomicIntegers2 M) :
    ∃ L : Q → ℂ, (∀ x, L x ∈ cyclotomicIntegers2 M) ∧ ∀ F : Q → ℂ, ∑ p, l p * F (q p) = ∑ x, L x * F x := by
  classical
  refine ⟨fun x => ∑ p, if q p = x then l p else 0, fun x => Subalgebra.sum_mem _ fun p _ => ?_, fun F => ?_⟩
  · split_ifs
    exacts [hl p, Subalgebra.zero_mem _]
  · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp

private theorem even_signed_sum_of_even_sum (ε n : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hn : Even (∑ i, n i)) :
    Even (∑ i, ε i * n i) := by
  have e : ∑ i, ε i * n i = ∑ i, n i - ∑ i, (1 - ε i) * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∀ i, Even ((1 - ε i) * n i) := fun i => by
    rcases hε i with h | h
    · simp [h]
    · exact ⟨n i, by rw [h]; ring⟩
  have h4 : Even (∑ i, (1 - ε i) * n i) := by
    rw [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  rw [e]
  exact hn.sub h4

private theorem even_first_characteristic_sum {M : ℕ} {a b c d : ThetaCharacteristic g M} (h : evenCharacteristicSum a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → ThetaCharacteristic g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem even_second_characteristic_sum {M : ℕ} {a b c d : ThetaCharacteristic g M} (h : evenCharacteristicSum a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → ThetaCharacteristic g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem weighted_theta_signed_shift {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : ThetaCharacteristic g M) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (z : Fin g → ℂ) :
    weightedShiftedThetaSum s τ (fun j => ((ε * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun j => z j + ((ε * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      (ε : ℂ) ^ s.card * weightedThetaSeries2 s M τ ((ε : ℂ) • z) c := by
  rcases hε with rfl | rfl
  · simp [weightedThetaSeries2]
  · have e1 : (fun j => ((-1 * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) = -fun j => ((c.1 j : ℕ) : ℝ) / M := by
      funext j
      simp only [Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun j => z j + ((-1 * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
        -fun j => (((-1 : ℤ) : ℂ) • z) j + ((c.2 j : ℕ) : ℂ) / M := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e1, e2, derivedTheta_neg, weightedThetaSeries2, Int.cast_neg, Int.cast_one]

private theorem quad_weighted_theta_signed_shift {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → ThetaCharacteristic g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    quadWeightedThetaProduct S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * weightedThetaSeries2 (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => weighted_theta_signed_shift (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem exists_signed_theta_transform {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → ThetaCharacteristic g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → ThetaCharacteristic g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, l p ∈ cyclotomicIntegers2 M) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin 4 → Fin g → ℂ,
        (2 : ℂ) ^ g * ∏ i, weightedThetaSeries2 0 M τ ((ε i : ℂ) • z i) (χ i) =
            ∑ p, l p * ∏ k, weightedThetaSeries2 0 M τ (fun t => ∑ r, (riemannHadamardMatrix k r : ℂ) * z r t) (q p k) ∧
          ∀ (i i' : Fin 4) (j j' : Fin g),
            (2 : ℂ) ^ g * ∏ m, (ε m : ℂ) ^ ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m).card *
                weightedThetaSeries2 ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  ((ε m : ℂ) • z m) (χ m) =
              ∑ p, l p * ∑ k, ∑ k', (riemannHadamardMatrix i k : ℂ) * (riemannHadamardMatrix i' k' : ℂ) *
                ∏ m, weightedThetaSeries2 ((Pi.single k {j} + Pi.single k' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  (fun t => ∑ r, (riemannHadamardMatrix m r : ℂ) * z r t) (q p m) := by
  obtain ⟨q, l, hl, h⟩ := riemann_quartic_identity_general hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => even_signed_sum_of_even_sum ε _ hε (hχ₁ t))
    (fun t => even_signed_sum_of_even_sum ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := quad_weighted_theta_signed_shift 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, riemann_theta_quartic_identity hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← quad_weighted_theta_signed_shift _ τ χ ε hε z, quartic_relation_second_deriv hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (riemannHadamardMatrix i k : ℂ) * (riemannHadamardMatrix i' k' : ℂ) * e

private theorem hadamard_row_difference_contraction (Y : Fin 4 → Fin 4 → ℂ) :
    (∑ k, ∑ k', (riemannHadamardMatrix 0 k : ℂ) * (riemannHadamardMatrix 0 k' : ℂ) * Y k k') +
        (∑ k, ∑ k', (riemannHadamardMatrix 1 k : ℂ) * (riemannHadamardMatrix 1 k' : ℂ) * Y k k') -
        (∑ k, ∑ k', (riemannHadamardMatrix 0 k : ℂ) * (riemannHadamardMatrix 1 k' : ℂ) * Y k k') -
        (∑ k, ∑ k', (riemannHadamardMatrix 1 k : ℂ) * (riemannHadamardMatrix 0 k' : ℂ) * Y k k') =
      Y 2 2 + Y 3 3 + Y 2 3 + Y 3 2 := by
  simp [Fin.sum_univ_four, riemannHadamardMatrix]
  ring

private theorem hadamard_double_row_sum (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (riemannHadamardMatrix i k : ℂ) * (riemannHadamardMatrix i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, riemannHadamardMatrix]
  ring


private theorem fin_four_vector_entries {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem weighted_hadamard_row_difference {ι : Type*} [Fintype ι] (l : ι → ℂ) (Y : ι → Fin 4 → Fin 4 → ℂ) :
    (∑ p, l p * ∑ k, ∑ k', (riemannHadamardMatrix 0 k : ℂ) * (riemannHadamardMatrix 0 k' : ℂ) * Y p k k') +
        (∑ p, l p * ∑ k, ∑ k', (riemannHadamardMatrix 1 k : ℂ) * (riemannHadamardMatrix 1 k' : ℂ) * Y p k k') -
        (∑ p, l p * ∑ k, ∑ k', (riemannHadamardMatrix 0 k : ℂ) * (riemannHadamardMatrix 1 k' : ℂ) * Y p k k') -
        (∑ p, l p * ∑ k, ∑ k', (riemannHadamardMatrix 1 k : ℂ) * (riemannHadamardMatrix 0 k' : ℂ) * Y p k k') =
      ∑ p, l p * (Y p 2 2 + Y p 3 3 + Y p 2 3 + Y p 3 2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← hadamard_row_difference_contraction (Y p)]
  ring

private theorem sum_fin_four_pair_swap {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def firstPairSigns (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem first_pair_signs_eq_one_or_neg (e : Fin 2 × Fin 2) (i : Fin 4) : firstPairSigns e i = 1 ∨ firstPairSigns e i = -1 := by
  fin_cases i <;> simp [firstPairSigns, neg_one_pow_eq_or]

private theorem sign_sum_extract_mixed_weights (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((firstPairSigns e 0 * firstPairSigns e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((firstPairSigns e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, firstPairSigns,
    fin_four_vector_entries, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem scaled_sign_sum_extract_mixed_weights (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((firstPairSigns e 0 * firstPairSigns e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((firstPairSigns e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← sign_sum_extract_mixed_weights, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem exists_theta_quartic_weight_identity {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : ThetaCharacteristic g M}
    (h : evenCharacteristicSum a b c d) :
    ∃ l : ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers2 M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d *
            (weightedThetaSeries2 0 M τ z a * weightedThetaSeries2 0 M τ z b) =
          ∑ x, l x * weightedThetaSeries2 0 M τ z x.1 * weightedThetaSeries2 0 M τ z x.2.1 *
            (weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.2) ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d *
            (weightedThetaSeries2 {j, k} M τ z a * weightedThetaSeries2 0 M τ z b + weightedThetaSeries2 0 M τ z a * weightedThetaSeries2 {j, k} M τ z b -
              weightedThetaSeries2 {j} M τ z a * weightedThetaSeries2 {k} M τ z b - weightedThetaSeries2 {k} M τ z a * weightedThetaSeries2 {j} M τ z b) =
          ∑ x, l x * weightedThetaSeries2 0 M τ z x.1 * weightedThetaSeries2 0 M τ z x.2.1 *
            (weightedThetaSeries2 {j, k} M τ 0 x.2.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.2 +
              weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 {j, k} M τ 0 x.2.2.2 +
              weightedThetaSeries2 {j} M τ 0 x.2.2.1 * weightedThetaSeries2 {k} M τ 0 x.2.2.2 +
              weightedThetaSeries2 {k} M τ 0 x.2.2.1 * weightedThetaSeries2 {j} M τ 0 x.2.2.2) := by
  classical
  obtain ⟨q, l, hl, H⟩ := exists_signed_theta_transform hM h2 ![a, b, c, d] (fun _ => 1) (fun _ => Or.inl rfl)
    (even_first_characteristic_sum h) (even_second_characteristic_sum h)
  obtain ⟨L, hL, hF⟩ := collect_cyclotomic_coefficients (fun p => (q p 0, q p 1, q p 2, q p 3)) l hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hT : ∀ m : Fin 4, (fun t => ∑ r, (riemannHadamardMatrix m r : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) r t) =
      (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m := fun m => by
    funext t
    fin_cases m <;> simp [riemannHadamardMatrix, Fin.sum_univ_four] <;> ring
  obtain ⟨H0, H2⟩ := H τ hτ ![z, z, 0, 0]
  simp only [hT, Int.cast_one, one_smul, one_pow, one_mul] at H0 H2
  refine ⟨?_, fun j k => ?_⟩
  · simp only [Fin.prod_univ_four, fin_four_vector_entries] at H0
    simp only [mul_assoc]
    rw [← hF fun x => weightedThetaSeries2 0 M τ z x.1 * (weightedThetaSeries2 0 M τ z x.2.1 *
      (weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.2))]
    refine Eq.trans ?_ (H0.trans ?_)
    · ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  · have key := congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (H2 0 0 j k) (H2 1 1 j k))
      (H2 0 1 j k)) (H2 1 0 j k)
    simp only [weighted_hadamard_row_difference] at key
    simp only [mul_assoc]
    rw [← hF fun x => weightedThetaSeries2 0 M τ z x.1 * (weightedThetaSeries2 0 M τ z x.2.1 *
      (weightedThetaSeries2 {j, k} M τ 0 x.2.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.2 +
        weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 {j, k} M τ 0 x.2.2.2 +
        weightedThetaSeries2 {j} M τ 0 x.2.2.1 * weightedThetaSeries2 {k} M τ 0 x.2.2.2 +
        weightedThetaSeries2 {k} M τ 0 x.2.2.1 * weightedThetaSeries2 {j} M τ 0 x.2.2.2))]
    refine Eq.trans ?_ (key.trans ?_)
    · simp +decide only [Fin.prod_univ_four, fin_four_vector_entries, Pi.add_apply, Pi.single_apply,
        Multiset.insert_eq_cons, Multiset.singleton_add, ↓reduceIte, add_zero, zero_add]
      ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      simp +decide only [Fin.prod_univ_four, fin_four_vector_entries, Pi.add_apply, Pi.single_apply,
        Multiset.insert_eq_cons, Multiset.singleton_add, ↓reduceIte, add_zero, zero_add]
      ring

theorem exists_theta_quartic_mixed_relation {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : ThetaCharacteristic g M}
    (h : evenCharacteristicSum a b c d) :
    ∃ l : ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers2 M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∑ x, l x * weightedThetaSeries2 0 M τ 0 x.1 * weightedThetaSeries2 0 M τ 0 x.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.1 *
          weightedThetaSeries2 0 M τ 0 x.2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d *
            (weightedThetaSeries2 {j} M τ 0 a * weightedThetaSeries2 {k} M τ 0 b + weightedThetaSeries2 {k} M τ 0 a * weightedThetaSeries2 {j} M τ 0 b) =
          ∑ x, l x * weightedThetaSeries2 0 M τ 0 x.1 * weightedThetaSeries2 0 M τ 0 x.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.1 *
            weightedThetaSeries2 {j, k} M τ 0 x.2.2.2 := by
  classical
  choose q l hl H using fun e => exists_signed_theta_transform hM h2 ![a, b, c, d] (firstPairSigns e) (first_pair_signs_eq_one_or_neg e)
    (even_first_characteristic_sum h) (even_second_characteristic_sum h)
  obtain ⟨L, hL, hF⟩ := collect_cyclotomic_coefficients (fun p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) =>
      (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0))
    (fun p => ((firstPairSigns p.1 0 * firstPairSigns p.1 1 : ℤ) : ℂ) * l p.1 p.2)
    fun p => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (hl _ _)
  refine ⟨L, hL, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((firstPairSigns e 0 * firstPairSigns e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      fin_four_vector_entries] at key
    simp only [mul_assoc]
    rw [← hF fun x => weightedThetaSeries2 0 M τ 0 x.1 * (weightedThetaSeries2 0 M τ 0 x.2.1 *
      (weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.2)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, firstPairSigns]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((firstPairSigns e 0 * firstPairSigns e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [sum_fin_four_pair_swap (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, hadamard_double_row_sum, Pi.zero_apply, smul_zero, mul_zero,
      Finset.sum_const_zero, hz] at key
    rw [scaled_sign_sum_extract_mixed_weights (fun s m => weightedThetaSeries2 s M τ 0 (![a, b, c, d] m))] at key
    simp only [fin_four_vector_entries] at key
    simp only [mul_assoc]
    rw [← hF fun x => weightedThetaSeries2 0 M τ 0 x.1 * (weightedThetaSeries2 0 M τ 0 x.2.1 *
      (weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 {j, k} M τ 0 x.2.2.2)), Fintype.sum_prod_type]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

end ArithmeticCore.AbelianHeights2
