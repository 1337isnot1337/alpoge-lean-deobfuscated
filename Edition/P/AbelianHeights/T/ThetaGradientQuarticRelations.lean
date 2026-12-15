/- Reading edition
Uses Riemann-type quartic theta identities with Hadamard sign changes to express symmetric
products of theta gradients as integer polynomials of bounded size in theta constants and
a root of unity.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces
public import P.AbelianHeights.W.WeightedThetaQuarticRelations
public import P.AbelianHeights.T.ThetaQuarticRiemannIdentities
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial Matrix Complex ArithmeticCore.V.Vojta

variable {g : ℕ}

private theorem exists_nat_pow_exp_int_div {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * m / M) = exp (2 * Real.pi * I / M) ^ n := by
  have hk : (((m % M).toNat : ℕ) : ℤ) = m % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm : ((m : ℤ) : ℂ) = (((m % M).toNat : ℕ) : ℂ) + M * ((m / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv m M
    rw [← hk] at h
    exact_mod_cast h.symm
  have hMCast2 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * I * m / M =
      ((m % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((m / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hm]
    field_simp
  refine ⟨(m % M).toNat, ?_⟩
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def transformMask : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem transform_eq_half_sub_mask (k m : Fin 4) : riemannHadamardMatrix k m = 1 / 2 - (transformMask k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [riemannHadamardMatrix, transformMask]

private theorem transform_div_add_half_eq_div {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (transformMask k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (transformMask k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

private theorem exists_transformed_theta_product {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → ThetaCharacteristic g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ (α β : Fin g → Fin 2) (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
        (z : Fin 4 → Fin g → ℂ),
        (2 : ℂ) ^ g * riemannPhaseFactor (fun i j => (a i j : ℝ) / M) β *
            quadWeightedThetaProduct S τ (riemannTransformedChar (fun i j => (a i j : ℝ) / M) α)
              (riemannTransformedArg (fun i j => z i j + (b i j : ℂ) / M) β) =
          l α β * ∏ k, weightedThetaSeries2 (S k) M τ (fun j => ∑ i, (riemannHadamardMatrix k i : ℂ) * z i j) (q α β k) := by
  obtain ⟨H, hH⟩ := h2
  have hHNe : H ≠ 0 := by
    rintro rfl
    omega
  have ha' : ∀ j, ∃ r, ∑ i, a i j = r + r := ha
  have hb' : ∀ j, ∃ r, ∑ i, b i j = r + r := hb
  choose liftCoeffs hsa using ha'
  choose hbStep hsb using hb'
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ α k j,
      a' α k j = liftCoeffs j - ∑ m, transformMask k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = hbStep j - ∑ m, transformMask k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  have hExistsCoeff : ∀ (α β : Fin g → Fin 2) (k : Fin 4), ∃ (c : ThetaCharacteristic g M) (n : ℕ),
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ),
        weightedShiftedThetaSum s τ (fun j => (a' α k j : ℝ) / M) (fun j => w j + (b' β k j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ n * weightedThetaSeries2 s M τ w c := fun α β k => by
    obtain ⟨c, n, -, h⟩ := exists_level_char_representative hM (a' α k) (b' β k)
    exact ⟨c, n, h⟩
  choose q n hq using hExistsCoeff
  have hMr : (M : ℝ) = 2 * H := by exact_mod_cast hH
  have hMCast2 : (M : ℂ) = 2 * H := by exact_mod_cast hH
  have hHReal : (H : ℝ) ≠ 0 := by exact_mod_cast hHNe
  have hHComplex : (H : ℂ) ≠ 0 := by exact_mod_cast hHNe
  have hshift : ∀ α, riemannTransformedChar (fun i j => (a i j : ℝ) / M) α = fun k j => (a' α k j : ℝ) / M := by
    intro α
    funext k j
    have h := transform_div_add_half_eq_div k riemannHadamardMatrix transform_eq_half_sub_mask hHReal hMr (fun m => (a m j : ℝ)) (liftCoeffs j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [riemannTransformedChar]
    rw [h, ha']
    push_cast
    ring
  have hShift : ∀ (z : Fin 4 → Fin g → ℂ) β, riemannTransformedArg (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (riemannHadamardMatrix k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (riemannHadamardMatrix k m : ℂ) = 1 / 2 - (transformMask k m : ℂ) := fun k m => by
      rw [transform_eq_half_sub_mask]
      push_cast
      ring
    have h := transform_div_add_half_eq_div k (fun k m => (riemannHadamardMatrix k m : ℂ)) ht hHComplex hMCast2 (fun m => (b m j : ℂ)) (hbStep j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast hsb j)
    simp only [riemannTransformedArg, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_pow_exp_int_div hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j)
    refine ⟨m + ∑ k, n α β k, ?_⟩
    dsimp only
    rw [pow_add, ← hm, Finset.prod_pow_eq_pow_sum]
    congr 2
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
  have hProdEq : ∏ k, weightedShiftedThetaSum (S k) τ (fun j => (a' α k j : ℝ) / M)
      (fun j => (∑ i, (riemannHadamardMatrix k i : ℂ) * z i j) + (b' β k j : ℂ) / M) =
      (∏ k, exp (2 * Real.pi * I / M) ^ n α β k) *
        ∏ k, weightedThetaSeries2 (S k) M τ (fun j => ∑ i, (riemannHadamardMatrix k i : ℂ) * z i j) (q α β k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hq α β k _ _ _
  rw [hshift, hShift]
  simp only [quadWeightedThetaProduct, riemannPhaseFactor]
  rw [hProdEq, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  ring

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

private theorem even_sum_fst_of_compatible {M : ℕ} {a b c d : ThetaCharacteristic g M} (h : evenCharacteristicSum a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → ThetaCharacteristic g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem even_sum_snd_of_compatible {M : ℕ} {a b c d : ThetaCharacteristic g M} (h : evenCharacteristicSum a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → ThetaCharacteristic g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem theta_deriv_signed_characteristic {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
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

private theorem theta_product_signed_characteristics {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → ThetaCharacteristic g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    quadWeightedThetaProduct S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * weightedThetaSeries2 (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => theta_deriv_signed_characteristic (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem exists_signed_theta_deriv_transform {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → ThetaCharacteristic g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → ThetaCharacteristic g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, ∃ m : ℕ, l p = exp (2 * Real.pi * I / M) ^ m) ∧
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
  obtain ⟨q, l, hl, h⟩ := exists_transformed_theta_product hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => even_signed_sum_of_even_sum ε _ hε (hχ₁ t))
    (fun t => even_signed_sum_of_even_sum ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := theta_product_signed_characteristics 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, riemann_theta_quartic_identity hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← theta_product_signed_characteristics _ τ χ ε hε z, quartic_relation_second_deriv hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (riemannHadamardMatrix i k : ℂ) * (riemannHadamardMatrix i' k' : ℂ) * e

private theorem sum_transform_pair_eq_four_mul (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (riemannHadamardMatrix i k : ℂ) * (riemannHadamardMatrix i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, riemannHadamardMatrix]
  ring


private theorem vec_four_apply {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem sum_fin_four_fin_four_comm {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def pairSigns (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem pair_signs_eq_one_or_neg_one (e : Fin 2 × Fin 2) (i : Fin 4) : pairSigns e i = 1 ∨ pairSigns e i = -1 := by
  fin_cases i <;> simp [pairSigns, neg_one_pow_eq_or]

private theorem weighted_sign_sum_mixed_terms (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((pairSigns e 0 * pairSigns e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((pairSigns e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, pairSigns,
    vec_four_apply, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem weighted_sign_sum_mixed_terms_mul (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((pairSigns e 0 * pairSigns e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((pairSigns e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← weighted_sign_sum_mixed_terms, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem theta_gradient_quartic_identity {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    {a b c d : ThetaCharacteristic g M} (h : evenCharacteristicSum a b c d) :
    ∃ (q : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) →
        ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M)
      (u : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℤ)
      (n : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℕ),
      (∀ p, u p = 1 ∨ u p = -1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * weightedThetaSeries2 0 M τ 0 (q p).1 *
          weightedThetaSeries2 0 M τ 0 (q p).2.1 * weightedThetaSeries2 0 M τ 0 (q p).2.2.1 * weightedThetaSeries2 0 M τ 0 (q p).2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d *
            (weightedThetaSeries2 {j} M τ 0 a * weightedThetaSeries2 {k} M τ 0 b + weightedThetaSeries2 {k} M τ 0 a * weightedThetaSeries2 {j} M τ 0 b) =
          ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * weightedThetaSeries2 0 M τ 0 (q p).1 *
            weightedThetaSeries2 0 M τ 0 (q p).2.1 * weightedThetaSeries2 0 M τ 0 (q p).2.2.1 *
            weightedThetaSeries2 {j, k} M τ 0 (q p).2.2.2 := by
  classical
  choose q l hl H using fun e => exists_signed_theta_deriv_transform hM h2 ![a, b, c, d] (pairSigns e) (pair_signs_eq_one_or_neg_one e)
    (even_sum_fst_of_compatible h) (even_sum_snd_of_compatible h)
  choose n hn using hl
  have hu : ∀ p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2),
      pairSigns p.1 0 * pairSigns p.1 1 = 1 ∨ pairSigns p.1 0 * pairSigns p.1 1 = -1 := fun p => by
    rcases pair_signs_eq_one_or_neg_one p.1 0 with h0 | h0 <;> rcases pair_signs_eq_one_or_neg_one p.1 1 with h1 | h1 <;> simp [h0, h1]
  refine ⟨fun p => (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0),
    fun p => pairSigns p.1 0 * pairSigns p.1 1, fun p => n p.1 p.2, hu, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((pairSigns e 0 * pairSigns e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      vec_four_apply] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, pairSigns]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((pairSigns e 0 * pairSigns e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [sum_fin_four_fin_four_comm (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, sum_transform_pair_eq_four_mul,
      Pi.zero_apply, smul_zero, mul_zero, Finset.sum_const_zero, hz] at key
    rw [weighted_sign_sum_mixed_terms_mul (fun s m => weightedThetaSeries2 s M τ 0 (![a, b, c, d] m))] at key
    simp only [vec_four_apply] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

private theorem bounded_mono237 {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : s ≤ t) (hP : Bounded2 s P) :
    Bounded2 t P :=
  (polynomial_bound_properties2 σ σ s t P 0).1 h hP

private theorem bounded_X10 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := polynomial_bound_properties2 σ σ 0 0 0 0
  exact h i

private theorem bounded_C4 {σ : Type} {m : ℤ} (hm : m.natAbs ≤ 1) : Bounded2 0 (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := polynomial_bound_properties2 σ σ 0 0 0 0
  exact h m (by simpa using hm)

private theorem bounded_mul_of_bounded {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 s P) (hQ : Bounded2 t Q) :
    Bounded2 (s + t) (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ s t P Q
  exact h hP hQ

private theorem bounded_pow8 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 s P) (k : ℕ) :
    Bounded2 (k * s) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ s s P P
  exact h hP k

private theorem bounded_sum28 {σ ι : Type} {s : ℕ} (S : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ S, Bounded2 s (f i)) : Bounded2 (s + S.card) (∑ i ∈ S, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ ι s s 0 0
  exact (h S f hf).1

private theorem even_char_quartet {M : ℕ} (a : ThetaCharacteristic g M) (e e' : EvenChar g M) :
    evenCharacteristicSum e.1 e'.1 a a := fun j =>
  ⟨by rw [add_assoc]; exact ((e.2 j).1.add (e'.2 j).1).add ⟨_, rfl⟩,
    by rw [add_assoc]; exact ((e.2 j).2.add (e'.2 j).2).add ⟨_, rfl⟩⟩

private theorem exp_pow_eq_root_pow {M : ℕ} (hM : 0 < M) (m : ℕ) :
    exp (2 * Real.pi * I / M) ^ m = thetaRootOfUnity M ^ (8 * M * (m % M)) := by
  have hMCast2 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hRootPow : thetaRootOfUnity M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
    rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h1 : exp (2 * Real.pi * I / M) ^ M = 1 := by
    rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [pow_mul, hRootPow]
  conv_lhs => rw [← Nat.mod_add_div m M, pow_add, pow_mul, h1, one_pow, mul_one]

private theorem relation_size_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g M : ℕ) :
    8 * M * M + 3 + 2 * 2 * (2 ^ g * 2 ^ g) ≤ G' (g + M) := by
  have h := hG.1
  have hM1 : M ≤ G^[1] (g + M) := (Nat.le_add_left M g).trans (h.le_growth_iterate 1 _)
  have hg1 : g ≤ G^[1] (g + M) := (Nat.le_add_right g M).trans (h.le_growth_iterate 1 _)
  have hk : ∀ k ≤ 1000, k ≤ G^[2] (g + M) := fun k hk => hk.trans (h.thousand_le_iterate _)
  have hEightMLe : 8 * M ≤ G^[3] (g + M) := h.val_prod_le_add (hk 8 (by norm_num)) (h.up hM1 (by norm_num))
  have hEightMulSq : 8 * M * M ≤ G^[4] (g + M) := h.val_prod_le_add hEightMLe (h.up hM1 (by norm_num))
  have h2g : 2 ^ g ≤ G^[2] (g + M) := h.two_pow_le_growth hg1
  have hPowSqLe : 2 ^ g * 2 ^ g ≤ G^[3] (g + M) := h.val_prod_le_add h2g h2g
  have hPowLeFour : 2 * 2 * (2 ^ g * 2 ^ g) ≤ G^[4] (g + M) := h.val_prod_le_add (h.up (hk 4 (by norm_num)) (by norm_num)) hPowSqLe
  have hA : 8 * M * M + 3 ≤ G^[5] (g + M) := h.val_add_le hEightMulSq (h.up (hk 3 (by norm_num)) (by norm_num))
  exact hG.le (h.val_add_le hA (h.up hPowLeFour (by norm_num))) (by norm_num)

private theorem aeval_relation_monomial {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u : ℤ) (m : ℕ)
    (x y z : ThetaCharacteristic g M) :
    aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) (thetaConstant M τ))
        (C u * X none ^ (8 * M * (m % M)) * X (some x) * X (some y) * X (some z)) =
      (u : ℂ) * exp (2 * Real.pi * I / M) ^ m * weightedThetaSeries2 0 M τ 0 x * weightedThetaSeries2 0 M τ 0 y *
        weightedThetaSeries2 0 M τ 0 z := by
  simp only [map_mul, map_pow, aeval_C, aeval_X, Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, map_intCast,
    thetaConstant, theta_eq_weightedTheta_zero, exp_pow_eq_root_pow hM]

private theorem sum_filter_mul_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → κ) (f : ι → ℂ)
    (F : κ → ℂ) : ∑ c, (∑ p ∈ Finset.univ.filter (fun p => t p = c), f p) * F c = ∑ p, f p * F (t p) := by
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ t (fun p => f p * F (t p))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2]

public theorem gradient_relations_exist : GradientRelationsLift := by
  classical
  intro G G' hG g M hM h2
  choose q u n hu H using fun (a : ThetaCharacteristic g M) (e e' : EvenChar g M) =>
    theta_gradient_quartic_identity hM h2 (even_char_quartet a e e')
  refine ⟨fun a e e' c => ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c),
    C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) *
      X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1), fun a e e' => ⟨fun c => ⟨?_, ?_⟩, fun τ hτ => ?_⟩⟩
  · have hBounded : ∀ p, Bounded2 (8 * M * M + 3) (C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) *
        X (some (q a e e' p).1) * X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1) :
          MvPolynomial (Option (ThetaCharacteristic g M)) ℤ) := fun p => by
      have hC : Bounded2 0 (C (u a e e' p) : MvPolynomial (Option (ThetaCharacteristic g M)) ℤ) :=
        bounded_C4 (by rcases hu a e e' p with h | h <;> simp [h])
      have hk : 8 * M * (n a e e' p % M) ≤ 8 * M * M := Nat.mul_le_mul_left _ (Nat.mod_lt _ hM).le
      refine bounded_mono237 ?_ (bounded_mul_of_bounded (bounded_mul_of_bounded (bounded_mul_of_bounded (bounded_mul_of_bounded hC
        (bounded_pow8 (bounded_X10 none) _)) (bounded_X10 _)) (bounded_X10 _)) (bounded_X10 _))
      simp only [mul_one, zero_add]
      linarith
    have hcard : (Finset.univ.filter fun p => (q a e e' p).2.2.2 = c).card ≤ 2 * 2 * (2 ^ g * 2 ^ g) :=
      (Finset.card_filter_le _ _).trans (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun])
    exact bounded_mono237 ((Nat.add_le_add_left hcard _).trans (relation_size_le_lift hG g M))
      (bounded_sum28 _ _ fun p _ => hBounded p)
  · refine (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ fun p _ =>
      (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_)
    have := ((((isWeightedHomogeneous_C (fun o : Option (ThetaCharacteristic g M) => o.elim 0 fun _ => (1 : ℕ))
      (u a e e' p)).mul ((isWeightedHomogeneous_X ℤ _ none).pow (8 * M * (n a e e' p % M)))).mul
        (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).1))).mul
          (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.1))).mul
            (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.2.1))
    simpa using this
  · dsimp only
    have hθ : ∀ c, thetaConstant M τ c = weightedThetaSeries2 0 M τ 0 c := fun c => theta_eq_weightedTheta_zero M τ 0 c
    have hAevalC : ∀ c, aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) (thetaConstant M τ))
        (∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), C (u a e e' p) *
          X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) * X (some (q a e e' p).2.1) *
            X (some (q a e e' p).2.2.1)) =
        ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), (u a e e' p : ℂ) *
          exp (2 * Real.pi * I / M) ^ n a e e' p * weightedThetaSeries2 0 M τ 0 (q a e e' p).1 *
            weightedThetaSeries2 0 M τ 0 (q a e e' p).2.1 * weightedThetaSeries2 0 M τ 0 (q a e e' p).2.2.1 := fun c => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => aeval_relation_monomial hM τ _ _ _ _ _
    refine ⟨?_, fun j k => ?_⟩
    · simp only [hAevalC, hθ]
      rw [sum_filter_mul_eq (fun p => (q a e e' p).2.2.2)]
      exact (H a e e' τ hτ).1
    · simp only [hAevalC, hθ, thetaGradient2]
      rw [sum_filter_mul_eq (fun p => (q a e e' p).2.2.2), ← (H a e e' τ hτ).2 j k]
      ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
