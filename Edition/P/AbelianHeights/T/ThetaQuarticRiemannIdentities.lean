/- Reading edition
Derives Riemann-type quartic theta identities via a 4×4 Hadamard transform, yielding
Wronskian-style relations between theta functions and their derivatives that transfer to
the holomorphic function field.
-/

module
public import P.AbelianHeights.T.ThetaFiberDerivationFrameConstruction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open Matrix Complex ArithmeticCore.AbelianHeights2 ArithmeticCore.HeightUnderFieldExtension

variable {g : ℕ}

abbrev CharacteristicQuadruple (g M : ℕ) : Type :=
  ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M

abbrev HalfCharacteristicIndex (g : ℕ) : Type := Fin 2 × (Fin g → Fin 2) × (Fin g → Fin 2)

private theorem exists_exp_int_eq_pow {M : ℕ} (hM : 0 < M) (m : ℤ) :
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

private def parityMatrix : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem thetaCharacteristic_eq (k m : Fin 4) : riemannHadamardMatrix k m = 1 / 2 - (parityMatrix k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [riemannHadamardMatrix, parityMatrix]

private theorem sum_char_mul_div_eq {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (parityMatrix k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (parityMatrix k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

private theorem quartic_theta_transform {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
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
      a' α k j = liftCoeffs j - ∑ m, parityMatrix k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = hbStep j - ∑ m, parityMatrix k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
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
    have h := sum_char_mul_div_eq k riemannHadamardMatrix thetaCharacteristic_eq hHReal hMr (fun m => (a m j : ℝ)) (liftCoeffs j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [riemannTransformedChar]
    rw [h, ha']
    push_cast
    ring
  have hShift : ∀ (z : Fin 4 → Fin g → ℂ) β, riemannTransformedArg (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (riemannHadamardMatrix k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (riemannHadamardMatrix k m : ℂ) = 1 / 2 - (parityMatrix k m : ℂ) := fun k m => by
      rw [thetaCharacteristic_eq]
      push_cast
      ring
    have h := sum_char_mul_div_eq k (fun k m => (riemannHadamardMatrix k m : ℂ)) ht hHComplex hMCast2 (fun m => (b m j : ℂ)) (hbStep j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast hsb j)
    simp only [riemannTransformedArg, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · obtain ⟨m, hm⟩ := exists_exp_int_eq_pow hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j)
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

private theorem theta_product_quartic_expansion {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → ThetaCharacteristic g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → ThetaCharacteristic g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z w : Fin 4 → Fin g → ℂ,
        (∀ k, w k = fun j => ∑ i, (riemannHadamardMatrix k i : ℂ) * z i j) →
        (2 : ℂ) ^ g * ∏ i, weightedThetaSeries2 0 M τ (z i) (e i) =
            ∑ α, ∑ β, l α β * ∏ k, weightedThetaSeries2 0 M τ (w k) (q α β k) ∧
        ∀ (i : Fin 4) (j : Fin g),
          (2 : ℂ) ^ g * ∏ m, weightedThetaSeries2 ((Pi.single i {j} : Fin 4 → Multiset (Fin g)) m) M τ (z m) (e m) =
            ∑ α, ∑ β, l α β * ∑ k, (riemannHadamardMatrix i k : ℂ) *
              ∏ m, weightedThetaSeries2 ((Pi.single k {j} : Fin 4 → Multiset (Fin g)) m) M τ (w m) (q α β m) := by
  have hEvenCast : ∀ f : Fin 4 → ℕ, Even (∑ i, f i) → Even (∑ i, (f i : ℤ)) := fun f h => by
    have h' := (Int.even_coe_nat _).2 h
    push_cast at h'
    exact h'
  obtain ⟨q, l, hl, h⟩ := quartic_theta_transform hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
    (fun j => hEvenCast _ (he j).1) (fun j => hEvenCast _ (he j).2)
  have hP : ∀ (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin 4 → Fin g → ℂ),
      ∏ i, weightedThetaSeries2 (S i) M τ (z i) (e i) = quadWeightedThetaProduct S τ (fun i j => ((((e i).1 j : ℕ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((((e i).2 j : ℕ) : ℤ) : ℂ) / M) := fun S τ z => by
    simp only [quadWeightedThetaProduct, weightedThetaSeries2, Int.cast_natCast]
  refine ⟨q, l, hl, fun τ hτ z w hw => ⟨?_, fun i j => ?_⟩⟩
  · rw [show ∏ i, weightedThetaSeries2 0 M τ (z i) (e i) = quadWeightedThetaProduct 0 τ _ _ from hP 0 τ z, riemann_theta_quartic_identity hτ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hw]
    linear_combination h α β 0 τ z
  · rw [hP, quartic_relation_first_deriv hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hw]
    linear_combination (riemannHadamardMatrix i k : ℂ) * h α β (Pi.single k {j}) τ z

theorem thetaSeries_neg_arg {M : ℕ} (hM : 0 < M) (c : ThetaCharacteristic g M) :
    ∃ (c' : ThetaCharacteristic g M) (n : ℕ), ∀ (S : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
        weightedThetaSeries2 S M τ (-z) c = (-1) ^ S.card * exp (2 * Real.pi * I / M) ^ n * weightedThetaSeries2 S M τ z c' := by
  obtain ⟨c', n, -, h⟩ := exists_level_char_representative hM (fun j => -((c.1 j : ℕ) : ℤ))
    (fun j => -((c.2 j : ℕ) : ℤ))
  refine ⟨c', n, fun S τ z => ?_⟩
  rw [mul_assoc, ← h, ← derivedTheta_neg]
  unfold weightedThetaSeries2
  congr 1 <;> funext j <;> simp <;> ring

private theorem theta_wronskian_quartic_identity {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : ThetaCharacteristic g M}
    (h : evenCharacteristicSum a b c d) :
    ∃ (q : HalfCharacteristicIndex g → CharacteristicQuadruple g M) (n : HalfCharacteristicIndex g → ℕ), ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d *
            (weightedThetaSeries2 0 M τ z b * weightedThetaSeries2 {j} M τ z a - weightedThetaSeries2 0 M τ z a * weightedThetaSeries2 {j} M τ z b) =
          ∑ p, exp (2 * Real.pi * I / M) ^ n p * weightedThetaSeries2 0 M τ z (q p).1 * weightedThetaSeries2 0 M τ z (q p).2.1 *
            weightedThetaSeries2 0 M τ 0 (q p).2.2.1 * weightedThetaSeries2 {j} M τ 0 (q p).2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := theta_product_quartic_expansion hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose n hn using hl
  refine ⟨fun p => if p.1 = 0 then (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 3, q p.2.1 p.2.2 2)
    else (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 2, q p.2.1 p.2.2 3), fun p => n p.2.1 p.2.2,
    fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (riemannHadamardMatrix k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [riemannHadamardMatrix, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : CharacteristicQuadruple g M → ℂ,
      ∀ x, F x = weightedThetaSeries2 0 M τ z x.1 * weightedThetaSeries2 0 M τ z x.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.1 *
        weightedThetaSeries2 {j} M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ m, weightedThetaSeries2 ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) -
        (2 : ℂ) ^ g * ∏ m, weightedThetaSeries2 ((Pi.single 1 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * F (q α β 0, q α β 1, q α β 3, q α β 2) +
          l α β * F (q α β 0, q α β 1, q α β 2, q α β 3)) := by
        rw [h1 0 j, h1 1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, riemannHadamardMatrix, hF]
        ring
    _ = _ := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [hF, hn]
        simp
        ring

private theorem generator_eq_algebraMap (F : SiegelChartAlgebra g) :
    baseToFiberField g F = algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (basePullback g F) := rfl

private theorem derivative_algebraMap (M : ℕ) (j : Fin g) (a : ThetaCharacteristic g M) :
    fiberFieldDerivation j (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (scaledThetaGenerator M a)) =
      algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (fiberScaleCoord g * scaledWeightedTheta {j} M 1 a) := by
  rw [fiber_field_derivation_algebraMap, scaledThetaGenerator, Derivation.leibniz,
    fiber_deriv_fiberScaleCoord, fiber_deriv_scaledWeightedTheta, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private theorem ext_of_value_eq {f f' : ExtendedChartAlgebra g} (h : ∀ x, holomorphicAlgebra.value2 x f = holomorphicAlgebra.value2 x f') :
    f = f' := Subtype.ext (funext h)

private theorem value_thetaSeries (x : extendedChartOpen g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : ThetaCharacteristic g M) : holomorphicAlgebra.value2 x (scaledWeightedTheta s M r c) =
      weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem value_scalar_eq (x : extendedChartOpen g) : holomorphicAlgebra.value2 x (fiberScaleCoord g) = x.1 (.inr none) := rfl

private theorem value_constant_eq (x : extendedChartOpen g) :
    holomorphicAlgebra.value2 x (basePullback g (scaleCoordinate2 g)) = x.1 (.inl none) := rfl

private theorem value_monomialTerm (x : extendedChartOpen g) (s : Multiset (Fin g)) (M : ℕ)
    (c : ThetaCharacteristic g M) : holomorphicAlgebra.value2 x (basePullback g (derivedThetaFunction s M c)) =
      weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => x.1 (.inl t)) 0 c := rfl

theorem wronskian_identity_to_function_field {ι : Type} [Fintype ι] {M : ℕ} {a b c d : ThetaCharacteristic g M} (q : ι → CharacteristicQuadruple g M) (l : ι → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d *
          (weightedThetaSeries2 0 M τ z b * weightedThetaSeries2 {j} M τ z a - weightedThetaSeries2 0 M τ z a * weightedThetaSeries2 {j} M τ z b) =
        ∑ x : ι, l x * weightedThetaSeries2 0 M τ z (q x).1 * weightedThetaSeries2 0 M τ z (q x).2.1 *
          weightedThetaSeries2 0 M τ 0 (q x).2.2.1 * weightedThetaSeries2 {j} M τ 0 (q x).2.2.2) (j : Fin g) :
    (2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M c) * baseToFiberField g (thetaGenerator M d) *
        (fiberTheta M b * fiberFieldDerivation j (fiberTheta M a) -
          fiberTheta M a * fiberFieldDerivation j (fiberTheta M b)) =
      ∑ x : ι, algebraMap ℂ (ThetaFiberFractionField g) (l x) * fiberTheta M (q x).1 * fiberTheta M (q x).2.1 *
        baseToFiberField g (thetaGenerator M (q x).2.2.1) * scaledThetaGradientEntry M (q x).2.2.2 j := by
  have hA :
      (2 : ExtendedChartAlgebra g) ^ g * basePullback g (thetaGenerator M c) * basePullback g (thetaGenerator M d) *
          (scaledThetaGenerator M b * (fiberScaleCoord g * scaledWeightedTheta {j} M 1 a) -
            scaledThetaGenerator M a * (fiberScaleCoord g * scaledWeightedTheta {j} M 1 b)) =
        ∑ x : ι, algebraMap ℂ (ExtendedChartAlgebra g) (l x) * scaledThetaGenerator M (q x).1 * scaledThetaGenerator M (q x).2.1 *
          basePullback g (thetaGenerator M (q x).2.2.1) * basePullback g (scaleCoordinate2 g * derivedThetaFunction {j} M (q x).2.2.2) := by
    refine ext_of_value_eq fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      scaledThetaGenerator, thetaGenerator, value_thetaSeries, value_scalar_eq, value_constant_eq,
      value_monomialTerm, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (ExtendedChartAlgebra g) (ThetaFiberFractionField g)] at h
  simp only [fiberTheta, derivative_algebraMap, scaledThetaGradientEntry, generator_eq_algebraMap, map_mul]
  linear_combination h

theorem theta_wronskian_identity_function_field {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : ThetaCharacteristic g M}
    (h : evenCharacteristicSum a b c d) :
    ∃ (q : HalfCharacteristicIndex g → CharacteristicQuadruple g M) (n : HalfCharacteristicIndex g → ℕ), ∀ j : Fin g,
      (2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M c) * baseToFiberField g (thetaGenerator M d) *
          (fiberTheta M b * fiberFieldDerivation j (fiberTheta M a) -
            fiberTheta M a * fiberFieldDerivation j (fiberTheta M b)) =
        ∑ p, algebraMap ℂ (ThetaFiberFractionField g) (exp (2 * Real.pi * I / M) ^ n p) * fiberTheta M (q p).1 *
          fiberTheta M (q p).2.1 * baseToFiberField g (thetaGenerator M (q p).2.2.1) * scaledThetaGradientEntry M (q p).2.2.2 j := by
  obtain ⟨q, n, hrel⟩ := theta_wronskian_quartic_identity hM h2 h
  exact ⟨q, n, wronskian_identity_to_function_field q _ hrel⟩

theorem jacobian_det_eq_c_mul {M : ℕ} (c : ℕ) (E : Fin g → ThetaCharacteristic g M) :
    scaledBaseCoordinateSquare g c * (Matrix.of fun i j => scaledThetaGradientEntry M (E i) j).det = c * baseToFiberField g (scaledGradientDet M E) := by
  symm
  have hm : (Matrix.of fun i j => scaledThetaGradientEntry M (E i) j) =
      (baseToFiberField g).mapMatrix (scaleCoordinate2 g • Matrix.of fun i j => derivedThetaFunction {j} M (E i)) := by
    ext i j
    rfl
  rw [scaledBaseCoordinateSquare, scaledGradientDet, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc, ← map_mul]
  congr 2
  ring

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
