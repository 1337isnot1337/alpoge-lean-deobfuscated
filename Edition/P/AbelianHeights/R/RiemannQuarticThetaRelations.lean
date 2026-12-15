/- Reading edition
Derives Riemann quartic theta identities with Hadamard-transformed arguments and
coefficients in the cyclotomic integers, yielding relations for theta derivatives,
duplication of arguments, and fourth powers.
-/

module
public import P.AbelianHeights.Q.QuarticThetaRelationDerivatives
public import P.AbelianHeights.D.DerivedThetaCharacteristicShifts

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def cyclotomicIntegers2 (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * Real.pi * I / M)}

def evenCharacteristicSum {M : ℕ} (a b c d : ThetaCharacteristic g M) : Prop :=
  ∀ j, Even ((a.1 j : ℕ) + b.1 j + c.1 j + d.1 j) ∧ Even ((a.2 j : ℕ) + b.2 j + c.2 j + d.2 j)

private theorem root_mem_cyclotomicIntegers (M : ℕ) : exp (2 * Real.pi * I / M) ∈ cyclotomicIntegers2 M :=
  Algebra.subset_adjoin (Set.mem_singleton _)

private theorem root_pow_mem_cyclotomicIntegers (M n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n ∈ cyclotomicIntegers2 M :=
  pow_mem (root_mem_cyclotomicIntegers M) n

private theorem exp_int_mem_cyclotomicIntegers {M : ℕ} (hM : 0 < M) (m : ℤ) :
    exp (2 * Real.pi * I * m / M) ∈ cyclotomicIntegers2 M := by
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
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact root_pow_mem_cyclotomicIntegers M _

private def hadamardOffsetMatrix : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem riemannHadamard_eq_half_sub (k m : Fin 4) : riemannHadamardMatrix k m = 1 / 2 - (hadamardOffsetMatrix k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [riemannHadamardMatrix, hadamardOffsetMatrix]

private theorem hadamard_char_shift_identity {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (hadamardOffsetMatrix k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (hadamardOffsetMatrix k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

theorem riemann_quartic_identity_general {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → ThetaCharacteristic g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ cyclotomicIntegers2 M) ∧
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
      a' α k j = liftCoeffs j - ∑ m, hadamardOffsetMatrix k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = hbStep j - ∑ m, hadamardOffsetMatrix k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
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
    have h := hadamard_char_shift_identity k riemannHadamardMatrix riemannHadamard_eq_half_sub hHReal hMr (fun m => (a m j : ℝ)) (liftCoeffs j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [riemannTransformedChar]
    rw [h, ha']
    push_cast
    ring
  have hShift : ∀ (z : Fin 4 → Fin g → ℂ) β, riemannTransformedArg (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (riemannHadamardMatrix k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (riemannHadamardMatrix k m : ℂ) = 1 / 2 - (hadamardOffsetMatrix k m : ℂ) := fun k m => by
      rw [riemannHadamard_eq_half_sub]
      push_cast
      ring
    have h := hadamard_char_shift_identity k (fun k m => (riemannHadamardMatrix k m : ℂ)) ht hHComplex hMCast2 (fun m => (b m j : ℂ)) (hbStep j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast hsb j)
    simp only [riemannTransformedArg, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · refine mul_mem ?_ (prod_mem fun k _ => root_pow_mem_cyclotomicIntegers M _)
    convert exp_int_mem_cyclotomicIntegers hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j) using 2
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

private theorem regroup_coeffs_cyclotomic {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X] {M : ℕ}
    (l : ι → κ → ℂ) (q : ι → κ → X) (hl : ∀ α β, l α β ∈ cyclotomicIntegers2 M) :
    ∃ L : X → ℂ, (∀ x, L x ∈ cyclotomicIntegers2 M) ∧
      ∀ F : X → ℂ, ∑ α, ∑ β, l α β * F (q α β) = ∑ x, L x * F x := by
  refine ⟨fun x => ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2,
    fun x => sum_mem fun p _ => hl p.1 p.2, fun F => ?_⟩
  calc ∑ α, ∑ β, l α β * F (q α β) = ∑ p : ι × κ, l p.1 p.2 * F (q p.1 p.2) :=
        (Fintype.sum_prod_type' fun α β => l α β * F (q α β)).symm
    _ = ∑ x, ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2 * F (q p.1 p.2) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]

private theorem riemann_quartic_identity_chars {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → ThetaCharacteristic g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → ThetaCharacteristic g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ cyclotomicIntegers2 M) ∧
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
  obtain ⟨q, l, hl, h⟩ := riemann_quartic_identity_general hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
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

theorem wronskian_quadratic_relation {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : ThetaCharacteristic g M}
    (h : evenCharacteristicSum a b c d) :
    ∃ l : ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers2 M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d *
            (weightedThetaSeries2 0 M τ z b * weightedThetaSeries2 {j} M τ z a - weightedThetaSeries2 0 M τ z a * weightedThetaSeries2 {j} M τ z b) =
          ∑ x, l x * weightedThetaSeries2 0 M τ z x.1 * weightedThetaSeries2 0 M τ z x.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.1 *
            weightedThetaSeries2 {j} M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := riemann_quartic_identity_chars hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  obtain ⟨L₁, hL₁, hLFirstSpec⟩ := regroup_coeffs_cyclotomic l (fun α β => (q α β 0, q α β 1, q α β 3, q α β 2)) hl
  obtain ⟨L₂, hL₂, hLSecondSpec⟩ := regroup_coeffs_cyclotomic l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (riemannHadamardMatrix k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [riemannHadamardMatrix, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M → ℂ,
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
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination hLFirstSpec F + hLSecondSpec F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem derivative_duplication_relation {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {e b c d : ThetaCharacteristic g M}
    (h : evenCharacteristicSum e b c d) :
    ∃ l : ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers2 M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ (g + 1) * weightedThetaSeries2 {j} M τ 0 e * weightedThetaSeries2 0 M τ ((2 : ℂ) • z) b *
            weightedThetaSeries2 0 M τ 0 c * weightedThetaSeries2 0 M τ 0 d =
          ∑ x, l x * weightedThetaSeries2 0 M τ z x.1 * weightedThetaSeries2 0 M τ z x.2.1 *
            (weightedThetaSeries2 0 M τ z x.2.2.2 * weightedThetaSeries2 {j} M τ z x.2.2.1 -
              weightedThetaSeries2 0 M τ z x.2.2.1 * weightedThetaSeries2 {j} M τ z x.2.2.2) := by
  obtain ⟨q, l, hl, hR⟩ := riemann_quartic_identity_chars hM h2 ![e, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose hNormHeight2 nn hneg using fun x : ThetaCharacteristic g M => thetaSeries_neg_arg hM x
  have hm : ∀ α β, l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) ∈
      cyclotomicIntegers2 M := fun α β => mul_mem (hl α β)
    (mul_mem (root_pow_mem_cyclotomicIntegers M _) (root_pow_mem_cyclotomicIntegers M _))
  obtain ⟨L₁, hL₁, hLFirstSpec⟩ := regroup_coeffs_cyclotomic _ (fun α β => (q α β 1, hNormHeight2 (q α β 3), q α β 0, hNormHeight2 (q α β 2))) hm
  obtain ⟨L₂, hL₂, hLSecondSpec⟩ := regroup_coeffs_cyclotomic _ (fun α β => (q α β 0, hNormHeight2 (q α β 2), q α β 1, hNormHeight2 (q α β 3))) hm
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, -z, -z] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (riemannHadamardMatrix k m : ℂ) * (![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [riemannHadamardMatrix, Fin.sum_univ_four]
  have h1 := (hR τ hτ ![0, (2 : ℂ) • z, 0, 0] ![z, z, -z, -z] hw).2 0 j
  obtain ⟨F, hF⟩ : ∃ F : ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M → ℂ,
      ∀ x, F x = weightedThetaSeries2 0 M τ z x.1 * weightedThetaSeries2 0 M τ z x.2.1 *
        (weightedThetaSeries2 0 M τ z x.2.2.2 * weightedThetaSeries2 {j} M τ z x.2.2.1 -
          weightedThetaSeries2 0 M τ z x.2.2.1 * weightedThetaSeries2 {j} M τ z x.2.2.2) := ⟨_, fun _ => rfl⟩
  calc _ = 2 * ((2 : ℂ) ^ g * ∏ m, weightedThetaSeries2 ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![e, b, c, d] m)) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 1, hNormHeight2 (q α β 3), q α β 0, hNormHeight2 (q α β 2)) +
          l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 0, hNormHeight2 (q α β 2), q α β 1, hNormHeight2 (q α β 3))) := by
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, riemannHadamardMatrix, hF, hneg]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination hLFirstSpec F + hLSecondSpec F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem theta_fourth_power_duplication {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (c : ThetaCharacteristic g M) :
    ∃ l : ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M → ℂ,
      (∀ x, l x ∈ cyclotomicIntegers2 M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * weightedThetaSeries2 0 M τ z c ^ 4 =
          ∑ x, l x * weightedThetaSeries2 0 M τ ((2 : ℂ) • z) x.1 * weightedThetaSeries2 0 M τ 0 x.2.1 *
            weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := riemann_quartic_identity_chars hM h2 (fun _ => c) fun j =>
    ⟨⟨(c.1 j : ℕ) + c.1 j, by simp only [Fin.sum_univ_four]; ring⟩,
      ⟨(c.2 j : ℕ) + c.2 j, by simp only [Fin.sum_univ_four]; ring⟩⟩
  obtain ⟨L, hL, hLBound⟩ := regroup_coeffs_cyclotomic l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hw : ∀ k, (![(2 : ℂ) • z, 0, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (riemannHadamardMatrix k m : ℂ) * (fun _ => z : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [riemannHadamardMatrix, Fin.sum_univ_four]
    ring
  have h0 := (hR τ hτ (fun _ => z) ![(2 : ℂ) • z, 0, 0, 0] hw).1
  obtain ⟨F, hF⟩ : ∃ F : ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M × ThetaCharacteristic g M → ℂ,
      ∀ x, F x = weightedThetaSeries2 0 M τ ((2 : ℂ) • z) x.1 * weightedThetaSeries2 0 M τ 0 x.2.1 *
        weightedThetaSeries2 0 M τ 0 x.2.2.1 * weightedThetaSeries2 0 M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ i : Fin 4, weightedThetaSeries2 0 M τ ((fun _ => z : Fin 4 → Fin g → ℂ) i)
          ((fun _ => c : Fin 4 → ThetaCharacteristic g M) i) := by
        simp
    _ = ∑ α, ∑ β, l α β * F (q α β 0, q α β 1, q α β 2, q α β 3) := by
        rw [h0]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.prod_univ_four, hF]
    _ = ∑ x, L x * F x := hLBound F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

end ArithmeticCore.AbelianHeights2
