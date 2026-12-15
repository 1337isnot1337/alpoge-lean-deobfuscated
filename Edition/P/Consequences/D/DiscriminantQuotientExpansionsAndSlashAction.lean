/- Reading edition
Derives cyclotomic coefficient bounds for discriminant quotient expansions and proves
their modular transformation law by checking the generators S and T.
-/

module
public import P.Consequences.D.DiscriminantRatiosAndThetaNonvanishing
public import P.Consequences.T.TaylorCoefficientsOfEulerProducts

@[expose] public section

namespace ArithmeticResults

open StatementData UpperHalfPlane Matrix CongruenceSubgroup Filter Topology Metric
open scoped MatrixGroups ModularForm
open EulerProductTaylorTheory


private lemma EulerProductTaylorTheory.HasTaylorCoeffsIn.congr {R : Subring ℂ} {f g : ℂ → ℂ} (h : HasTaylorCoeffsIn R f)
    (hfg : ∀ x, f x = g x) : HasTaylorCoeffsIn R g := by
  have : f = g := funext hfg
  exact this ▸ h

private noncomputable abbrev rootOfUnity (p : ℕ) [Fact p.Prime] : ℂ :=
  (ZMod.stdAddChar (1 : ZMod p) : ℂ)

private lemma zeta_mem_cyclotomic_subring (p : ℕ) [Fact p.Prime] : rootOfUnity p ∈ cyclotomicIntegers p :=
  Subring.subset_closure (Set.mem_singleton _)

private lemma norm_zeta_eq_one (p : ℕ) [Fact p.Prime] : ‖rootOfUnity p‖ = 1 := by
  rw [rootOfUnity, ZMod.stdAddChar_apply]
  simp

private lemma zeta_pow_prime_eq_one (p : ℕ) [Fact p.Prime] : rootOfUnity p ^ p = 1 := by
  rw [rootOfUnity, stdAddChar_one_eq_exp, ← Complex.exp_nat_mul]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private noncomputable def shearEulerProduct (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (x : ℂ) : ℂ :=
  if a 0 = 0 then
    ((p : ℂ) ^ 12)⁻¹ * (eulerProduct2 (x ^ p) ^ (24 * p) * (eulerProduct2 (x ^ (p * p)) ^ 24)⁻¹)
  else rootOfUnity p ^ ((a 1 / a 0).val * (p - 1)) * x ^ (p * p - 1) *
    eulerProduct2 (x ^ p) ^ (24 * p) *
      (eulerProduct2 (rootOfUnity p ^ (a 1 / a 0).val * x) ^ 24)⁻¹

private lemma scaled_shear_product_integral_series (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    HasTaylorCoeffsIn (cyclotomicIntegers p) (fun x => (p : ℂ) ^ 12 * shearEulerProduct p a x) := by
  set R := cyclotomicIntegers p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hP := euler_product_pow_taylor_and_nonzero R hp1
  have hP2 := euler_product_pow_taylor_and_nonzero R (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)
  have hPPowMem : ((p : ℂ) ^ 12) ∈ R := Subring.pow_mem _ (natCast_mem R p) _
  by_cases ha : a 0 = 0
  · have hinv := (hP2.1.pow 24).inv_of_nonvanishing_of_zero_eq_one (fun x hx => pow_ne_zero _ (hP2.2.1 x hx))
      (by simp [hP2.2.2])
    refine ((hP.1.pow (24 * p)).mul hinv).congr fun x => ?_
    simp only [shearEulerProduct, ite_eq_left ha]
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  · set ζ := rootOfUnity p
    set b := (a 1 / a 0).val
    have hζ : ζ ^ b ∈ R := Subring.pow_mem _ (zeta_mem_cyclotomic_subring p) _
    have hζ1 : ‖ζ ^ b‖ = 1 := by rw [norm_pow, norm_zeta_eq_one, one_pow]
    have hQ := euler_product_twist_taylor_and_nonzero hζ hζ1
    have hinv := (hQ.1.pow 24).inv_of_nonvanishing_of_zero_eq_one (fun x hx => pow_ne_zero _ (hQ.2.1 x hx))
      (show eulerProduct2 (ζ ^ b * 0) ^ 24 = 1 by rw [hQ.2.2, one_pow])
    have hc : (p : ℂ) ^ 12 * ζ ^ (b * (p - 1)) ∈ R :=
      Subring.mul_mem _ hPPowMem (Subring.pow_mem _ (zeta_mem_cyclotomic_subring p) _)
    refine ((((has_taylor_coeffs_in_const hc).mul (has_taylor_coeffs_in_monomial R (p * p - 1))).mul
      (hP.1.pow (24 * p))).mul hinv).congr fun x => ?_
    simp only [shearEulerProduct, ite_eq_right ha]
    ring

private lemma exists_shear_product_expansion (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : ℕ → ℂ, (∀ x : ℂ, ‖x‖ < 1 → HasSum (fun m => c m * x ^ m) (shearEulerProduct p a x)) ∧
      (∀ m, (p : ℂ) ^ 12 * c m ∈ cyclotomicIntegers p) ∧
      c 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0 := by
  have hp0 : ((p : ℂ) ^ 12) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := scaled_shear_product_integral_series p a
  refine ⟨fun m => ((p : ℂ) ^ 12)⁻¹ * taylorCoeffAtZero (fun x => (p : ℂ) ^ 12 * shearEulerProduct p a x) m,
    fun x hx => ?_, fun m => ?_, ?_⟩
  · have := (h.has_sum_taylor_series hx).mul_left ((p : ℂ) ^ 12)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at this
    simpa only [mul_assoc] using this
  · rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]; exact h.2 m
  · simp only [taylorCoeffAtZero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, shearEulerProduct]
    split_ifs with ha
    · simp [(euler_product_pow_taylor_and_nonzero ⊥ (by omega : 1 ≤ p)).2.2,
        (euler_product_pow_taylor_and_nonzero ⊥ (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ p * p)).2.2]
    · have : 4 ≤ p * p := by nlinarith
      have : p * p - 1 ≠ 0 := by omega
      simp [zero_pow this]

private lemma q_param_one_eq_prime_pow (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 (τ : ℂ) = Function.Periodic.qParam p (τ : ℂ) ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma q_param_prime_smul (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Function.Periodic.qParam 1 ((positivePrime p • τ : ℍ) : ℂ) =
      Function.Periodic.qParam p (τ : ℂ) ^ (p * p) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, positivePrime]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma q_param_shift_div_prime (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℕ) :
    Function.Periodic.qParam 1 ((positivePrimeInv p • ((b : ℝ) +ᵥ τ) : ℍ) : ℂ) =
      rootOfUnity p ^ b * Function.Periodic.qParam p (τ : ℂ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, rootOfUnity, stdAddChar_one_eq_exp]
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, positivePrimeInv]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  field_simp

private lemma shear_eq_euler_product (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) :
    ModularForm.discriminant τ ^ (p - 1) * discriminantRatio2 τ a =
      shearEulerProduct p a (Function.Periodic.qParam p (τ : ℂ)) := by
  set x := Function.Periodic.qParam p (τ : ℂ) with hx
  have hx0 : x ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hxn : ‖x‖ < 1 := Function.Periodic.norm_qParam_lt_one
    (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hΔ := discriminant_eq_q_mul_euler_pow τ
  rw [q_param_one_eq_prime_pow p τ] at hΔ
  have hEulerPowP := (euler_product_pow_taylor_and_nonzero ⊥ (by omega : 1 ≤ p)).2.1 x hxn
  unfold discriminantRatio2 shearEulerProduct
  split_ifs with ha
  · have hDiscrScaled := discriminant_eq_q_mul_euler_pow (positivePrime p • τ)
    rw [q_param_prime_smul p τ] at hDiscrScaled
    have hEulerPowPSq := (euler_product_pow_taylor_and_nonzero ⊥ (by nlinarith : 1 ≤ p * p)).2.1 x hxn
    rw [hΔ, hDiscrScaled, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul x p p, pow_mul (eulerProduct2 (x ^ p)) 24 p, ← pow_mul x p p]
    have hy : (x ^ p) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx0)
    field_simp
  · set b := (a 1 / a 0).val
    have hDiscrShifted := discriminant_eq_q_mul_euler_pow (positivePrimeInv p • ((b : ℝ) +ᵥ τ))
    rw [q_param_shift_div_prime p τ b] at hDiscrShifted
    have hζ1 : ‖rootOfUnity p ^ b‖ = 1 := by rw [norm_pow, norm_zeta_eq_one, one_pow]
    have hTwistedEuler := (euler_product_twist_taylor_and_nonzero (R := ⊤) (Subring.mem_top _) hζ1).2.1 x hxn
    have hZetaPowNeZero : rootOfUnity p ^ b ≠ 0 := by
      intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
    rw [hΔ, hDiscrShifted, ← hx, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hp1, mul_pow,
      pow_mul (eulerProduct2 (x ^ p)) 24 p]
    have hw : rootOfUnity p ^ b * rootOfUnity p ^ (b * (p - 1)) = 1 := by
      have hb : b + b * (p - 1) = p * b := by zify [hp1]; ring
      rw [← pow_add, hb, pow_mul, zeta_pow_prime_eq_one, one_pow]
    have hX : x * x ^ (p * p - 1) = (x ^ p) ^ p := by
      rw [← pow_succ', ← pow_mul, Nat.sub_add_cancel (by nlinarith)]
    rw [← hX]
    field_simp
    rw [hw]

private lemma discriminant_transform_of_cross_mul (M : SL(2, ℤ)) {w z : ℍ}
    (h : (w : ℂ) * ((M 1 0 : ℂ) * z + M 1 1) = (M 0 0 : ℂ) * z + M 0 1) :
    ModularForm.discriminant w = ((M 1 0 : ℂ) * z + M 1 1) ^ 12 * ModularForm.discriminant z := by
  have hd : ((M 1 0 : ℂ) * z + M 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (M : GL (Fin 2) ℝ) z
    simpa [UpperHalfPlane.denom] using this
  have hw : w = M • z := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, eq_div_iff (by simpa using hd)]
    simpa using h
  have hinv : (⇑CuspForm.discriminant ∣[(12 : ℤ)] M) = ⇑CuspForm.discriminant :=
    SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨M, rfl⟩
  have hz := congr_fun hinv z
  rw [ModularForm.SL_slash_apply] at hz
  simp only [CuspForm.coe_discriminant] at hz
  rw [hw]
  have hd' : UpperHalfPlane.denom (M : GL (Fin 2) ℝ) z = (M 1 0 : ℂ) * z + M 1 1 := by
    simp [UpperHalfPlane.denom]
  rw [hd', _root_.zpow_neg, zpow_ofNat] at hz
  rw [← hz]
  field_simp

private lemma discriminant_eq_of_int_translation {w z : ℍ} (t : ℤ) (h : (w : ℂ) = z + t) :
    ModularForm.discriminant w = ModularForm.discriminant z := by
  have := discriminant_transform_of_cross_mul (⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ))
    (w := w) (z := z) (by simp [h])
  simpa using this

private lemma coe_prime_smul (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    ((positivePrime p • τ : ℍ) : ℂ) = p * τ := by
  rw [UpperHalfPlane.coe_pos_real_smul]
  simp [positivePrime, Complex.real_smul]

private lemma coe_shift_div_prime (p : ℕ) [Fact p.Prime] (τ : ℍ) (b : ℝ) :
    ((positivePrimeInv p • (b +ᵥ τ) : ℍ) : ℂ) = (b + τ) / p := by
  rw [UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd]
  simp [positivePrimeInv, Complex.real_smul, div_eq_inv_mul]
  ring

private noncomputable def scaledDiscriminantRatio2 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) : ℍ → ℂ :=
  fun τ => ModularForm.discriminant τ ^ (p - 1) * discriminantRatio2 τ a

private lemma shear_slash_T (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    scaledDiscriminantRatio2 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.T =
      scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1) := by
  have hWitness : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T).1 =
      ![a 0, a 0 + a 1] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_T]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  funext τ
  rw [ModularForm.SL_slash_apply, hWitness]
  have hd : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [hd, _root_.one_zpow, mul_one, UpperHalfPlane.modular_T_smul]
  have h1 : ModularForm.discriminant ((1 : ℝ) +ᵥ τ) = ModularForm.discriminant τ :=
    discriminant_eq_of_int_translation 1 (by simp [UpperHalfPlane.coe_vadd]; ring)
  by_cases ha : a 0 = 0
  · simp only [scaledDiscriminantRatio2, discriminantRatio2, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_true]
    rw [discriminant_eq_of_int_translation (w := positivePrime p • ((1 : ℝ) +ᵥ τ)) (z := positivePrime p • τ) p
      (by simp only [coe_prime_smul, UpperHalfPlane.coe_vadd]; push_cast; ring)]
  · simp only [scaledDiscriminantRatio2, discriminantRatio2, h1, Matrix.cons_val_zero, Matrix.cons_val_one, ha, ite_false]
    set b := (a 1 / a 0).val
    set b' := ((a 0 + a 1) / a 0).val
    have hb : ((b + 1 : ℕ) : ZMod p) = (b' : ZMod p) := by
      simp only [b, b', ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hdvd : (p : ℤ) ∣ ((b + 1 : ℕ) : ℤ) - (b' : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at hb ⊢
      rw [hb, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    rw [discriminant_eq_of_int_translation (w := positivePrimeInv p • ((b : ℝ) +ᵥ ((1 : ℝ) +ᵥ τ)))
      (z := positivePrimeInv p • ((b' : ℝ) +ᵥ τ)) t (by
        simp only [coe_shift_div_prime, UpperHalfPlane.coe_vadd]
        have ht' : ((b : ℂ) + 1) - b' = p * t := by exact_mod_cast ht
        field_simp
        push_cast
        linear_combination ht')]

private lemma cancel_discriminant_slash_factors {p : ℕ} {τ D X Y : ℂ} (hτ : τ ≠ 0) (hY : Y ≠ 0)
    (hX : X = τ ^ 12 * Y) :
    (τ ^ 12 * D) ^ (p - 1) * (τ ^ 12 * D / X) * τ ^ (-((12 * (p - 1) : ℕ) : ℤ)) =
      D ^ (p - 1) * (D / Y) := by
  subst hX
  rw [_root_.zpow_neg, zpow_natCast, mul_pow, pow_mul]
  field_simp

private lemma shear_slash_S (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (ha0 : a ≠ 0) :
    scaledDiscriminantRatio2 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] ModularGroup.S =
      scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1) := by
  have hWitness : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S).1 =
      ![a 1, -a 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ModularGroup.coe_S]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  funext τ
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [ModularForm.SL_slash_apply, hWitness]
  have hd : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) τ = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  have hs : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp [inv_neg]
  have hDiscrS : ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 *
      ModularForm.discriminant τ := by
    have := discriminant_transform_of_cross_mul ModularGroup.S (w := ModularGroup.S • τ) (z := τ)
      (by rw [hs]; simp [ModularGroup.coe_S]; field_simp)
    simpa [ModularGroup.coe_S] using this
  rw [hd]
  simp only [scaledDiscriminantRatio2, discriminantRatio2, hDiscrS, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ha : a 0 = 0
  · have hAOneNeZero : a 1 ≠ 0 := by
      intro h; apply ha0; ext i; fin_cases i <;> simp [ha, h]
    simp only [ha, hAOneNeZero, ite_true, ite_false, neg_zero, zero_div, ZMod.val_zero, Nat.cast_zero]
    refine cancel_discriminant_slash_factors hτ (ModularForm.discriminant_ne_zero _) ?_
    set z := positivePrimeInv p • ((0 : ℝ) +ᵥ τ)
    have hz : (z : ℂ) = τ / p := by rw [coe_shift_div_prime]; simp
    have := discriminant_transform_of_cross_mul ModularGroup.S (w := positivePrime p • ModularGroup.S • τ) (z := z)
      (by rw [coe_prime_smul, hs, hz]; simp [ModularGroup.coe_S]; field_simp)
    simp only [ModularGroup.coe_S] at this
    rw [this]
    simp [hz]
    field_simp
  · simp only [ha, ite_false]
    by_cases hAOneNeZero : a 1 = 0
    · simp only [hAOneNeZero, ite_true, zero_div, ZMod.val_zero, Nat.cast_zero]
      refine cancel_discriminant_slash_factors hτ (mul_ne_zero (pow_ne_zero _ hp)
        (ModularForm.discriminant_ne_zero _)) ?_
      have := discriminant_transform_of_cross_mul ModularGroup.S
        (w := positivePrimeInv p • ((0 : ℝ) +ᵥ ModularGroup.S • τ)) (z := positivePrime p • τ)
        (by
          rw [coe_shift_div_prime, coe_prime_smul, hs]; simp [ModularGroup.coe_S]
          field_simp)
      simp only [ModularGroup.coe_S] at this
      rw [this]
      rw [coe_prime_smul]
      simp
      ring
    · simp only [hAOneNeZero, ite_false]
      set b := (a 1 / a 0).val
      set b' := (-a 0 / a 1).val
      have hb : ((b * b' + 1 : ℕ) : ZMod p) = 0 := by
        simp only [b, b', Nat.cast_add, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
          Nat.cast_one]
        field_simp
        ring
      obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hb
      have hM : ((b : ℤ) * -(b' : ℤ)) - (-(t : ℤ)) * p = 1 := by
        have : ((b * b' + 1 : ℕ) : ℤ) = p * t := by exact_mod_cast ht
        push_cast at this
        linarith
      let M : SL(2, ℤ) := ⟨!![(b : ℤ), -(t : ℤ); (p : ℤ), -(b' : ℤ)], by
        simp [Matrix.det_fin_two]; linarith⟩
      refine cancel_discriminant_slash_factors hτ (ModularForm.discriminant_ne_zero _) ?_
      have hz : ((positivePrimeInv p • ((b' : ℝ) +ᵥ τ) : ℍ) : ℂ) = (b' + τ) / p := by
        rw [coe_shift_div_prime]; push_cast; ring
      have ht' : (b : ℂ) * b' + 1 = p * t := by exact_mod_cast ht
      have := discriminant_transform_of_cross_mul M (w := positivePrimeInv p • ((b : ℝ) +ᵥ ModularGroup.S • τ))
        (z := positivePrimeInv p • ((b' : ℝ) +ᵥ τ))
        (by
          rw [coe_shift_div_prime, hs, hz]
          simp [M]
          field_simp
          linear_combination (-(τ : ℂ)) * ht')
      rw [this]
      simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_natCast, hz, Int.cast_neg, mul_eq_mul_right_iff, M]
      left
      field_simp
      ring

private lemma sl_val_mul {p : ℕ} (g h : SL(2, ZMod p)) : (g * h).1 = g.1 * h.1 := rfl

private lemma sl_val_one {p : ℕ} : (1 : SL(2, ZMod p)).1 = 1 := rfl

private lemma vec_mul_reduction_ne_zero (p : ℕ) [Fact p.Prime] {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (γ : SL(2, ℤ)) : a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 ≠ 0 := by
  intro h
  apply ha
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  have : a = (a ᵥ* g.1) ᵥ* (g⁻¹).1 := by
    rw [Matrix.vecMul_vecMul, ← sl_val_mul, mul_inv_cancel, sl_val_one, Matrix.vecMul_one]
  rw [this, h, Matrix.zero_vecMul]

private def shearEquivarianceSubgroup (p : ℕ) [Fact p.Prime] : Subgroup SL(2, ℤ) where
  carrier := {γ | ∀ a : Fin 2 → ZMod p, a ≠ 0 →
    scaledDiscriminantRatio2 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
      scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)}
  one_mem' := fun a _ => by simp
  mul_mem' := by
    intro γ δ hγ hδ a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [SlashAction.slash_mul, hγ a ha, hδ _ (vec_mul_reduction_ne_zero p ha γ), map_mul,
      sl_val_mul, Matrix.vecMul_vecMul]
  inv_mem' := by
    intro γ hγ a ha
    simp only [Set.mem_ofPred_eq] at *
    set a' := a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ⁻¹).1
    have ha' : a' ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1 = a := by
      rw [Matrix.vecMul_vecMul, ← sl_val_mul, ← map_mul, inv_mul_cancel, map_one, sl_val_one,
        Matrix.vecMul_one]
    have h := hγ a' (vec_mul_reduction_ne_zero p ha _)
    rw [ha'] at h
    rw [← h, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

private lemma shear_equivariance_subgroup_eq_top (p : ℕ) [Fact p.Prime] : shearEquivarianceSubgroup p = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro γ (rfl | rfl)
  · exact fun a ha => shear_slash_S p a ha
  · exact fun a _ => shear_slash_T p a

theorem shear_modularity_of_series_data : RatioFormsOfSlashFamily := by
  intro hModFormExists p _ hPBound
  have hShearExpansion := fun a => exists_shear_product_expansion p a
  choose c hSumNonneg24 hIntegral23 hc0 using hShearExpansion
  have hShearTransform : ∀ (a : Fin 2 → ZMod p) (γ : SL(2, ℤ)), a ≠ 0 →
      scaledDiscriminantRatio2 p a ∣[((12 * (p - 1) : ℕ) : ℤ)] γ =
        scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) :=
    fun a γ ha => (shear_equivariance_subgroup_eq_top p ▸ Subgroup.mem_top γ : γ ∈ shearEquivarianceSubgroup p) a ha
  have hExistsModularForm : ∀ a : Fin 2 → ZMod p, ∃ g : ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      a ≠ 0 → ⇑g = scaledDiscriminantRatio2 p a ∧ qExpansion p g = PowerSeries.mk (c a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    have hsum : ∀ (γ : SL(2, ℤ)) (τ : ℍ), HasSum (fun m =>
        c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) m *
          Function.Periodic.qParam (p : ℕ) τ ^ m)
        (scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) := by
      intro γ τ
      rw [scaledDiscriminantRatio2, shear_eq_euler_product]
      exact hSumNonneg24 _ _ (Function.Periodic.norm_qParam_lt_one
        (by exact_mod_cast (Fact.out : p.Prime).pos) (by simpa using τ.im_pos))
    have hShearSlash : ∀ γ δ : SL(2, ℤ),
        scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) ∣[
          ((12 * (p - 1) : ℕ) : ℤ)] δ =
        scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (γ * δ)).1) := by
      intro γ δ
      rw [hShearTransform _ _ (vec_mul_reduction_ne_zero p ha γ), map_mul, sl_val_mul, Matrix.vecMul_vecMul]
    have hShearGamma : ∀ γ ∈ CongruenceSubgroup.Gamma p,
        scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) =
        scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) 1).1) := by
      intro γ hγ
      have h1 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 :=
        CongruenceSubgroup.Gamma_mem'.mp hγ
      rw [h1, map_one]
    obtain ⟨g, hg1, hg2⟩ := hModFormExists p ((12 * (p - 1) : ℕ) : ℤ)
      (fun γ => scaledDiscriminantRatio2 p (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (fun γ => c (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1))
      (Fact.out : p.Prime).one_lt.le hsum hShearSlash hShearGamma
    refine ⟨g, fun _ => ⟨by simpa [sl_val_one] using hg1, ?_⟩⟩
    have := (hg2 1).2
    simpa [sl_val_one] using this
  choose e he using hExistsModularForm
  refine ⟨e, fun a τ ha => ?_, fun a γ ha => ?_, fun a i ha => ?_, fun a ha => ?_⟩
  · rw [(he a ha).1]; rfl
  · rw [(he a ha).1, (he _ (vec_mul_reduction_ne_zero p ha γ)).1]
    exact hShearTransform a γ ha
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact hIntegral23 a i
  · rw [(he a ha).2, PowerSeries.coeff_mk]
    exact hc0 a

end ArithmeticResults
