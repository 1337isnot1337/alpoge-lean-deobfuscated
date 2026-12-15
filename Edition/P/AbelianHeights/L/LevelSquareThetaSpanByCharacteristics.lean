/- Reading edition
Proves every level M² theta function lies in the span of rescaled theta functions with
characteristics in (ℤ/M)^g, by averaging translates against characters and using roots of
unity orthogonality.
-/

module
public import P.AbelianHeights.F.FourierExpansionAndThetaSpanning
public import P.AbelianHeights.T.ThetaCharacteristicsAndQuasiperiodicity

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private def finToIntVec {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma intVecToComplex_add (u v : Fin g → ℤ) : intVecToComplex2 (u + v) = intVecToComplex2 u + intVecToComplex2 v := by
  ext j; simp [intVecToComplex2]

private lemma intVecToComplex_sub (u v : Fin g → ℤ) : intVecToComplex2 (u - v) = intVecToComplex2 u - intVecToComplex2 v := by
  ext j; simp [intVecToComplex2]

private lemma intVecToComplex_smul (m : ℤ) (u : Fin g → ℤ) :
    intVecToComplex2 (m • u) = (m : ℂ) • intVecToComplex2 u := by
  ext j; simp [intVecToComplex2]

private lemma intVecToComplex_neg2 (u : Fin g → ℤ) : intVecToComplex2 (-u) = -intVecToComplex2 u := by
  ext j; simp [intVecToComplex2]

private lemma intVecToComplex_zero : intVecToComplex2 (0 : Fin g → ℤ) = 0 := by
  ext j; simp [intVecToComplex2]

private lemma intVecToComplex_dotProduct (u v : Fin g → ℤ) :
    intVecToComplex2 u ⬝ᵥ intVecToComplex2 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [intVecToComplex2, dotProduct]

private lemma characteristicFraction_eq_smul {M : ℕ} (a : Fin g → Fin M) :
    characteristicFraction M a = (M : ℂ)⁻¹ • intVecToComplex2 (finToIntVec a) := by
  ext j; simp [characteristicFraction, intVecToComplex2, finToIntVec, div_eq_inv_mul]

private lemma charFraction_dot_add_lattice {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) :
    characteristicFraction M a ⬝ᵥ intVecToComplex2 (u + (M : ℤ) • m) =
      characteristicFraction M a ⬝ᵥ intVecToComplex2 u + ((finToIntVec a ⬝ᵥ m : ℤ) : ℂ) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [intVecToComplex_add, intVecToComplex_smul, dotProduct_add, dotProduct_smul]
  congr 1
  rw [characteristicFraction_eq_smul, smul_dotProduct, intVecToComplex_dotProduct]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma exp_add_int_mul_two_pi_I (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_roots_of_unity_eq_ite2 {M : ℕ} [NeZero M] (t : ℤ) :
    ∑ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) =
      if (M : ℤ) ∣ t then (M : ℂ) else 0 := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set ζ : ℂ := exp (2 * Real.pi * I * t / M) with hζ
  have hExpEq : ∀ k : Fin M, exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t)) = ζ ^ (k : ℕ) := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hExpEq]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  split_ifs with hdvd
  · obtain ⟨s, hs⟩ := hdvd
    have h1 : ζ = 1 := by
      rw [hζ, show (2 * Real.pi * I * t / M : ℂ) = s * (2 * Real.pi * I) by
        rw [hs, div_eq_iff hM]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I s
    simp [h1]
  · have hZetaNeOne : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (2 * Real.pi * I) * (t : ℂ) = (2 * Real.pi * I) * ((M : ℂ) * n) := by
        rw [div_eq_iff hM] at hn
        rw [hn]
        ring
      exact_mod_cast mul_left_cancel₀ hpi h2
    have hZetaPow : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨t, by field_simp⟩
    rw [geom_sum_eq hZetaNeOne, hZetaPow, sub_self, zero_div]

private lemma sum_characters_eq_ite {M : ℕ} [NeZero M] (t : Fin g → ℤ) :
    ∑ a : Fin g → Fin M, exp (2 * Real.pi * I * (characteristicFraction M a ⬝ᵥ intVecToComplex2 t)) =
      if ∀ j, (M : ℤ) ∣ t j then (M : ℂ) ^ g else 0 := by
  have hExpDot : ∀ a : Fin g → Fin M, exp (2 * Real.pi * I * (characteristicFraction M a ⬝ᵥ intVecToComplex2 t)) =
      ∏ j, exp (2 * Real.pi * I * (((a j : ℕ) : ℂ) / M * t j)) := by
    intro a
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    rfl
  simp_rw [hExpDot]
  rw [← Fintype.prod_sum (fun j (k : Fin M) => exp (2 * Real.pi * I * (((k : ℕ) : ℂ) / M * t j)))]
  simp_rw [sum_roots_of_unity_eq_ite2]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma finToIntVec_dvd_iff_eq_zero {M : ℕ} [NeZero M] (q : Fin g → Fin M) :
    (∀ j, (M : ℤ) ∣ finToIntVec q j) ↔ q = 0 := by
  constructor
  · intro h
    funext j
    have hlt : |finToIntVec q j| < M := by
      rw [abs_of_nonneg (by simp [finToIntVec])]
      simp [finToIntVec]
    have h0 := Int.eq_zero_of_abs_lt_dvd (h j) hlt
    apply Fin.ext
    simp only [finToIntVec] at h0
    simp only [Pi.zero_apply, Fin.val_zero]
    exact_mod_cast h0
  · rintro rfl j
    simp [finToIntVec]

private lemma finToIntVec_modVec {M : ℕ} (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    finToIntVec (residueVector3 M hM u) j = u j % (M : ℤ) := by
  simp only [finToIntVec, residueVector3]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

private lemma sum_periodic_shift_invariant {M : ℕ} [NeZero M] (φ : (Fin g → ℤ) → ℂ)
    (hφ : ∀ u m, φ (u + (M : ℤ) • m) = φ u) (t : Fin g → ℤ) :
    ∑ q : Fin g → Fin M, φ (finToIntVec q + t) = ∑ q : Fin g → Fin M, φ (finToIntVec q) := by
  have hM : 0 < M := NeZero.pos M
  have key : ∀ u, φ u = φ (finToIntVec (residueVector3 M hM u)) := by
    intro u
    have hu : u = finToIntVec (residueVector3 M hM u) + (M : ℤ) • (fun j => u j / (M : ℤ)) := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, finToIntVec_modVec]
      exact (Int.emod_add_mul_ediv (u j) M).symm
    conv_lhs => rw [hu]
    exact hφ _ _
  refine Fintype.sum_bijective (fun q => residueVector3 M hM (finToIntVec q + t)) ?_ _ _
    (fun q => key _)
  refine (Finite.injective_iff_bijective).mp fun q q' h => ?_
  funext j
  have h1 := congrArg (fun r : Fin g → Fin M => finToIntVec r j) h
  simp only [finToIntVec_modVec, Pi.add_apply] at h1
  have h2 : finToIntVec q j % (M : ℤ) = finToIntVec q' j % (M : ℤ) :=
    Int.ModEq.add_right_cancel' (t j) h1
  have hq : ∀ r : Fin g → Fin M, 0 ≤ finToIntVec r j ∧ finToIntVec r j < M := fun r => by
    simp [finToIntVec]
  rw [Int.emod_eq_of_lt (hq q).1 (hq q).2, Int.emod_eq_of_lt (hq q').1 (hq q').2] at h2
  apply Fin.ext
  simp only [finToIntVec] at h2
  exact_mod_cast h2


private def thetaTranslate (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (q p : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (intVecToComplex2 p ⬝ᵥ τ *ᵥ intVecToComplex2 p) + 2 * Real.pi * I * M * (intVecToComplex2 p ⬝ᵥ z)) *
    f (z + (M : ℂ)⁻¹ • (intVecToComplex2 q + τ *ᵥ intVecToComplex2 p))

private lemma thetaTranslate_add_q_period {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} (hf : isThetaFunctionOfLevel (M ^ 2) τ f) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaTranslate M τ f (q + (M : ℤ) • n) p z = thetaTranslate M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold thetaTranslate
  have hz : z + (M : ℂ)⁻¹ • (intVecToComplex2 (q + (M : ℤ) • n) + τ *ᵥ intVecToComplex2 p) =
      (z + (M : ℂ)⁻¹ • (intVecToComplex2 q + τ *ᵥ intVecToComplex2 p)) + intVecToComplex2 n := by
    rw [intVecToComplex_add, intVecToComplex_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).1)]

private lemma thetaTranslate_add_p_period {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {f : (Fin g → ℂ) → ℂ} (hf : isThetaFunctionOfLevel (M ^ 2) τ f) (q p n : Fin g → ℤ)
    (z : Fin g → ℂ) :
    thetaTranslate M τ f q (p + (M : ℤ) • n) z = thetaTranslate M τ f q p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold thetaTranslate
  have hz : z + (M : ℂ)⁻¹ • (intVecToComplex2 q + τ *ᵥ intVecToComplex2 (p + (M : ℤ) • n)) =
      (z + (M : ℂ)⁻¹ • (intVecToComplex2 q + τ *ᵥ intVecToComplex2 p)) + τ *ᵥ intVecToComplex2 n := by
    rw [intVecToComplex_add, intVecToComplex_smul, mulVec_add, mulVec_smul]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    field_simp
    ring
  rw [hz, ((hf.2 n _).2), ← mul_assoc, ← Complex.exp_add]
  congr 1
  rw [← exp_add_int_mul_two_pi_I _ ((M : ℤ) * (n ⬝ᵥ q))]
  congr 1
  have hs := dot_product_mul_vec_comm_of_is_symm hτ (intVecToComplex2 p) (intVecToComplex2 n)
  rw [intVecToComplex_add, intVecToComplex_smul]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, Int.cast_natCast, Int.cast_mul,
    ← intVecToComplex_dotProduct, Nat.cast_pow]
  rw [hs]
  field_simp
  ring

private lemma thetaTranslate_shift_real {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (q p q₀ : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaTranslate M τ f q p (z + (M : ℂ)⁻¹ • intVecToComplex2 q₀) = thetaTranslate M τ f (q + q₀) p z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold thetaTranslate
  have hz : z + (M : ℂ)⁻¹ • intVecToComplex2 q₀ + (M : ℂ)⁻¹ • (intVecToComplex2 q + τ *ᵥ intVecToComplex2 p) =
      z + (M : ℂ)⁻¹ • (intVecToComplex2 (q + q₀) + τ *ᵥ intVecToComplex2 p) := by
    rw [intVecToComplex_add]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz]
  congr 1
  rw [← exp_add_int_mul_two_pi_I _ (-(p ⬝ᵥ q₀))]
  congr 1
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, intVecToComplex_dotProduct, Int.cast_neg]
  field_simp
  ring

private lemma thetaTranslate_shift_tau {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (f : (Fin g → ℂ) → ℂ) (q p n : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaTranslate M τ f q p (z + (M : ℂ)⁻¹ • (τ *ᵥ intVecToComplex2 n)) =
      exp (-(Real.pi * I * (intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n) +
        2 * Real.pi * I * M * (intVecToComplex2 n ⬝ᵥ z))) * thetaTranslate M τ f q (p + n) z := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  unfold thetaTranslate
  have hz : z + (M : ℂ)⁻¹ • (τ *ᵥ intVecToComplex2 n) + (M : ℂ)⁻¹ • (intVecToComplex2 q + τ *ᵥ intVecToComplex2 p) =
      z + (M : ℂ)⁻¹ • (intVecToComplex2 q + τ *ᵥ intVecToComplex2 (p + n)) := by
    rw [intVecToComplex_add, mulVec_add]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hz, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hs := dot_product_mul_vec_comm_of_is_symm hτ (intVecToComplex2 p) (intVecToComplex2 n)
  rw [intVecToComplex_add]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, dotProduct_smul, smul_eq_mul]
  rw [hs]
  field_simp
  ring

private lemma differentiable_thetaTranslate (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (q p : Fin g → ℤ) :
    Differentiable ℂ (thetaTranslate M τ f q p) := by
  have hLinDiff : Differentiable ℂ fun z : Fin g → ℂ => intVecToComplex2 p ⬝ᵥ z := by
    unfold dotProduct; fun_prop
  unfold thetaTranslate
  exact (((hLinDiff.const_mul _).const_add _).cexp).mul (hf.comp (differentiable_id.add_const _))

private def characterPhase3 {M : ℕ} (a : Fin g → Fin M) (q : Fin g → ℤ) : ℂ :=
  exp (-(2 * Real.pi * I * (characteristicFraction M a ⬝ᵥ intVecToComplex2 q)))

private lemma characterPhase_periodic {M : ℕ} [NeZero M] (a : Fin g → Fin M)
    (u m : Fin g → ℤ) : characterPhase3 a (u + (M : ℤ) • m) = characterPhase3 a u := by
  unfold characterPhase3
  rw [charFraction_dot_add_lattice, ← exp_add_int_mul_two_pi_I _ (finToIntVec a ⬝ᵥ m)]
  congr 1
  ring

private lemma characterPhase_sub {M : ℕ} (a : Fin g → Fin M) (u n : Fin g → ℤ) :
    characterPhase3 a (u - n) =
      exp (2 * Real.pi * I * (characteristicFraction M a ⬝ᵥ intVecToComplex2 n)) * characterPhase3 a u := by
  unfold characterPhase3
  rw [← Complex.exp_add, intVecToComplex_sub, dotProduct_sub]
  congr 1
  ring

private def characterWeightedTranslateSum (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a b : Fin g → Fin M) (z : Fin g → ℂ) : ℂ :=
  ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
    characterPhase3 a (finToIntVec q) * characterPhase3 b (-finToIntVec p) *
      thetaTranslate M τ f (finToIntVec q) (finToIntVec p) z

private lemma characterProjection_eq_smul_theta {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {f : (Fin g → ℂ) → ℂ} (hf : isThetaFunctionOfLevel (M ^ 2) τ f) (a b : Fin g → Fin M) :
    ∃ s : ℂ, ∀ z, characterWeightedTranslateSum M τ f a b z = s * thetaSeries M τ ((M : ℂ) • z) (a, b) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  set H : (Fin g → ℂ) → ℂ := fun w => characterWeightedTranslateSum M τ f a b ((M : ℂ)⁻¹ • w) with hH
  have hdiff : Differentiable ℂ H := by
    have hS := fun q p => (differentiable_thetaTranslate M τ hf.1 q p).comp
      (differentiable_id.const_smul ((M : ℂ)⁻¹))
    simp only [hH, characterWeightedTranslateSum]
    refine Differentiable.fun_sum fun q _ => Differentiable.fun_sum fun p _ => ?_
    exact (hS _ _).const_mul _
  have h₁ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + intVecToComplex2 n) =
      exp (2 * Real.pi * I * (characteristicFraction M a ⬝ᵥ intVecToComplex2 n)) * H w := by
    intro n w
    simp only [hH, characterWeightedTranslateSum, smul_add, thetaTranslate_shift_real, Finset.mul_sum]
    have := sum_periodic_shift_invariant (M := M) (fun u => ∑ p : Fin g → Fin M,
      characterPhase3 a (u - n) * characterPhase3 b (-finToIntVec p) *
        thetaTranslate M τ f u (finToIntVec p) ((M : ℂ)⁻¹ • w)) (fun u m => by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [thetaTranslate_add_q_period hf, add_sub_right_comm, characterPhase_periodic]) n
    simp only [add_sub_cancel_right] at this
    rw [this]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [characterPhase_sub]
    ring
  have h₂ : ∀ (n : Fin g → ℤ) (w : Fin g → ℂ), H (w + τ *ᵥ intVecToComplex2 n) =
      exp (-(Real.pi * I * (intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n)) -
        2 * Real.pi * I * (intVecToComplex2 n ⬝ᵥ (w + characteristicFraction M b))) * H w := by
    intro n w
    simp only [hH, characterWeightedTranslateSum, smul_add, thetaTranslate_shift_tau hτ.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := sum_periodic_shift_invariant (M := M) (fun u =>
      characterPhase3 a (finToIntVec q) * characterPhase3 b (-(u - n)) *
        thetaTranslate M τ f (finToIntVec q) u ((M : ℂ)⁻¹ • w)) (fun u m => by
          rw [thetaTranslate_add_p_period hτ.1 hf, add_sub_right_comm, neg_add, ← smul_neg,
            characterPhase_periodic]) n
    simp only [add_sub_cancel_right] at this
    have hExpSplit : exp (-(Real.pi * I * (intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n)) -
        2 * Real.pi * I * (intVecToComplex2 n ⬝ᵥ (w + characteristicFraction M b))) =
        exp (-(Real.pi * I * (intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n) +
          2 * Real.pi * I * M * (intVecToComplex2 n ⬝ᵥ (M : ℂ)⁻¹ • w))) *
        exp (2 * Real.pi * I * (characteristicFraction M b ⬝ᵥ intVecToComplex2 (-n))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [intVecToComplex_neg2, dotProduct_neg, dotProduct_add, dotProduct_smul, dotProduct_comm
        (characteristicFraction M b)]
      simp only [smul_eq_mul]
      field_simp
      ring
    set E := exp (-(Real.pi * I * (intVecToComplex2 n ⬝ᵥ τ *ᵥ intVecToComplex2 n) +
      2 * Real.pi * I * M * (intVecToComplex2 n ⬝ᵥ (M : ℂ)⁻¹ • w))) with hE
    calc _ = E * ∑ p : Fin g → Fin M, characterPhase3 a (finToIntVec q) *
          characterPhase3 b (-finToIntVec p) *
            thetaTranslate M τ f (finToIntVec q) (finToIntVec p + n) ((M : ℂ)⁻¹ • w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = _ := by
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show -(finToIntVec p - n) = -finToIntVec p - -n by abel, characterPhase_sub]
          rw [hExpSplit]
          ring
  obtain ⟨s, hs⟩ := exists_scalar_mul_theta_of_periods theta_functions_spanned_by_basis hτ (characteristicFraction M a)
    (characteristicFraction M b) hdiff h₁ h₂
  refine ⟨s, fun z => ?_⟩
  have hz := hs ((M : ℂ) • z)
  simp only [hH, smul_smul, inv_mul_cancel₀ hM, one_smul] at hz
  rw [hz, theta_series_eq_complex_characteristic]


private lemma sum_characterProjection_eq {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M, characterWeightedTranslateSum M τ f a b z =
      (M : ℂ) ^ g * (M : ℂ) ^ g * f z := by
  have hχ : ∀ q : Fin g → Fin M, ∑ a : Fin g → Fin M, characterPhase3 a (finToIntVec q) =
      if q = 0 then (M : ℂ) ^ g else 0 := by
    intro q
    have h : ∀ a : Fin g → Fin M, characterPhase3 a (finToIntVec q) =
        exp (2 * Real.pi * I * (characteristicFraction M a ⬝ᵥ intVecToComplex2 (-finToIntVec q))) := by
      intro a
      unfold characterPhase3
      rw [intVecToComplex_neg2, dotProduct_neg, mul_neg]
    simp_rw [h, sum_characters_eq_ite]
    simp only [Pi.neg_apply, Int.dvd_neg, finToIntVec_dvd_iff_eq_zero]
  have hψ : ∀ p : Fin g → Fin M, ∑ b : Fin g → Fin M, characterPhase3 b (-finToIntVec p) =
      if p = 0 then (M : ℂ) ^ g else 0 := by
    intro p
    have h : ∀ b : Fin g → Fin M, characterPhase3 b (-finToIntVec p) =
        exp (2 * Real.pi * I * (characteristicFraction M b ⬝ᵥ intVecToComplex2 (finToIntVec p))) := by
      intro b
      unfold characterPhase3
      rw [intVecToComplex_neg2, dotProduct_neg, mul_neg, neg_neg]
    simp_rw [h, sum_characters_eq_ite, finToIntVec_dvd_iff_eq_zero]
  have h0 : thetaTranslate M τ f (finToIntVec (0 : Fin g → Fin M)) (finToIntVec (0 : Fin g → Fin M)) z =
      f z := by
    have hr : finToIntVec (0 : Fin g → Fin M) = 0 := by
      funext j
      simp [finToIntVec]
    simp [thetaTranslate, hr, intVecToComplex_zero]
  calc _ = ∑ a : Fin g → Fin M, ∑ q : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          characterPhase3 a (finToIntVec q) * characterPhase3 b (-finToIntVec p) *
          thetaTranslate M τ f (finToIntVec q) (finToIntVec p) z :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
        ∑ p : Fin g → Fin M,
          characterPhase3 a (finToIntVec q) * characterPhase3 b (-finToIntVec p) *
          thetaTranslate M τ f (finToIntVec q) (finToIntVec p) z := Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ a : Fin g → Fin M, ∑ p : Fin g → Fin M,
        ∑ b : Fin g → Fin M,
          characterPhase3 a (finToIntVec q) * characterPhase3 b (-finToIntVec p) *
          thetaTranslate M τ f (finToIntVec q) (finToIntVec p) z :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Fin g → Fin M, ∑ p : Fin g → Fin M,
        (∑ a : Fin g → Fin M, characterPhase3 a (finToIntVec q)) *
          (∑ b : Fin g → Fin M, characterPhase3 b (-finToIntVec p)) *
            thetaTranslate M τ f (finToIntVec q) (finToIntVec p) z := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        simp only [hχ, hψ]
        rw [Fintype.sum_eq_single 0 fun q hq => by simp [hq]]
        rw [Fintype.sum_eq_single 0 fun p hp => by simp [hp]]
        simp only [↓reduceIte, h0]

theorem mem_span_theta_of_level_sq {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {f : (Fin g → ℂ) → ℂ}
    (hf : isThetaFunctionOfLevel (M ^ 2) τ f) :
    f ∈ Submodule.span ℂ
      (Set.range fun c : ThetaCharacteristic g M => fun z => thetaSeries M τ ((M : ℂ) • z) c) := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  have hMPowNe : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 := mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hM)
  choose s hs using characterProjection_eq_smul_theta hτ hf
  have hf' : f = ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
      (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * s a b) •
        fun z => thetaSeries M τ ((M : ℂ) • z) (a, b) := by
    funext z
    have h := sum_characterProjection_eq (M := M) τ f z
    simp only [hs] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc f z = (((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ((M : ℂ) ^ g * (M : ℂ) ^ g)) * f z := by
          rw [inv_mul_cancel₀ hMPowNe, one_mul]
      _ = ((M : ℂ) ^ g * (M : ℂ) ^ g)⁻¹ * ∑ a : Fin g → Fin M, ∑ b : Fin g → Fin M,
          s a b * thetaSeries M τ ((M : ℂ) • z) (a, b) := by rw [mul_assoc, ← h]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [hf']
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)


end ArithmeticCore.AbelianHeights2
