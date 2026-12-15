/- Reading edition
Combines bounds on pole orders, complex modular values and theta invariance to control the
j-invariant under the Cartan normalizer hypothesis.
-/

module
public import P.Arithmetic.A.AveragedThetaValueStatements
public import P.Arithmetic.P.PrimeOrderAndRamificationIndex

@[expose] public section

noncomputable section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

namespace CartanJHeightAlternative

variable {F : Type} [Field F] [NumberField F]

theorem exists_extension_to_algebraic_closure {K : Type} [Field K] (σ : K →+* ℂ) :
    ∃ ι : AlgebraicClosure K →+* ℂ, ∀ a, ι (algebraMap K _ a) = σ a := by
  let _ := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    fun a ↦ (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes a⟩

theorem map_discriminant_relation (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
  have h := congrArg φ W.c_relation
  simpa [map_ofNat] using h

theorem map_c4_cube_ne_c6_sq (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 := by
  intro h
  have h1 := map_discriminant_relation W φ
  rw [h, sub_self, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact hΔ ((map_eq_zero φ).1 h1)

theorem map_jInv_eq_c4_c6_ratio (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    φ (jInv2 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  rw [← map_discriminant_relation, jInv2, map_div₀, map_pow, mul_div_mul_left _ _ (by norm_num : (1728 : ℂ) ≠ 0)]

theorem map_j_mul_discriminant_eq_e4_cube (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) (τ : ℍ)
    (μ : ℂ) (hM : IsScaledEisensteinPair (φ W.c₄) (φ W.c₆) τ μ) :
    φ (jInv2 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, hc6⟩ := hM
  have hD : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := map_discriminant_relation W φ
    rw [h4, hc6, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at *
    linear_combination h1 / 1728
  have hDiscNe : φ W.Δ ≠ 0 := (map_ne_zero φ).2 hΔ
  have hd : ModularForm.discriminant τ ≠ 0 := by
    intro h; rw [h, mul_zero] at hD; exact hDiscNe hD
  rw [jInv2, map_div₀, map_pow, hD, h4]
  field_simp

theorem order_prime_le_finrank (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hWitness : w.valuation F (p : F) < 1) : projectiveVanishingOrder w (p : F) ≤ finrank ℚ F := by
  rw [ArithmeticCore.IntegralPointXBound.Ramification2.prime_order_eq_ramification_index F w p hp hWitness]
  have := ArithmeticCore.IntegralPointXBound.Ramification2.PrimeOrderRamificationIndex.lies_over_of_prime_valuation_lt_one w hp hWitness
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F)
  rw [NumberField.RingOfIntegers.rank] at hsum
  have hle : w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ ≤ finrank ℚ F := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) ↦
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨w.asIdeal, w.isPrime, inferInstance⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)))
  have hf : 0 < w.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ ℤ
  have : w.asIdeal.ramificationIdx ℤ ≤ finrank ℚ F := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  exact_mod_cast this

theorem finite_place_le_one_of_valuation_le_one {x : F} (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (v : FinitePlace F) : v x ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)).2 (h _)

theorem no_j_pole_above_prime (hLocalBound41 : JPoleOrderBoundAbovePrime) (W : WeierstrassCurve F) {p : ℕ}
    (w : HeightOneSpectrum (𝓞 F)) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (hTwentyLe5 : 20 ≤ p)
    (hd : 2 * finrank ℚ F + 1 < p) (hN : HasCartanNormalizerImage W p)
    (hj : 1 < w.valuation F (jInv2 W)) (hWitness : w.valuation F (p : F) ≠ 1) : False := by
  have hle : w.valuation F (p : F) ≤ 1 := by
    simpa using w.valuation_le_one (K := F) (p : 𝓞 F)
  have hlt := lt_of_le_of_ne hle hWitness
  have h1 := hLocalBound41 F W p w hΔ hp hTwentyLe5 hd hN hlt
  have h2 := order_prime_le_finrank w hp hlt
  have h3 : projectiveVanishingOrder w (jInv2 W) ≤ -1 := by
    have h0 : w.valuation F (jInv2 W) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hj)
    have h4 := (WithZero.log_lt_log one_ne_zero h0).2 hj
    rw [WithZero.log_one] at h4
    unfold projectiveVanishingOrder
    omega
  have hp2 : (20 : ℤ) ≤ p := by exact_mod_cast hTwentyLe5
  have hd' : 2 * (finrank ℚ F : ℤ) + 1 < p := by exact_mod_cast hd
  have hP : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hP]

theorem ht_le_of_finite_and_infinite_bounds {x : F} {M : ℝ} (hfin : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (hinf : ∀ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ M) : ht x ≤ M := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hf : ∑ᶠ v : FinitePlace F, log⁺ (v x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ (posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg _ _)]; exact finite_place_le_one_of_valuation_le_one hfin v)
  have hi : ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * M := by
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [posLog_eq_log_max_one (apply_nonneg _ _), ← InfinitePlace.norm_embedding_eq]
    exact hinf _
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * M = finrank ℚ F * M := by
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]
    push_cast
    rfl
  unfold ht
  rw [NumberField.logHeight₁_eq, hf, add_zero, div_le_iff₀ hd, mul_comm]
  exact hi.trans hsum.le

private def twoPow4 (m : ℕ) : ℕ := 2 ^ m

private theorem two_pow_sixteen_le_two_pow (m : ℕ) (h : 16 ≤ m) : (2 : ℕ) ^ 16 ≤ twoPow4 m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem two_pow_sixteen_le_huge_prime_threshold : (2 : ℕ) ^ 16 ≤ hugePrimeThreshold := two_pow_sixteen_le_two_pow (2 ^ 160) (by norm_num)

theorem eight_le_log_of_huge_threshold {p : ℕ} (hp : hugePrimeThreshold ≤ p) : 8 ≤ log p := by
  have hpLarge : (2 : ℝ) ^ 16 ≤ p := by
    exact_mod_cast two_pow_sixteen_le_huge_prime_threshold.trans hp
  have h := Real.log_le_log (by positivity) hpLarge
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem twenty_le_of_huge_threshold {p : ℕ} (hp : hugePrimeThreshold ≤ p) : 20 ≤ p := by
  have := two_pow_sixteen_le_huge_prime_threshold
  omega

theorem seven_mul_pow_twenty_add_le_pow_twenty_one {L : ℝ} (hL : 8 ≤ L) : 7 * L ^ 20 + 100 ≤ L ^ 21 := by
  have h1 : (100 : ℝ) ≤ L ^ 20 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 20)
  have h2 : 8 * L ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : L ^ 21 = L * L ^ 20 := by ring
  linarith

theorem representation_neg_one_mul_self {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) :
    ρ (-1) * ρ (-1) = 1 := by
  rw [← map_mul]; simp

theorem tensor_action_mul_const2 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    tensorAction ρ g (fun y ↦ φ y * c) x = tensorAction ρ g φ x * c := by
  simp only [tensorAction, Finset.sum_mul, mul_assoc]

theorem tensor_neg_one_fixes_theta {p n s k : ℕ} [Fact p.Prime] (hMod : ThetaEtaTransformationAndExpansion) {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hTwentyLe5 : 20 ≤ p) (hT : admissibleParams p n s k)
    (hS : IsTernaryThetaKernel n κ) (hW : IsWeilRepresentation ρ) (τ : ℍ) :
    tensorAction ρ (-1) (thetaComponent κ τ) = thetaComponent κ τ := by
  have hk : Even k := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  funext x
  have h := (hMod p n s k κ ρ hTwentyLe5 hT hS hW).1 (-1) τ x
  have hη : ModularForm.eta τ ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)
  have hl : ((fun τ ↦ twistedForm κ s τ x) ∣[(k : ℤ)] (-1 : SL(2, ℤ))) τ = twistedForm κ s τ x := by
    have hd : denom (SpecialLinearGroup.toGL (-1 : SL(2, ℤ))) (τ : ℂ) = -1 := by
      simp [denom, SpecialLinearGroup.toGL]
    have hz : (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, hk.neg_one_pow, inv_one]
    rw [ModularForm.SL_slash_apply, hd, ModularGroup.SL_neg_smul, one_smul, hz, mul_one]
  have hm : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; simp
  rw [hl, hm] at h
  have h' := tensor_action_mul_const2 ρ (-1) (thetaComponent κ τ) (ModularForm.eta τ ^ s) x
  have h'' : thetaComponent κ τ x * ModularForm.eta τ ^ s =
      tensorAction ρ (-1) (thetaComponent κ τ) x * ModularForm.eta τ ^ s := by
    rw [← h']; exact h
  exact (mul_right_cancel₀ hη h'').symm

end CartanJHeightAlternative

open CartanJHeightAlternative in
theorem cartan_j_height_alternative : CartanJHeightAlternative := by
  intro hMainLemma hLocalBound41 hCx hMod hEtaAux F _ _ W p n s k _ κ ρ hΔ hPhiAux hd hN hT hS hW
  have hTwentyLe5 := twenty_le_of_huge_threshold hPhiAux
  have hp : p.Prime := Fact.out
  by_cases hNonintegral : ∃ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv2 W)
  · obtain ⟨w, hw⟩ := hNonintegral
    by_cases hWitness : w.valuation F (p : F) = 1
    · right
      obtain ⟨ι, -⟩ := exists_extension_to_algebraic_closure (Classical.arbitrary (InfinitePlace F)).embedding
      obtain ⟨τ, μ, hτ, hM, -, -⟩ := hMod (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆))
        (map_c4_cube_ne_c6_sq W hΔ (ι.comp (algebraMap F _)))
      exact ⟨ι, τ, μ, hτ, hM, fun J hIndexJ ↦ hMainLemma p n s k κ ρ J F (ι.comp (algebraMap F _)) (jInv2 W) τ w
        hPhiAux hT hS hW hIndexJ (map_j_mul_discriminant_eq_e4_cube W hΔ (ι.comp (algebraMap F _)) τ μ hM) hw hWitness⟩
    · exact (no_j_pole_above_prime hLocalBound41 W w hΔ hp hTwentyLe5 hd hN hw hWitness).elim
  · push Not at hNonintegral
    by_cases hArchBound12 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv2 W)‖) ≤ 7 * log p ^ 20 + 100
    · exact Or.inl ((ht_le_of_finite_and_infinite_bounds hNonintegral hArchBound12).trans (seven_mul_pow_twenty_add_le_pow_twenty_one (eight_le_log_of_huge_threshold hPhiAux)))
    · right
      push Not at hArchBound12
      obtain ⟨σ, hσ⟩ := hArchBound12
      obtain ⟨ι, hι⟩ := exists_extension_to_algebraic_closure σ
      obtain ⟨τ, μ, hτ, hM, -, hImBound⟩ := hMod (σ W.c₄) (σ W.c₆) (map_c4_cube_ne_c6_sq W hΔ σ)
      rw [← map_jInv_eq_c4_c6_ratio] at hImBound
      have hImLower : log p ^ 20 ≤ τ.im := by linarith
      refine ⟨ι, τ, μ, hτ, by rw [hι, hι]; exact hM, fun J hIndexJ ↦ ?_⟩
      exact hCx p n κ ρ J τ hPhiAux hT.1 hS hW (representation_neg_one_mul_self ρ) (tensor_neg_one_fixes_theta hEtaAux hTwentyLe5 hT hS hW τ)
        hIndexJ hτ hImLower

end ArithmeticCore.ExtendedVars.HasNormalizerImage
