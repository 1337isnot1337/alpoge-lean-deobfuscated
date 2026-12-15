/- Reading edition
Shows that at a CM point fixed by a determinant-l matrix, Fricke function values at a
prime above l satisfy a Frobenius-type congruence in one of two directions.
-/

module
public import P.Consequences.P.PrimeDeterminantHeckeFactorizationPart2
public import P.Consequences.S.ScaledFrickeValueIntegralityPart2
public import P.Consequences.K.KroneckerPolynomialCoefficientIntegrality
public import P.Consequences.C.CongruenceFromProductCoefficientsPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix MvPolynomial
open scoped MatrixGroups

private def integralMvPolynomials (σ : Type) : Subring (MvPolynomial σ ℂ) where
  carrier := {P | ∀ m, P.coeff m ∈ integralClosure ℤ ℂ}
  mul_mem' {P Q} hP hQ m := by
    classical
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hP _) (hQ _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  add_mem' {P Q} hP hQ m := by
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
    exact Subalgebra.add_mem _ (hP m) (hQ m)
  zero_mem' m := by
    rw [show (0 : MvPolynomial σ ℂ).coeff m = 0 by simp]
    exact Subalgebra.zero_mem _
  neg_mem' {P} hP m := by
    rw [coeff_neg]
    exact Subalgebra.neg_mem _ (hP m)

private theorem C_mem_integralMvPolynomials {σ : Type} {c : ℂ} (hc : IsIntegral ℤ c) :
    C c ∈ integralMvPolynomials σ := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

private theorem X_mem_integralMvPolynomials {σ : Type} (i : σ) :
    (X i : MvPolynomial σ ℂ) ∈ integralMvPolynomials σ := fun m => by
  classical
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

private theorem bind_mem_integralMvPolynomials {σ τ : Type} {f : σ → MvPolynomial τ ℂ}
    (hf : ∀ i, f i ∈ integralMvPolynomials τ) {P : MvPolynomial σ ℂ} (hP : P ∈ integralMvPolynomials σ) :
    bind₁ f P ∈ integralMvPolynomials τ := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [bind₁_monomial]
  exact Subring.mul_mem _ (C_mem_integralMvPolynomials (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hf i) _)

private theorem heckeMatrix_lower_left (l : ℕ) (b : Option (Fin l)) : heckeMatrix l b 1 0 = 0 := by
  cases b <;> simp [heckeMatrix]

private theorem heckeAction_coe {l : ℕ} (hl : 0 < l) (b : Option (Fin l)) (τ : ℍ) :
    ((heckeAction l b τ : ℍ) : ℂ) =
      (((heckeMatrix l b 0 0 : ℤ) : ℂ) * τ + ((heckeMatrix l b 0 1 : ℤ) : ℂ)) /
        ((heckeMatrix l b 1 1 : ℤ) : ℂ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases b with
  | none =>
    have hImPos11 : 0 < ((l : ℂ) * τ).im := by simpa using mul_pos hl' τ.im_pos
    simp only [heckeAction, heckeMatrix]
    rw [ofComplex_apply_of_im_pos hImPos11]
    simp
  | some k =>
    have hImPos11 : 0 < (((τ : ℂ) + k.val) / l).im := by simpa using div_pos τ.im_pos hl'
    simp only [heckeAction, heckeMatrix]
    rw [ofComplex_apply_of_im_pos hImPos11]
    simp

private theorem smul_heckeAction_eq_of_fixed {l : ℕ} (hl : 0 < l) {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {γ : SL(2, ℤ)} {b : Option (Fin l)} (hScaleLe13 : A = γ.1 * heckeMatrix l b) (hFixed69 : IsMobiusTransform A τ₀ τ₀) :
    γ • heckeAction l b τ₀ = τ₀ := by
  set w := heckeAction l b τ₀
  have hden : ((γ.1 1 0 : ℤ) : ℂ) * (w : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h
    have hImPos11 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, coe_im, Complex.zero_im] at hImPos11
    have hEntryOneZero : γ.1 1 0 = 0 := by
      have := mul_eq_zero.1 hImPos11
      rcases this with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 w.im_pos.ne'
    rw [hEntryOneZero] at h
    have hEntryOneOne : γ.1 1 1 = 0 := by simpa using h
    have hDet := γ.2
    rw [Matrix.det_fin_two, hEntryOneZero, hEntryOneOne] at hDet
    simp at hDet
  have hd : ((heckeMatrix l b 1 1 : ℤ) : ℂ) ≠ 0 := by
    cases b <;> simp [heckeMatrix, hl.ne']
  obtain ⟨_, hc⟩ := hFixed69
  have e : ∀ i j, A i j = ∑ k, γ.1 i k * heckeMatrix l b k j := fun i j => by
    rw [hScaleLe13, Matrix.mul_apply]
  simp only [Fin.sum_univ_two] at e
  rw [e 0 0, e 0 1, e 1 0, e 1 1, heckeMatrix_lower_left] at hc
  push_cast at hc
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, heckeAction_coe hl]
  field_simp
  linear_combination hc

theorem fricke_values_frobenius_congruence (hT : KroneckerFrickeInputs) {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (hlGe : 5 ≤ l) (hlSmall : l ≠ p)
    (w' : HeightOneSpectrum (𝓞 M)) (hlMemIdeal : ((l : 𝓞 M)) ∈ w'.asIdeal) (τ₀ : ℍ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (hFixed69 : IsMobiusTransform A τ₀ τ₀)
    (k : Fin 3) (Ξ : (Fin 2 → ZMod p) → M)
    (hXiEq5 : ∀ v, v ≠ 0 → ιM (Ξ v) = frickeScale k p * frickeFunction k p v τ₀) :
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) - Ξ v ^ l) < 1) ∨
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) ^ l -
      Ξ ((l : ZMod p) • v)) < 1) := by
  obtain ⟨γ, b, hScaleLe13⟩ := exists_eq_sl_mul_hecke_matrix hl A hA
  have hj : IsIntegral ℤ (modularJ τ₀) := is_integral_j_of_prime_det_fixed hT hl hA hFixed69
  have hFixed : γ • heckeAction l b τ₀ = τ₀ := smul_heckeAction_eq_of_fixed hl.pos hScaleLe13 hFixed69
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hG
  have hlNe : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hlSmall ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have hDetNe : G.det ≠ 0 := by
    have : G.det = (l : ZMod p) := by
      rw [hG, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
        ← RingHom.map_det, hA]
      simp
    rw [this]
    exact hlNe
  have hMulVecNe : ∀ v, v ≠ 0 → G.mulVec v ≠ 0 := fun v hWitness h => hWitness (eq_zero_of_mulVec_eq_zero hDetNe h)
  have hlv : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (l : ZMod p) • v ≠ 0 := fun v hWitness => smul_ne_zero hlNe hWitness
  set W : (Fin 2 → ZMod p) → ℂ := fun v => (frickeScale k p : ℂ) * frickeFunction k p v τ₀ with hW
  have hWIntegral3 : ∀ v, v ≠ 0 → IsIntegral ℤ (W v) := fun v hWitness =>
    scaled_fricke_integral_of_j_integral hT k p hj hWitness
  have hXiIntegral2 : ∀ v, v ≠ 0 → IsIntegral ℤ (Ξ v) := fun v hWitness => by
    have : IsIntegral ℤ (ιM (Ξ v)) := by rw [hXiEq5 v hWitness]; exact hWIntegral3 v hWitness
    exact (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 this
  let O : (Fin 2 → ZMod p) → 𝓞 M := fun v => if hWitness : v = 0 then 0 else ⟨Ξ v, hXiIntegral2 v hWitness⟩
  have hO : ∀ v, v ≠ 0 → algebraMap (𝓞 M) M (O v) = Ξ v := fun v hWitness => by simp [O, hWitness]; rfl
  let φ : 𝓞 M →+* ℂ := ιM.comp (algebraMap (𝓞 M) M)
  have hφ : ∀ v, v ≠ 0 → φ (O v) = W v := fun v hWitness => by
    simp only [φ, RingHom.comp_apply]
    rw [hO v hWitness, hXiEq5 v hWitness]
  set s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0 with hs
  have hmem : ∀ a ∈ s, a ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have key := congr_or_pow_congr_of_product_coeffs hl w' hlMemIdeal s (fun a => O (G.mulVec a)) O
    (fun a => O ((l : ZMod p) • a)) ?_
  · have hValLtOne : ∀ r : 𝓞 M, r ∈ w'.asIdeal → w'.valuation M (algebraMap (𝓞 M) M r) < 1 := fun r hr =>
      (w'.valuation_lt_one_iff_mem r).2 hr
    have hMemS : ∀ v, v ≠ 0 → v ∈ s := fun v hWitness => Finset.mem_filter.2 ⟨Finset.mem_univ _, hWitness⟩
    rcases key with h | h
    · left
      intro v hWitness
      have := hValLtOne _ (h v (hMemS v hWitness))
      rwa [map_sub, map_pow, hO _ (hMulVecNe v hWitness), hO v hWitness] at this
    · right
      intro v hWitness
      have := hValLtOne _ (h v (hMemS v hWitness))
      rwa [map_sub, map_pow, hO _ (hMulVecNe v hWitness), hO _ (hlv v hWitness)] at this
  · intro m
    have hNotDvd : ¬ l ∣ 6 * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with h6 | hp
      · have : l ≤ 6 := Nat.le_of_dvd (by norm_num) h6
        interval_cases l
        · omega
        · norm_num at hl
      · exact hlSmall ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 hp)
    let f : Option (Fin 2 → ZMod p) → MvPolynomial (Fin 2 → ZMod p) ℂ :=
      fun o => o.elim (∑ a ∈ s, X a * C (W (G.mulVec a))) X
    have hf : ∀ o, f o ∈ integralMvPolynomials _ := by
      rintro (_ | a)
      · exact Subring.sum_mem _ fun a ha => Subring.mul_mem _ (X_mem_integralMvPolynomials a)
          (C_mem_integralMvPolynomials (hWIntegral3 _ (hMulVecNe a (hmem a ha))))
      · exact X_mem_integralMvPolynomials a
    have hCoeffIntegral : IsIntegral ℤ ((bind₁ f (kroneckerPolynomial k p l τ₀)).coeff m / l) := by
      have hlNe8 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
      have hD' : kroneckerPolynomial k p l τ₀ = C (l : ℂ) * (C (l : ℂ)⁻¹ * kroneckerPolynomial k p l τ₀) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlNe8, C_1, one_mul]
      have hScaledMem : C (l : ℂ)⁻¹ * kroneckerPolynomial k p l τ₀ ∈ integralMvPolynomials _ := fun m' => by
        rw [coeff_C_mul, inv_mul_eq_div]
        exact kronecker_coeff_div_is_integral hT k p l hl hNotDvd hj m'
      rw [hD', map_mul, bind₁_C_right, coeff_C_mul, mul_div_cancel_left₀ _ hlNe8]
      exact bind_mem_integralMvPolynomials hf hScaledMem m
    have hBindEq : bind₁ f (kroneckerPolynomial k p l τ₀) = 0 - (f none - ∑ a ∈ s, X a * C (W a ^ l)) *
        (f none ^ l - ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a))) := by
      rw [kroneckerPolynomial]
      simp only [map_sub, map_mul, map_prod, map_sum, map_pow, bind₁_X_right, bind₁_C_right]
      have hGFactor2 : G = γ.1.map ((↑) : ℤ → ZMod p) * (heckeMatrix l b).map ((↑) : ℤ → ZMod p) := by
        rw [hG, hScaleLe13]
        exact Matrix.map_mul (f := Int.castRingHom (ZMod p))
      rw [Finset.prod_eq_zero (Finset.mem_univ b) ?_]
      · simp only [f, Option.elim, W, C_mul, hs]
      · rw [sub_eq_zero]
        simp only [f, Option.elim]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← C_mul]
        congr 2
        have := hT.frickeInvariant k p γ ((heckeMatrix l b).map ((↑) : ℤ → ZMod p) *ᵥ a) (heckeAction l b τ₀)
        rw [hFixed, Matrix.mulVec_mulVec, ← hGFactor2] at this
        change (frickeScale k p : ℂ) * frickeFunction k p (G *ᵥ a) τ₀ = _
        rw [this]
    change ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m ∈ w'.asIdeal
    have hsub : MvPolynomial.map φ ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) *
        ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l - ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))) =
        -(bind₁ f (kroneckerPolynomial k p l τ₀)) := by
      rw [hBindEq]
      simp only [map_mul, map_sub, map_sum, map_pow, map_X, map_C, zero_sub, neg_neg]
      have e2 : ∑ x ∈ s, X x * C (φ (O (G *ᵥ x))) = f none := by
        change _ = ∑ a ∈ s, X a * C (W (G *ᵥ a))
        exact Finset.sum_congr rfl fun a ha => by rw [hφ _ (hMulVecNe a (hmem a ha))]
      have e1 : ∑ x ∈ s, X x * (C (φ (O (G *ᵥ x))) - C (φ (O x)) ^ l) =
          f none - ∑ x ∈ s, X x * C (W x) ^ l := by
        rw [← e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => by rw [hφ a (hmem a ha), mul_sub]
      have hSumEq : ∑ x ∈ s, X x ^ l * C (φ (O ((l : ZMod p) • x))) =
          ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a)) :=
        Finset.sum_congr rfl fun a ha => by rw [hφ _ (hlv a (hmem a ha))]
      rw [e1, e2, hSumEq]
    set c := ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m with hc
    have hφc : φ c = -(bind₁ f (kroneckerPolynomial k p l τ₀)).coeff m := by
      rw [hc, ← MvPolynomial.coeff_map, hsub, coeff_neg]
    have hlNe8 : (l : M) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hint : IsIntegral ℤ (algebraMap (𝓞 M) M c / l) := by
      rw [← isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective]
      have : ιM.toIntAlgHom (algebraMap (𝓞 M) M c / l) =
          -((bind₁ f (kroneckerPolynomial k p l τ₀)).coeff m / l) := by
        rw [RingHom.toIntAlgHom_apply, map_div₀, map_natCast, ← neg_div]
        rw [← hφc]
        rfl
      rw [this]
      exact hCoeffIntegral.neg
    let d : 𝓞 M := ⟨algebraMap (𝓞 M) M c / l, hint⟩
    have hd : algebraMap (𝓞 M) M d = algebraMap (𝓞 M) M c / l := rfl
    have hCEq : c = (l : 𝓞 M) * d := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 M) M c = algebraMap (𝓞 M) M ((l : 𝓞 M) * d)
      rw [map_mul, map_natCast, hd]
      field_simp
    rw [hCEq]
    exact Ideal.mul_mem_right _ _ hlMemIdeal

end ArithmeticResults
