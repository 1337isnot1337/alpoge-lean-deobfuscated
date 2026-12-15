/- Reading edition
P.M41256 · How are the maps of P.M80776 found for a period matrix that is given in advance?

Let W be symmetric with positive definite imaginary part, of size h with 2h ≤ t. Its matrix j' for
multiplication by i satisfies GeneratedBySmallTrace for t (P.M85154). Λ is a summand of the
lattice L(W) through maps M and Q with Q M = 1, as in P.M27224. Let Ω, of size g, also be
symmetric with positive definite imaginary part, and let N be an invertible complex matrix with
N⁻¹Λ ⊆ L(Ω) and t! N L(Ω) ⊆ Λ. The last theorem (source lines 85–135) gives a computable H that
does not depend on these data. For K = H(t)! there is a family of at most K pairs, each
comprising a complex matrix T i and an integer matrix Φ i, with
  T i (Ω 1) = (W 1) Φ i   and   Σ (Φ i)ᵀ J (Φ i) = K² J.
P.M80776 proves the same relation for an Ω that it constructs. Here Ω is given.

1. Two homomorphisms (lines 90–109). Let j belong to Ω. The maps N⁻¹ Q and t! M N take one lattice
   into the other, so in lattice bases they have integer matrices A in Hom(j', j) and
   B in Hom(j, j') (P.M61202). From Q M = 1 we get A B = t! · 1 and g ≤ h, so j and j' both
   have size at most t.
2. Short homomorphisms (lines 103–109). End(j') has trace duality with factor
   factorialPowerFactorial(t²) by step 1 of P.M29564. With E = E' = −J of sizes 2g and 2h,
   P.M61202 gives at most t² elements a i of Hom(j, j') without a common kernel. Put
   s = Σ (a i)* (a i). Its trace is at most squaredProductBound t (lines 111–115).
3. Positivity (lines 38–55). (jᵀE) s = Σ (a i)ᵀ (j'ᵀE') (a i) is a sum of semidefinite terms. A
   real vector x ≠ 0 is not killed by every a i, so one term is positive at x. Thus (jᵀE) s is
   positive definite.
4. The square (lines 110–115). P.M15167 with P = jᵀE and h = s gives integer polynomials q l with
   Σ q l(s) s q l(s) = L² · 1, where L = H₀(squaredProductBound t)! and H₀ is the function of
   P.M15167. There are at most L of them.
5. The sum of pullbacks (lines 58–73). From sᵀE = E s we get q(s)ᵀE = E q(s). Hence
   Σ (a i q(s))ᵀ E' (a i q(s)) = E q(s) s q(s). Summed over the q l this is L² E.
6. The common factor (lines 120–135). Let H(t) = H₀(squaredProductBound t) + t². Then L divides K.
   Take Φ = (K/L) a i q l(s) for all pairs of i and l. The sum becomes K² E, where E = −J and
   E' = −J, so the signs cancel. There are at most L · (t²)! ≤ K pairs. Since Φ is in Hom(j, j'),
   it comes from a complex matrix T (lines 16–36), by the argument in step 4 of P.M80776.

P.M92148 uses this, under the hypothesis EffectiveEightfoldThetaHeight, to bound the theta
heights of every such Ω when Λ is the period lattice of an abelian variety as in P.M29564.
-/

import P.Periods.I.IntegralIntertwinersAndTraceBounds
import P.Periods.T.TraceDualityAndPolarizationTransfer
import P.Periods.I.IntegralMatrixPolynomialSquareIdentity
import P.AdditionalResults.C.ComputableScaledIdempotentFactorization

namespace PeriodLatticeRealization

open Matrix Independence4 Polynomial

open private IsComplexStructure.cancel_period_mul_intCast IsComplexStructure.exists_int_matrix_intertwining IsPrincipalPolarization.hasTraceDuality_transfer from P.Periods.T.TraceDualityAndPolarizationTransfer

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem IsComplexStructure.exists_period_map_of_intertwiner {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ} (p : IsComplexStructure P j)
    (p' : IsComplexStructure P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ integralIntertwiners j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, map_ofReal_mul5, map_ofReal_mul5, map_ofReal_mul5,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.real_matrix_eq_of_mul_eq (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← ofReal_map_intCast_matrix, Matrix.mul_assoc, ← map_ofReal_mul5, ha, map_ofReal_mul5, ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem IsPrincipalPolarization.posDef_of_trivial_common_kernel (hE : IsPrincipalPolarization j E) (hPolarization : IsPrincipalPolarization j' E') {r : ℕ} {a : Fin r → Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ integralIntertwiners j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.polarized_adjoint_pairing_identity (ha i), Matrix.mul_assoc _ _ ((a i).map _),
      ← map_intCast_mul5]
    rfl
  rw [e]
  have hPosSemidef (i) := hPolarization.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ => hPosSemidef i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (hPosSemidef i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using hPolarization.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem IsPrincipalPolarization.sum_polynomial_pullback_forms (hE : IsPrincipalPolarization j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r → Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hE.detIsUnit]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc, mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

def squaredProductBound (t : ℕ) : ℕ := t * t * (factorialPowerFactorial (t * t) * t.factorial * approximationBound (t * t)) ^ 2 + t

theorem computable_auxiliary_coordinate_bound : Computable squaredProductBound := by
  have := computable_coordinate_bound
  have : Computable factorialPowerFactorial := by
    unfold factorialPowerFactorial
    fun_prop
  unfold squaredProductBound
  fun_prop

theorem effective_polarized_period_comparison : EffectivePeriodComparison := by
  obtain ⟨H, hH, hHProp⟩ := exists_bounded_matrix_square_identity
  have := computable_auxiliary_coordinate_bound
  refine ⟨fun t => H (squaredProductBound t) + t * t, by fun_prop, ?_⟩
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, hMQ, hQ, hM⟩ p' span ⟨hPolar, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := exists_polarized_complex_structure hPolar
  obtain ⟨j'', p'', hPr⟩ := exists_polarized_complex_structure hW
  obtain rfl : j' = j'' := p'.real_matrix_eq_of_mul_eq (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [hMQ] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, hAEq⟩ := IsComplexStructure.exists_int_matrix_intertwining p' p (T := N⁻¹ * Q) fun m => mem_periodLattice_iff5.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (mem_periodLattice_iff5.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, hBEq⟩ := IsComplexStructure.exists_int_matrix_intertwining p p' (T := M * (t.factorial • N)) fun m => mem_periodLattice_iff5.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (mem_periodLattice_iff5.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.exists_bounded_witness hPr (IsPrincipalPolarization.hasTraceDuality_transfer hPr card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') hAEq hBEq (IsComplexStructure.cancel_period_mul_intCast p (by
      have c : (t.factorial • (1 : Matrix (symplecticIndex g) (symplecticIndex g) ℤ)).map ((↑) : ℤ → ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [map_intCast_mul5, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc, Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, hMQ, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := hHProp _ _ _ (squaredProductBound t) (card.trans le_add_self) pr.positive
    (pr.posDef_of_trivial_common_kernel hPr ha free) (by
      rw [trace_sum, squaredProductBound]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ endomorphismRing j := mem_self_intertwiners_iff_centralizer.1
    (sum_mem fun i _ => mul_mem_integralIntertwiners (pr.mem_of_adjoint_relation hPr (ha i)) (ha i))
  have pull := pr.sum_polynomial_pullback_forms hPr.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (squaredProductBound t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x => p.exists_period_map_of_intertwiner p' (a := Φ x) (nsmul_mem (mul_mem_integralIntertwiners (ha _)
    (mem_self_intertwiners_iff_centralizer.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull, ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end PeriodLatticeRealization
