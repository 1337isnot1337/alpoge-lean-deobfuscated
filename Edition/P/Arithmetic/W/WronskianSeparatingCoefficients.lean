/- Reading edition
Differentiates pairings of iterated derivatives and uses their alternating boundary values
to construct coefficients separating nonzero vectors algebraic over the constant field.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial Differential Matrix

namespace WronskianToSeparatingCoefficients

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

def pair2 {n : ℕ} (φ c : Fin n → K) (j m : ℕ) : K := ∑ i, D^[j] (φ i) * D^[m] (c i)

theorem derivation_pair {n : ℕ} (φ c : Fin n → K) (j m : ℕ) :
    D (pair2 D φ c j m) = pair2 D φ c (j + 1) m + pair2 D φ c j (m + 1) := by
  simp only [pair2, map_sum, Derivation.leibniz, smul_eq_mul, Function.iterate_succ_apply',
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pair_eq_signed_antidiagonal {n : ℕ} (φ c : Fin (n + 1) → K) (h0 : ∀ j < n, pair2 D φ c j 0 = 0)
    (h1 : pair2 D φ c n 0 = 1) :
    ∀ m j, j + m ≤ n → pair2 D φ c j m = if j + m = n then (-1) ^ m else 0 := by
  intro m
  induction m with
  | zero =>
    intro j hj
    rcases hj.lt_or_eq with h | h
    · simp only [add_zero] at h ⊢
      rw [h0 j h]
      simp [h.ne]
    · simp only [add_zero] at h
      subst h
      simp [h1]
  | succ m ih =>
    intro j hj
    have e := derivation_pair D φ c j m
    have hJMNe : ¬ j + m = n := by omega
    rw [ih j (by omega), ih (j + 1) (by omega)] at e
    simp only [hJMNe, ↓reduceIte, map_zero] at e
    split_ifs at e ⊢ with h h' h' <;> first | omega | skip
    · rw [pow_succ]; linear_combination (-1 : K) * e
    · linear_combination (-1 : K) * e

end WronskianToSeparatingCoefficients

open WronskianToSeparatingCoefficients in
theorem separating_coeffs_of_wronskian : WronskianToSeparatingCoefficients := by
  intro hW K _ _ D k n φ hk hφ
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun j i : Fin (n + 1) => D^[j] (φ i)
  have hMDetNe : M.det ≠ 0 := by
    refine (hW K D (n + 1) φ).1 fun c hc hs => ?_
    have := Fintype.linearIndependent_iff.1 hφ (fun i => ⟨c i, (hk _).1 (hc i)⟩) (by exact hs)
    funext i
    simpa using congrArg Subtype.val (this i)
  set c : Fin (n + 1) → K := M⁻¹ *ᵥ Pi.single (Fin.last n) 1 with hc
  have hMulVecSingle : M *ᵥ c = Pi.single (Fin.last n) 1 := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hMDetNe),
      Matrix.one_mulVec]
  have hPairZero3 : ∀ j (hj : j ≤ n),
      pair2 D φ c j 0 = (Pi.single (Fin.last n) (1 : K) : Fin (n + 1) → K) ⟨j, by omega⟩ := by
    intro j hj
    rw [← hMulVecSingle]
    simp [pair2, Matrix.mulVec, dotProduct, M]
  have h0 : ∀ j < n, pair2 D φ c j 0 = 0 := fun j hj => by
    rw [hPairZero3 j hj.le]
    simp [Fin.ext_iff, hj.ne]
  have h1 : pair2 D φ c n 0 = 1 := by
    rw [hPairZero3 n le_rfl]
    simp [Pi.single_apply, Fin.ext_iff]
  have hP := pair_eq_signed_antidiagonal D φ c h0 h1
  refine ⟨c, fun j hj => ?_, ?_, ?_⟩
  · simpa [pair2, mul_comm] using h0 j hj
  · simpa [pair2, mul_comm] using h1.trans_ne one_ne_zero
  intro Ω _ _ γ hγ halg hsum
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i m : Fin (n + 1) => D^[n - m] (c i)
  have hProdEntry : ∀ j m : Fin (n + 1), (M * C) j m = pair2 D φ c j (n - m) := fun j m => by
    simp [Matrix.mul_apply, M, C, pair2]
  have hLowerTri : (M * C).IsLowerTriangular := by
    intro j m h
    have h' : j < m := h
    rw [hProdEntry, hP _ _ (by omega)]
    simp only [show ¬ (j : ℕ) + (n - m) = n by omega, ↓reduceIte]
  have hCDetNe : C.det ≠ 0 := by
    have h2 : (M * C).det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular _ hLowerTri]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      rw [hProdEntry, hP _ _ (by omega)]
      simp only [show (j : ℕ) + (n - j) = n by omega, ↓reduceIte]
      exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    rw [Matrix.det_mul] at h2
    exact right_ne_zero_of_mul h2
  set L : IntermediateField K Ω := IntermediateField.adjoin K (Set.range γ)
  have hint : ∀ i, IsIntegral K (γ i) := fun i => ((halg i).tower_top K).isIntegral
  have : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  have hDerivEq : ∀ x : K, x′ = D x := fun _ => rfl
  let g : Fin (n + 1) → L := fun i => ⟨γ i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hAlgMapG : ∀ i, algebraMap L Ω (g i) = γ i := fun _ => rfl
  have hg' : ∀ i, (g i)′ = 0 := by
    intro i
    set p := minpoly k (γ i)
    set q : K[X] := p.map (algebraMap k K) with hq
    have hAevalCompat : ∀ r : k[X],
        algebraMap L Ω (aeval (g i) (r.map (algebraMap k K))) = aeval (γ i) r := by
      intro r
      rw [← Polynomial.aeval_algebraMap_apply, hAlgMapG, Polynomial.aeval_map_algebraMap]
    have hAevalZero : aeval (g i) q = 0 := by
      apply (algebraMap L Ω).injective
      rw [hq, hAevalCompat, minpoly.aeval, map_zero]
    have hMapCoeffsZero : mapCoeffs q = 0 := by
      ext j
      rw [coeff_mapCoeffs, hq, Polynomial.coeff_map, hDerivEq, coeff_zero]
      exact (hk _).2 (SetLike.coe_mem _)
    have hsep : p.Separable := (minpoly.irreducible (halg i).isIntegral).separable
    have hDerivNeZero : aeval (g i) (derivative q) ≠ 0 := by
      intro h0
      have := congrArg (algebraMap L Ω) h0
      rw [hq, Polynomial.derivative_map, hAevalCompat, map_zero] at this
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval k (γ i)) this
    have e := deriv_aeval_eq (g i) q
    rw [hAevalZero, hMapCoeffsZero, map_zero, map_zero, zero_add] at e
    exact (mul_eq_zero.1 e.symm).resolve_left hDerivNeZero
  have hWronskSum : ∀ m : ℕ, ∑ i, algebraMap K L (D^[m] (c i)) * g i = 0 := by
    intro m
    induction m with
    | zero =>
      apply (algebraMap L Ω).injective
      simpa [map_sum, ← IsScalarTower.algebraMap_apply, hAlgMapG] using hsum
    | succ m ih =>
      have e := congrArg (fun x : L => x′) ih
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, hg', mul_zero, zero_add, map_zero,
        deriv_algebraMap, hDerivEq] at e
      rw [← e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.iterate_succ_apply', mul_comm]
  have hVecMulZero : g ᵥ* C.map (algebraMap K L) = 0 := by
    funext m
    simpa [Matrix.vecMul, dotProduct, C, mul_comm] using hWronskSum (n - m)
  have hMapDetNe : (C.map (algebraMap K L)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 hCDetNe
  have hg0 : g ≠ 0 := by
    intro h
    apply hγ
    funext i
    rw [← hAlgMapG, h, Pi.zero_apply, map_zero, Pi.zero_apply]
  exact hMapDetNe (Matrix.exists_vecMul_eq_zero_iff.1 ⟨g, hg0, hVecMulZero⟩)

end ArithmeticCore.Deduction2.RationalValues2

end
