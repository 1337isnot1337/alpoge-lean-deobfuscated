/- Reading edition
Derives integrality of j at compatible fixed points of prime determinant matrices and
transfers integrality to modular families with cyclotomic expansion coefficients.
-/

module
public import P.Consequences.P.PrimeDeterminantHeckeFactorizationPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma is_integral_of_mem_cyclotomic_integers2 {p : ℕ} [Fact p.Prime] {x : ℂ}
    (hx : x ∈ cyclotomicIntegers p) : IsIntegral ℤ x := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : cyclotomicIntegers p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hx

private lemma is_integral_aeval_cyclotomic {p : ℕ} [Fact p.Prime]
    (P : Polynomial (cyclotomicIntegers p)) {z : ℂ} (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (Polynomial.aeval z P) := by
  have hmem : Polynomial.aeval z P ∈ integralClosure ℤ ℂ := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (is_integral_of_mem_cyclotomic_integers2 (P.coeff i).2)
      (Subalgebra.pow_mem _ hz _)
  exact hmem

theorem is_integral_value_of_integral_j (hS : SymmetricFunctionsPolynomialInJ) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] (F : ι → ℍ → ℂ) (b : ℕ) (β : ι → ℕ → ℂ)
    (hPermInvariant : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι, ∀ i τ, F i (γ • τ) = F (e i) τ)
    (hβ : ∀ i n, β i n ∈ cyclotomicIntegers p) (hFourier2 : ∀ i, HasShiftedQExpansion p b (F i) (β i))
    {τ₀ : ℍ} (hj : IsIntegral ℤ (modularJ τ₀)) (i : ι) : IsIntegral ℤ (F i τ₀) := by
  classical
  set s : Multiset ℂ := Finset.univ.val.map fun i => F i τ₀ with hs
  have he : ∀ k, IsIntegral ℤ (s.esymm k) := by
    intro k
    obtain ⟨P, -, -, hP⟩ := hS (cyclotomicIntegers p) ⊤ ι F p b (fun i n => ⟨β i n, hβ i n⟩)
      (Fact.out : p.Prime).pos hPermInvariant (fun _ _ => Submodule.mem_top) (fun i τ => (hFourier2 i).2 τ) k
    rw [hs, hP τ₀]
    exact is_integral_aeval_cyclotomic P hj
  have hlift : (s.map fun t => Polynomial.X - Polynomial.C t).prod ∈
      Polynomial.lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm]
    refine Subsemiring.sum_mem _ fun j _ => Subsemiring.mul_mem _ (Subsemiring.pow_mem _ ?_ _)
      (Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts _ _))
    · simpa using Polynomial.C_mem_lifts (algebraMap (integralClosure ℤ ℂ) ℂ) (-1)
    · exact Polynomial.C_mem_lifts (algebraMap (integralClosure ℤ ℂ) ℂ) ⟨_, he j⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    (Polynomial.monic_multiset_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C t)
  refine isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2
    ⟨Polynomial.X - Polynomial.C (F i τ₀), Multiset.mem_map.2 ⟨F i τ₀, ?_, rfl⟩, by simp⟩)
  exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩

theorem is_integral_j_of_prime_det_fixed (hT : KroneckerFrickeInputs) {l : ℕ} (hl : l.Prime) {τ₀ : ℍ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (hFixed69 : IsMobiusTransform A τ₀ τ₀) :
    IsIntegral ℤ (modularJ τ₀) := by
  obtain ⟨γ, b, hGammaB⟩ := exists_eq_sl_mul_hecke_matrix hl A hA
  obtain ⟨F, -, hlead, -, hF⟩ := hT.diagonalPolynomial l hl
  have hlPos : 0 < l := hl.pos
  let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (τ₀ : ℂ) + x.2.1) / x.2.2)
  have hPtCoe : ∀ x ∈ heckeRepresentatives l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
    intro x hx
    simp only [heckeRepresentatives, Finset.mem_filter] at hx
    obtain ⟨-, hmul, -⟩ := hx
    have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
    have h2 : 0 < x.2.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
    have hPtImPos : 0 < ((x.1 * (τ₀ : ℂ) + x.2.1) / x.2.2).im := by
      rw [Complex.div_natCast_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
        add_zero, UpperHalfPlane.coe_im]
      have := τ₀.im_pos
      positivity
    simp only [pt, ofComplex_apply_of_im_pos hPtImPos]
  obtain ⟨x, hx, hK⟩ : ∃ x ∈ heckeRepresentatives l,
      heckeMatrix l b = !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
    cases b with
    | none => exact ⟨(l, 0, 1), by simp [heckeRepresentatives]; omega, by simp [heckeMatrix]⟩
    | some k => exact ⟨(1, k.val, l), by simp [heckeRepresentatives]; omega, by simp [heckeMatrix]⟩
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    have hx' := hx
    simp only [heckeRepresentatives, Finset.mem_filter] at hx'
    exact Nat.cast_ne_zero.2 (by omega)
  have hPtJEq : modularJ (pt x) = modularJ τ₀ := by
    rw [hT.jSurjective.2]
    refine ⟨γ, UpperHalfPlane.ext ?_⟩
    have hD : ((algebraMap ℤ ℝ (γ 1 0) : ℂ) * (pt x : ℂ) + (algebraMap ℤ ℝ (γ 1 1) : ℂ)) ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) (pt x)
      simpa [UpperHalfPlane.denom] using this
    rw [coe_specialLinearGroup_apply, div_eq_iff hD, hPtCoe x hx]
    have e := hFixed69.2
    rw [hGammaB, hK] at e
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    field_simp
    linear_combination e
  have h0 : (F.map (Int.castRingHom ℂ)).eval (modularJ τ₀) = 0 := by
    rw [hF τ₀ pt hPtCoe]
    exact Finset.prod_eq_zero hx (sub_eq_zero.2 hPtJEq.symm)
  refine ⟨-F, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hlead, neg_neg]
  · rw [Polynomial.eval₂_neg, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, h0, neg_zero]

end ArithmeticResults
