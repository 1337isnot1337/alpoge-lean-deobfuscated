/- Reading edition
Combines degree estimates for monomials and coefficient bounds for differences to bound
all seven arithmetic relation polynomials by degree 6r⁴ and coefficient magnitude 3.
-/

import P.Arithmetic.H.HeightBoundEliminationSetup

section

noncomputable section

namespace ArithBounds

open MvPolynomial
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex ex_bounds)

def PolynomialBounds3 {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop :=
  f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

section Auxiliary

variable {σ : Type} {f g : MvPolynomial σ ℤ} {m n n' : ℕ}

def IsBoundedMonomial (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f ∈ MonoidHom.mrange (monomialOneHom ℤ σ) ∧ f.totalDegree ≤ n

theorem isBoundedMonomial_X (x : σ) : IsBoundedMonomial (X x : MvPolynomial σ ℤ) 1 :=
  ⟨⟨Multiplicative.ofAdd (Finsupp.single x 1), rfl⟩, (totalDegree_X x).le⟩

theorem IsBoundedMonomial.mono (hf : IsBoundedMonomial f n) (h : n ≤ n') :
    IsBoundedMonomial f n' :=
  ⟨hf.1, hf.2.trans h⟩

theorem IsBoundedMonomial.mul (hf : IsBoundedMonomial f m) (hg : IsBoundedMonomial g n) :
    IsBoundedMonomial (f * g) (m + n) :=
  ⟨mul_mem hf.1 hg.1, (totalDegree_mul f g).trans (add_le_add hf.2 hg.2)⟩

theorem IsBoundedMonomial.pow (hf : IsBoundedMonomial f n) (e : ℕ) :
    IsBoundedMonomial (f ^ e) (e * n) :=
  ⟨pow_mem hf.1 e, (totalDegree_pow f e).trans (Nat.mul_le_mul_left e hf.2)⟩

theorem IsBoundedMonomial.abelianProd {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, IsBoundedMonomial (F i) n) : IsBoundedMonomial (∏ i ∈ t, F i) (t.card * n) :=
  ⟨prod_mem fun i hi ↦ (h i hi).1, (totalDegree_finsetProd t F).trans <|
    (Finset.sum_le_card_nsmul t _ n fun i hi ↦ (h i hi).2).trans_eq (smul_eq_mul _ _)⟩

private theorem IsBoundedMonomial.polynomialBounds_of_le (hf : IsBoundedMonomial f n) (h : n ≤ n') :
    PolynomialBounds3 f n' 1 := by
  classical
  obtain ⟨⟨s, rfl⟩, hdeg⟩ := hf
  refine ⟨hdeg.trans h, fun a ↦ ?_⟩
  change |(monomial s.toAdd 1 : MvPolynomial σ ℤ).coeff a| ≤ 1
  rw [coeff_monomial]
  split_ifs <;> simp

end Auxiliary

namespace PolynomialBounds3

variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

private theorem sub2 (hf : PolynomialBounds3 f n c) (hg : PolynomialBounds3 g n c') :
    PolynomialBounds3 (f - g) n (c + c') :=
  ⟨(totalDegree_sub f g).trans (max_le hf.1 hg.1), fun a ↦ by
    rw [MvPolynomial.coeff_sub]; exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))⟩

private theorem mono (hf : PolynomialBounds3 f n c) (hn : n ≤ n') (hc : c ≤ c') :
    PolynomialBounds3 f n' c' :=
  ⟨hf.1.trans hn, fun a ↦ (hf.2 a).trans hc⟩

end PolynomialBounds3

private theorem factor_monomial_bound {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) :
    IsBoundedMonomial (ArithmeticCore.HeightElimination.scale2 r v) (r ^ 4 + r ^ 2) := by
  have := IsBoundedMonomial.abelianProd (n := r ^ 2) Finset.univ fun j _ ↦
    ((isBoundedMonomial_X (ArithmeticCore.HeightElimination.AuxVar2.u v j)).pow (ex r j)).mono
      (by simpa using (ex_bounds hr j).2)
  exact this.mono (le_of_eq (by simp; ring))

private theorem product_monomial_bound {r : ℕ} (hr : 1 ≤ r) :
    IsBoundedMonomial (ArithmeticCore.HeightElimination.auxiliary_structure_of_components r) (3 * (r ^ 4 + r ^ 2)) := by
  have := IsBoundedMonomial.abelianProd Finset.univ fun v _ ↦
    (IsBoundedMonomial.abelianProd (n := r ^ 2) Finset.univ fun j _ ↦
      ((isBoundedMonomial_X (ArithmeticCore.HeightElimination.AuxVar2.u (r := r) v j)).pow (ex r j - 1)).mono
        (by simpa using (Nat.sub_le _ _).trans (ex_bounds hr j).2))
  exact this.mono (le_of_eq (by simp; ring))

theorem relation_polynomial_bounds {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) :
    PolynomialBounds3 (ArithmeticCore.HeightElimination.rel r i) (6 * r ^ 4) 3 := by
  have h₂ : r ≤ r ^ 2 := by nlinarith
  have h₄ : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hU := factor_monomial_bound (by omega : 1 ≤ r)
  have hX := isBoundedMonomial_X (σ := ArithmeticCore.HeightElimination.AuxVar2 r)
  have hBAux2 x := (hX x).polynomialBounds_of_le (n' := 6 * r ^ 4) (by omega)
  fin_cases i <;> simp only [ArithmeticCore.HeightElimination.rel, Fin.reduceFinMk, Matrix.cons_val]
  · rw [mul_add, ← sub_sub]
    exact ((hBAux2 _).sub2 (((hU 0).mul ((hU 2).mul (hX _))).polynomialBounds_of_le (by omega))).sub2
      (((hU 0).mul ((((hX _).pow r).mul (hU 1)).mul (hX _))).polynomialBounds_of_le (by omega))
  · rw [mul_sub]
    exact (hBAux2 _).sub2 ((((hU 1).mul ((hU 2).mul (hX _))).polynomialBounds_of_le (by omega)).sub2
      (((hU 1).mul ((((hX _).pow r).mul (hU 0)).mul (hX _))).polynomialBounds_of_le (by omega)))
  · exact ((hBAux2 _).sub2 ((((hX _).pow r).mul (hX _)).polynomialBounds_of_le (by omega))).mono le_rfl
      (by norm_num)
  · exact ((hBAux2 _).sub2 ((((hX _).pow r).mul (hX _)).polynomialBounds_of_le (by omega))).mono le_rfl
      (by norm_num)
  · rw [← sub_sub]
    exact ((hBAux2 _).sub2 (hBAux2 _)).sub2 (hBAux2 _)
  · rw [← sub_sub]
    exact ((hBAux2 _).sub2 (((hX _).mul (hX _)).polynomialBounds_of_le (by omega))).sub2
      (((hX _).mul (hX _)).polynomialBounds_of_le (by omega))
  · exact ((hBAux2 _).sub2 ((product_monomial_bound (by omega)).polynomialBounds_of_le
      (by omega))).mono le_rfl (by norm_num)

end ArithBounds
