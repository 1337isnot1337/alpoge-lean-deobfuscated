/- Reading edition
Defines the derivative of a rational polynomial along a vector at a point and proves
additivity, the Leibniz and power rules, vanishing on constants and ideals, renaming
formulas, and a chain rule.
-/

module
public import P.AbelianHeights.J.JacobianMinorIngredients

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor

open MvPolynomial Module Fintype

variable {κ σ L : Type} [Fintype κ] [Field L]

def directionalDeriv4 (φ : MvPolynomial κ ℚ →+* L) (v : κ → L) (p : MvPolynomial κ ℚ) : L :=
  ∑ j, φ (pderiv j p) * v j

variable (φ : MvPolynomial κ ℚ →+* L) (v : κ → L)

theorem directional_deriv_add3 (p r : MvPolynomial κ ℚ) :
    directionalDeriv4 φ v (p + r) = directionalDeriv4 φ v p + directionalDeriv4 φ v r := by
  simp only [directionalDeriv4, map_add, add_mul, Finset.sum_add_distrib]

theorem directional_deriv_sub4 (p r : MvPolynomial κ ℚ) :
    directionalDeriv4 φ v (p - r) = directionalDeriv4 φ v p - directionalDeriv4 φ v r := by
  simp only [directionalDeriv4, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem directional_deriv_mul3 (p r : MvPolynomial κ ℚ) :
    directionalDeriv4 φ v (p * r) = φ p * directionalDeriv4 φ v r + φ r * directionalDeriv4 φ v p := by
  simp only [directionalDeriv4, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem directional_deriv_C2 (c : ℚ) : directionalDeriv4 φ v (C c) = 0 := by
  simp [directionalDeriv4]

theorem directional_deriv_one2 : directionalDeriv4 φ v 1 = 0 := by
  simp [directionalDeriv4]

theorem directional_deriv_X2 [DecidableEq κ] (k : κ) : directionalDeriv4 φ v (X k) = v k := by
  rw [directionalDeriv4, Finset.sum_eq_single k]
  · simp [pderiv_X_self]
  · intro j _ hj
    simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  · simp

theorem directional_deriv_pow2 (p : MvPolynomial κ ℚ) (n : ℕ) :
    directionalDeriv4 φ v (p ^ n) = n * φ p ^ (n - 1) * directionalDeriv4 φ v p := by
  induction n with
  | zero => simp [directional_deriv_one2]
  | succ n ih =>
    rw [pow_succ, directional_deriv_mul3, ih]
    rcases n with _ | n
    · simp
    · simp only [map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem directional_deriv_eq_zero_of_mem_span {q : Ideal (MvPolynomial κ ℚ)} (hφ : ∀ x, φ x = 0 ↔ x ∈ q)
    (s : Set (MvPolynomial κ ℚ)) (hs : ∀ g ∈ s, directionalDeriv4 φ v g = 0) (hsq : Ideal.span s ≤ q)
    {a : MvPolynomial κ ℚ} (ha : a ∈ Ideal.span s) : directionalDeriv4 φ v a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [directionalDeriv4]
  | add x y _ _ hx hy => rw [directional_deriv_add3, hx, hy, add_zero]
  | smul c x hxm hx =>
    rw [smul_eq_mul, directional_deriv_mul3, hx, (hφ x).2 (hsq hxm)]
    ring

theorem directional_deriv_rename2 [Fintype σ] [DecidableEq σ] [DecidableEq κ] (t : σ → κ) (g : MvPolynomial σ ℚ) :
    directionalDeriv4 φ v (rename t g) = ∑ j, φ (rename t (pderiv j g)) * v (t j) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [directional_deriv_C2]
  | add p r hp hr =>
    simp only [map_add, directional_deriv_add3, hp, hr, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, rename_X, directional_deriv_mul3, directional_deriv_X2, hp]
    have h1 : ∑ j, φ (rename t p) * φ (rename t (pderiv j (X i))) * v (t j) = φ (rename t p) * v (t i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj])
        (by simp)]
      simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      rename_X]
    ring

theorem map_eval_map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ρ : A →+* B) (ψ : B →+* C)
    (G : Polynomial A) (x : B) : ψ ((G.map ρ).eval x) = (G.map (ψ.comp ρ)).eval (ψ x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem directional_deriv_eval_map (ρ : MvPolynomial σ ℚ →+* MvPolynomial κ ℚ)
    (hρ : ∀ g, directionalDeriv4 φ v (ρ g) = 0) (x : MvPolynomial κ ℚ) (G : Polynomial (MvPolynomial σ ℚ)) :
    directionalDeriv4 φ v ((G.map ρ).eval x) = φ ((G.map ρ).derivative.eval x) * directionalDeriv4 φ v x := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.derivative_add, directional_deriv_add3, hp, hr,
      map_add, add_mul]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      directional_deriv_mul3, directional_deriv_pow2, hρ, map_mul, map_pow, map_natCast]
    ring

theorem exists_simple_root_polynomial {A : Type} [CommRing A] [CharZero L] (ψ : A →+* L) (x : L) (G : Polynomial A)
    (hG : G.map ψ ≠ 0) (hx : (G.map ψ).eval x = 0) :
    ∃ H : Polynomial A, (H.map ψ).eval x = 0 ∧ (H.derivative.map ψ).eval x ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, (G.map ψ).natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G with
  | _ d ih =>
    by_cases h0 : (G.derivative.map ψ).eval x = 0
    · have hMapDegNe : (G.map ψ).natDegree ≠ 0 := by
        intro h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hx
        apply hG
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hx, map_zero]
      have hDerivMapNe : G.derivative.map ψ ≠ 0 := by
        rw [← Polynomial.derivative_map]
        exact fun h => hMapDegNe (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (G.derivative.map ψ).natDegree < d := by
        rw [← Polynomial.derivative_map, ← hd]
        exact Polynomial.natDegree_derivative_lt hMapDegNe
      exact ih _ hlt G.derivative hDerivMapNe h0 rfl
    · exact ⟨G, hx, h0⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor
