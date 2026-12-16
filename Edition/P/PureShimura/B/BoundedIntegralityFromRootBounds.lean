/- Reading edition
Shows that a value satisfying a monic homogeneous relation with algebraic integer
coefficients, whose conjugate coefficients are suitably bounded, satisfies bounded
integrality using a root size estimate.
-/

import P.PureShimura.C.CramerKernelSpanAndIntegralBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.W.estimates6
open MvPolynomial

theorem eval2_pow_mul_of_isWeightedHomogeneous {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ → ℕ} {P : MvPolynomial σ R} {j : ℕ}
    (h : IsWeightedHomogeneous w P j) (l : S) (x : σ → S) :
    eval₂ φ (fun i => l ^ w i * x i) P = l ^ j * eval₂ φ x P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [← h (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (w i)])
theorem eval_scale_homogeneous {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {P : MvPolynomial σ R} {j : ℕ}
    (h : IsHomogeneous P j) (l : S) (x : σ → S) : eval₂ φ (fun i => l * x i) P = l ^ j * eval₂ φ x P := by
  simpa using eval2_pow_mul_of_isWeightedHomogeneous φ (w := 1) h l x

theorem weightedHomogeneous_aeval {σ τ : Type} {w : σ → ℕ} {w' : τ → ℕ} {g : τ → MvPolynomial σ ℂ}
    (hg : ∀ o, IsWeightedHomogeneous w (g o) (w' o)) {F : MvPolynomial τ ℂ} {j : ℕ} (h : IsWeightedHomogeneous w' F j) :
    IsWeightedHomogeneous w (aeval g F) j := by
  rw [aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun μ hμ => ?_
  rw [← h (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum]
  exact IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun o _ => (hg o).pow _) _

theorem exists_root_of_pow_eq {ι : Type} (Λ : Finset ι) (m : ι → ℕ) (c : ι → ℂ) (n : ℕ) (ρ : ℝ) (t : ℂ) (hρ : 0 ≤ ρ) (hm : ∀ i ∈ Λ, m i < n)
    (hc : ∀ i ∈ Λ, ‖c i‖ ≤ ρ ^ (n - m i)) (h : t ^ n + ∑ i ∈ Λ, c i * t ^ m i = 0) : ‖t‖ ≤ (Λ.card + 1) * ρ := by
  by_contra hn
  push Not at hn
  have c0 : (0 : ℝ) ≤ Λ.card * ρ := by positivity
  have h1 : ρ ≤ ‖t‖ := by linarith
  have h2 : 0 < ‖t‖ := by linarith
  have h3 : ‖t‖ ^ n * ‖t‖ ≤ ∑ _i ∈ Λ, ‖t‖ ^ n * ρ := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) h2.le).trans ?_
    rw [← norm_neg (∑ i ∈ Λ, c i * t ^ m i), ← eq_neg_of_add_eq_zero_left h, Finset.sum_mul, norm_pow]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hm i hi)
    have h4 := hc i hi
    rw [show n - m i = d + 1 by omega] at h4
    rw [norm_mul, norm_pow, hd]
    calc _ ≤ ‖t‖ ^ d * ρ * ‖t‖ ^ m i * ‖t‖ := by
          gcongr
          exact h4.trans (by rw [pow_succ]; gcongr)
      _ = _ := by ring
  rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm] at h3
  linarith [le_of_mul_le_mul_left h3 (pow_pos h2 n)]

def ZilberPinkHolds2 (κ : Type) : Subring (MvPolynomial κ ℂ) := (map (algebraMap (integralClosure ℤ ℂ) ℂ)).range
variable {κ : Type}
theorem coeff_isIntegral_of_mem {p : MvPolynomial κ ℂ} (h : p ∈ ZilberPinkHolds2 κ) (μ : κ →₀ ℕ) : IsIntegral ℤ (p.coeff μ) := by
  obtain ⟨q, rfl⟩ := h
  rw [coeff_map]
  exact (q.coeff μ).2
theorem C_mem_integralPolys {c : ℂ} (h : IsIntegral ℤ c) : C c ∈ ZilberPinkHolds2 κ := by
  exact ⟨C ⟨c, h⟩, map_C _ _⟩
theorem X_mem (i : κ) : X i ∈ ZilberPinkHolds2 κ := by
  exact ⟨X i, map_X _ _⟩
theorem parameter_bound_factorial_smul {p : MvPolynomial κ ℂ} (h : ∀ μ, IsIntegral ℤ (p.coeff μ)) : p ∈ ZilberPinkHolds2 κ := by
  rw [p.as_sum]
  exact sum_mem fun μ _ => ⟨monomial μ ⟨_, h μ⟩, map_monomial _ _ _⟩

theorem isDomain_of_prime_regular {A ι : Type} [Fintype κ] (X : Set A) (B c : ℝ) (k n : ℕ) (a : A → ℂ) (b : A → κ → ℂ) (Λ : Finset ι) (m : ι → ℕ)
    (q : ι → MvPolynomial κ ℂ) (hm : ∀ i ∈ Λ, m i < n) (hq : ∀ i ∈ Λ, (q i).IsHomogeneous ((n - m i) * k) ∧ q i ∈ ZilberPinkHolds2 κ)
    (hz : ∀ y ∈ X, a y ^ n + ∑ i ∈ Λ, eval (b y) (q i) * a y ^ m i = 0) (c0 : 0 ≤ c)
    (hb : ∀ (σ : ℂ ≃+* ℂ) x, ∀ i ∈ Λ, ‖eval₂Hom σ.toRingHom x (q i)‖ ≤ (c * ‖x‖ ^ k) ^ (n - m i))
    (hc : (Λ.card + 1) * c ≤ Real.exp B) : IntegralBoundedRelation X B k a b := by
  classical
  have co : ∀ j, (∑ i ∈ Λ, Polynomial.monomial (m i) (q i)).coeff j = ∑ i ∈ Λ, if m i = j then q i else 0 := fun j => by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have dg : (∑ i ∈ Λ, Polynomial.monomial (m i) (q i)).degree < n := (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [co]; exact Finset.sum_eq_zero fun i hi => if_neg (by have := hm i hi; omega)
  have ev : ∀ (φ : MvPolynomial κ ℂ →+* ℂ) t, (Polynomial.X ^ n + ∑ i ∈ Λ, Polynomial.monomial (m i) (q i)).eval₂ φ t =
      t ^ n + ∑ i ∈ Λ, φ (q i) * t ^ m i := fun φ t => by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  refine ⟨Polynomial.X ^ n + ∑ i ∈ Λ, Polynomial.monomial (m i) (q i), Polynomial.monic_X_pow_add dg, fun j => ?_,
    fun y hy => (ev _ _).trans (hz y hy), fun σ x t ht => ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow,
      Polynomial.coeff_add, co, Polynomial.coeff_X_pow]
    refine ⟨IsHomogeneous.add ?_ (IsHomogeneous.sum _ _ _ fun i hi => ?_), coeff_isIntegral_of_mem (add_mem ?_ (sum_mem fun i hi => ?_))⟩
    · split_ifs with h
      · simpa [h] using isHomogeneous_one κ ℂ
      · exact isHomogeneous_zero _ _ _
    · split_ifs with h
      · exact h ▸ (hq i hi).1
      · exact isHomogeneous_zero _ _ _
    · split_ifs
      exacts [one_mem _, zero_mem _]
    · split_ifs
      exacts [(hq i hi).2, zero_mem _]
  · refine (exists_root_of_pow_eq Λ m _ n (c * ‖x‖ ^ k) t (by positivity) hm (hb σ x) ((ev _ _).symm.trans ht)).trans ?_
    rw [← mul_assoc]
    gcongr

end PureShimura2.W.estimates6
