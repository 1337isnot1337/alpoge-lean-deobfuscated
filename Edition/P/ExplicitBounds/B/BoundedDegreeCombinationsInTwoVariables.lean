/- Reading edition
Defines `boundedCombination f k m N D g` for bivariate polynomials: `g = u * f + v * X k ^ N`,
with `u.totalDegree ≤ D - m` and `v.totalDegree ≤ D - N`. The definition assumes no homogeneity
of `f` and does not tie `m` to a degree of `f`. Proves closure under zero, addition, and
constant multiplication, monomial support facts, and, for homogeneous `f` and a support
exponent minimal in the `k`-coordinate, bounded combinations for monomials under the stated
exponent inequalities. Concludes `monomialCombinationStatement`. Names left unchanged:
`boundedCombination.topPath` states only that `0` is a bounded combination, with no path.
`hWitness` binds a degree bound for `v`, not a witness.
-/

import P.ExplicitBounds.R.RothMethodComponentStatements

section

namespace ArithBounds.RothTheorem2
open MvPolynomial

variable {K : Type} [Field K]

theorem monomial_eq_C_mul_pow_pow {i k : Fin 2} (hik : i ≠ k) (t : Fin 2 →₀ ℕ) (c : K) :
    monomial t c = C c * (X i ^ t i * X k ^ t k) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  fin_cases i <;> fin_cases k <;> simp [mul_comm] at hik ⊢

theorem support_exponent_sum_eq {i k : Fin 2} (hik : i ≠ k) {f : MvPolynomial (Fin 2) K} {m : ℕ}
    (hf : f.IsHomogeneous m) {t : Fin 2 →₀ ℕ} (ht : t ∈ f.support) : t i + t k = m := by
  have h := hf (mem_support_iff.mp ht)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h
  fin_cases i <;> fin_cases k <;> (simp_all; try omega)

theorem finsupp_ext_two_coords {i k : Fin 2} (hik : i ≠ k) {s t : Fin 2 →₀ ℕ} (hi : t i = s i)
    (hk : t k = s k) :
    t = s := by
  ext l
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp_all

theorem totalDegree_pow_mul_pow_le (i k : Fin 2) (a b : ℕ) :
    (X i ^ a * X k ^ b : MvPolynomial (Fin 2) K).totalDegree ≤ a + b :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow])

theorem exists_min_exponent_in_support {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) (k : Fin 2) :
    ∃ s ∈ f.support, ∀ t ∈ f.support, s k ≤ t k :=
  f.support.exists_min_image (fun t => t k)
    (Finset.nonempty_iff_ne_empty.mpr fun h => hf (support_eq_empty.mp h))

def boundedCombination (f : MvPolynomial (Fin 2) K) (k : Fin 2) (m N D : ℕ)
    (g : MvPolynomial (Fin 2) K) : Prop :=
  ∃ u v : MvPolynomial (Fin 2) K, g = u * f + v * X k ^ N ∧ u.totalDegree ≤ D - m ∧
      v.totalDegree ≤ D - N

theorem boundedCombination.topPath {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ} : boundedCombination f k m
    N D 0 :=
  ⟨0, 0, by ring, by simp, by simp⟩

theorem boundedCombination.add {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ}
    {g₁ g₂ : MvPolynomial (Fin 2) K}
    (h₁ : boundedCombination f k m N D g₁) (h₂ : boundedCombination f k m N D g₂) : boundedCombination f k m N D
        (g₁ + g₂) := by
  obtain ⟨u₁, v₁, rfl, hu₁, hv₁⟩ := h₁
  obtain ⟨uRight, v₂, rfl, hu₂, hv₂⟩ := h₂
  exact ⟨u₁ + uRight, v₁ + v₂, by ring, (totalDegree_add _ _).trans (max_le hu₁ hu₂),
    (totalDegree_add _ _).trans (max_le hv₁ hv₂)⟩

theorem boundedCombination.const_mul3 {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ}
    {g : MvPolynomial (Fin 2) K}
    (c : K) (h : boundedCombination f k m N D g) : boundedCombination f k m N D (C c * g) := by
  obtain ⟨u, v, rfl, hu, hWitness⟩ := h
  exact ⟨C c * u, C c * v, by ring, (totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact hu),
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hWitness)⟩

theorem monomial_bounded_combination {i k : Fin 2} (hik : i ≠ k) {f : MvPolynomial (Fin 2) K} {m : ℕ}
    (hf : f.IsHomogeneous m) {s : Fin 2 →₀ ℕ} (hs : s ∈ f.support)
        (hsKMin : ∀ t ∈ f.support, s k ≤ t k)
    (N : ℕ) : ∀ a b : ℕ, s k ≤ b → m + N ≤ a + b + 1 + s k →
      boundedCombination f k m N (a + b) (X i ^ a * X k ^ b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b hb hab
  by_cases hNLeB : N ≤ b
  · refine ⟨0, X i ^ a * X k ^ (b - N), ?_, by simp, ?_⟩
    · rw [zero_mul, zero_add, mul_assoc, ← pow_add, Nat.sub_add_cancel hNLeB]
    · exact (totalDegree_pow_mul_pow_le i k a (b - N)).trans (by omega)
  push_neg at hNLeB
  have hsum := support_exponent_sum_eq hik hf hs
  have hsi : s i ≤ a := by omega
  have hc0 : f.coeff s ≠ 0 := mem_support_iff.mp hs
  have hsplit : f = monomial s (f.coeff s) + ∑ t ∈ f.support.erase s, monomial t (f.coeff t) :=
    (as_sum f).trans (Finset.add_sum_erase f.support (fun t => monomial t (f.coeff t)) hs).symm
  have hmono : monomial s (f.coeff s) = f - ∑ t ∈ f.support.erase s, monomial t (f.coeff t) :=
    eq_sub_iff_add_eq.mpr hsplit.symm
  have h1 : X i ^ a * X k ^ b =
      C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)) * monomial s (f.coeff s) := by
    rw [monomial_eq_C_mul_pow_pow hik]
    have e1 : (X i : MvPolynomial (Fin 2) K) ^ a = X i ^ (a - s i) * X i ^ s i := by
      rw [← pow_add, Nat.sub_add_cancel hsi]
    have e2 : (X k : MvPolynomial (Fin 2) K) ^ b = X k ^ (b - s k) * X k ^ s k := by
      rw [← pow_add, Nat.sub_add_cancel hb]
    have hC : C (f.coeff s)⁻¹ * C (f.coeff s) = (1 : MvPolynomial (Fin 2) K) := by
      rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    rw [e1, e2]
    linear_combination (-(X i ^ (a - s i) * X i ^ s i * (X k ^ (b - s k) * X k ^ s k))) * hC
  have h2 : X i ^ a * X k ^ b = C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)) * f +
      ∑ t ∈ f.support.erase s,
        C (-((f.coeff s)⁻¹ * f.coeff t)) * (X i ^ (a - s i + t i) * X k ^ (b - s k + t k)) := by
    rw [h1, hmono, mul_sub, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [monomial_eq_C_mul_pow_pow hik, pow_add, C_neg, C_mul]
    ring
  rw [h2]
  refine boundedCombination.add
      ⟨C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)), 0, by ring, ?_, by simp⟩ ?_
  · exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow_mul_pow_le i k _ _).trans (by omega))
  · refine Finset.sum_induction _ (boundedCombination f k m N (a + b))
      (fun _ _ => boundedCombination.add) boundedCombination.topPath
      fun t ht => boundedCombination.const_mul3 _ ?_
    obtain ⟨htNe, htf⟩ := Finset.mem_erase.mp ht
    have hAux := support_exponent_sum_eq hik hf htf
    have hskLtTk : s k < t k := by
      refine lt_of_le_of_ne (hsKMin t htf) fun h => htNe (finsupp_ext_two_coords hik ?_ h.symm)
      omega
    have hab' : a - s i + t i + (b - s k + t k) = a + b := by omega
    have key := ih (a - s i + t i) (by omega) (b - s k + t k) (by omega) (by omega)
    rwa [hab'] at key

theorem monomial_power_combination_holds : monomialCombinationStatement := by
  intro K _ h δ H hh hhom hδ
  have e1 : (X 1 : MvPolynomial (Fin 2) K) ^ (2 * H) = X 1 ^ (H + δ) * X 1 ^ (H - δ) := by
    rw [← pow_add]; congr 1; omega
  constructor
  · obtain ⟨s, hs, hsKMin⟩ := exists_min_exponent_in_support hh 1
    have hsum := support_exponent_sum_eq (by decide : (0 : Fin 2) ≠ 1) hhom hs
    obtain ⟨u, v, huv, hu, hWitness⟩ := monomial_bounded_combination
        (by decide : (0 : Fin 2) ≠ 1) hhom hs hsKMin
      (2 * H + δ) (2 * H) (H + δ) (by omega) (by omega)
    refine ⟨u, v, hu.trans (by omega), hWitness.trans (by omega), ?_⟩
    have e2 : (X 1 : MvPolynomial (Fin 2) K) ^ (3 * H) = X 1 ^ (2 * H + δ) * X 1 ^ (H - δ) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, e1, e2]
    linear_combination (X 1 : MvPolynomial (Fin 2) K) ^ (H - δ) * huv
  · obtain ⟨s, hs, hsKMin⟩ := exists_min_exponent_in_support hh 0
    have hsum := support_exponent_sum_eq (by decide : (1 : Fin 2) ≠ 0) hhom hs
    obtain ⟨u, v, huv, hu, hWitness⟩ := monomial_bounded_combination
        (by decide : (1 : Fin 2) ≠ 0) hhom hs hsKMin
      (3 * H) (H + δ) (2 * H) (by omega) (by omega)
    refine ⟨u, X 1 ^ (H - δ) * v, hu.trans (by omega),
      (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow]; omega), ?_⟩
    rw [mul_pow, e1]
    linear_combination (X 1 : MvPolynomial (Fin 2) K) ^ (H - δ) * huv

end ArithBounds.RothTheorem2
