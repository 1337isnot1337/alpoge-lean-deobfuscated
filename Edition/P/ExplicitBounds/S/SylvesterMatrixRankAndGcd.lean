/- Reading edition
Defines `sylvesterMatrix e D δ φ` from the columns `X ^ j * δ` for `j < e` and
`X ^ j * φ` for `j < D`, using `polynomialOfCoeffs` to turn coefficient vectors
into polynomials. `sylvesterMatrix_map` shows the matrix commutes with ring
maps, and `sylvesterMatrix_mulVec_apply` with `sum_smul_sylvesterColumn`
identifies the kernel with relations `u * δ + v * φ = 0` where `u` has degree
below `e` and `v` has degree below `D`. Over a field, if `δ ≠ 0`,
`δ.natDegree ≤ D`, and `φ.natDegree ≤ e`, then
`natDegree_common_divisor_add_rank_le` bounds any common divisor `h` by
`h.natDegree + (sylvesterMatrix e D δ φ).rank ≤ e + D`. If moreover
`δ.natDegree = D`, then `le_natDegree_gcd_add_sylvester_rank` gives the reverse
bound `e + D ≤ (gcd φ δ).natDegree + (sylvesterMatrix e D δ φ).rank`, so the
gcd degree plus the rank equals `e + D` in that case.
-/

import Mathlib

noncomputable section

namespace ArithBounds

open Polynomial Module

section
variable {R : Type} [CommRing R]

def polynomialOfCoeffs {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem coeff_polynomial_of_coeffs2 {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (polynomialOfCoeffs v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  simp only [polynomialOfCoeffs, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · simpa [Fin.ext_iff, eq_comm] using Finset.sum_ite_eq Finset.univ (⟨i, h⟩ : Fin n) v
  · exact Finset.sum_eq_zero fun j _ ↦ by simp only [ite_eq_right_iff]; omega

theorem polynomial_of_coeffs_eq_self3 {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    polynomialOfCoeffs (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [coeff_polynomial_of_coeffs2]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem coeff_mul_eq_zero_of_add_le {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0)
    (hq : q.natDegree ≤ b) (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def sylvesterColumn (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def sylvesterMatrix (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (sylvesterColumn e D δ φ j).coeff i

theorem sylvesterMatrix_map {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (sylvesterMatrix e D δ φ).map f = sylvesterMatrix e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases <;>
    simp [sylvesterMatrix, sylvesterColumn, ← coeff_map, Polynomial.map_mul]

theorem sum_smul_sylvesterColumn (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • sylvesterColumn e D δ φ j =
      polynomialOfCoeffs (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polynomialOfCoeffs (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  simp only [Fin.sum_univ_add, sylvesterColumn, Fin.addCases_left, Fin.addCases_right,
    polynomialOfCoeffs, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]

theorem sylvesterMatrix_mulVec_apply (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (sylvesterMatrix e D δ φ).mulVec c i = (∑ j, c j • sylvesterColumn e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, sylvesterMatrix, finsetSum_coeff, mul_comm]

theorem sylvesterColumn_coeff_eq_zero_of_le {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D)
    (hφ : φ.natDegree ≤ e) (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) :
    (sylvesterColumn e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases <;>
  · simp only [sylvesterColumn, Fin.addCases_left, Fin.addCases_right, coeff_X_pow_mul']
    split_ifs
    exacts [coeff_eq_zero_of_natDegree_lt (by omega), rfl]

private theorem sylvester_mul_vec_eq_zero_iff {e D : ℕ} {δ φ : R[X]}
    (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e) (c : Fin (e + D) → R) :
    (sylvesterMatrix e D δ φ).mulVec c = 0 ↔
      polynomialOfCoeffs (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polynomialOfCoeffs (fun j : Fin D => c (Fin.natAdd e j)) * φ = 0 := by
  rw [← sum_smul_sylvesterColumn]
  refine ⟨fun hc ↦ ?_, fun hc ↦ funext fun i ↦ by simp [sylvesterMatrix_mulVec_apply, hc]⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < e + D
  · simpa [sylvesterMatrix_mulVec_apply] using congrFun hc ⟨i, hi⟩
  · simp [finsetSum_coeff, sylvesterColumn_coeff_eq_zero_of_le hδ hφ _ (not_lt.1 hi)]

private theorem coeff_eq_zero_of_mem_degree_lt {k i : ℕ} {p : R[X]} (hp : p ∈ degreeLT R k)
    (hi : k ≤ i) : p.coeff i = 0 :=
  coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast hi))

private def coeffVectorLinearMap (n : ℕ) : R[X] →ₗ[R] Fin n → R :=
  LinearMap.pi fun j ↦ lcoeff R j

end

section
variable {K : Type} [Field K]

theorem natDegree_common_divisor_add_rank_le {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (hDeltaNeZero : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (sylvesterMatrix e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have hHNeZero : h ≠ 0 := left_ne_zero_of_mul hDeltaNeZero
  have hDeltaFactorNeZero : δ' ≠ 0 := right_ne_zero_of_mul hDeltaNeZero
  set k := h.natDegree
  have hKAddDegreeLeD : k + δ'.natDegree ≤ D := (natDegree_mul hHNeZero hDeltaFactorNeZero).symm.le.trans hδ
  have hu : ∀ w ∈ degreeLT K k, ∀ i, e ≤ i → (w * φ').coeff i = 0 := by
    intro w hw i hi
    rcases eq_or_ne φ' 0 with rfl | hNeZero6
    · simp
    · have := (natDegree_mul hHNeZero hNeZero6).symm.le.trans hφ
      exact coeff_mul_eq_zero_of_add_le (fun _ ↦ coeff_eq_zero_of_mem_degree_lt hw) le_rfl i (by omega)
  have hWitness : ∀ w ∈ degreeLT K k, ∀ i, D ≤ i → (w * -δ').coeff i = 0 := fun w hw i hi ↦
    coeff_mul_eq_zero_of_add_le (fun _ ↦ coeff_eq_zero_of_mem_degree_lt hw) (natDegree_neg δ').le i
      (by omega)
  let Ψ : degreeLT K k →ₗ[K] Fin (e + D) → K :=
    LinearMap.pi (Fin.addCases
      (fun j : Fin e ↦ lcoeff K j ∘ₗ LinearMap.mulRight K φ' ∘ₗ (degreeLT K k).subtype)
      (fun j : Fin D ↦ lcoeff K j ∘ₗ LinearMap.mulRight K (-δ') ∘ₗ (degreeLT K k).subtype))
  have hRangePsiLeKer :
      LinearMap.range Ψ ≤ LinearMap.ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sylvester_mul_vec_eq_zero_iff hδ hφ]
    simp only [Ψ, LinearMap.pi_apply, Fin.addCases_left, Fin.addCases_right, LinearMap.comp_apply,
      lcoeff_apply, LinearMap.mulRight_apply, Submodule.subtype_apply]
    rw [polynomial_of_coeffs_eq_self3 (hu w hw), polynomial_of_coeffs_eq_self3 (hWitness w hw)]
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ hw0
    have : w * -δ' = 0 := by
      ext i
      rcases lt_or_ge i D with hi | hi
      · rw [coeff_zero]
        have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simpa only [Ψ, LinearMap.pi_apply, Fin.addCases_right, LinearMap.comp_apply, lcoeff_apply,
          LinearMap.mulRight_apply, Submodule.subtype_apply, Pi.zero_apply, mul_neg, coeff_neg,
          neg_eq_zero] using this
      · exact hWitness w hw i hi
    simpa [hDeltaFactorNeZero, Subtype.ext_iff] using this
  have hle := (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono hRangePsiLeKer)
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin
  rw [(degreeLTEquiv K k).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

theorem le_natDegree_gcd_add_sylvester_rank [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D)
    (hDeltaNeZero : δ ≠ 0) (hφ : φ.natDegree ≤ e) :
    e + D ≤ (gcd φ δ).natDegree + (sylvesterMatrix e D δ φ).rank := by
  set g := gcd φ δ
  have hg0 : g ≠ 0 := fun h ↦ hDeltaNeZero ((gcd_eq_zero_iff _ _).1 h).2
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd hDeltaNeZero
  have hGMulDivDelta : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have hDeltaFactorNeZero : δ / g ≠ 0 := fun h ↦ hDeltaNeZero (by rw [← hGMulDivDelta, h, mul_zero])
  set s := (δ / g).natDegree
  have hgs : g.natDegree + s = D := by rw [← natDegree_mul hg0 hDeltaFactorNeZero, hGMulDivDelta, hδ]
  let Θ :
      LinearMap.ker (sylvesterMatrix e D δ φ).mulVecLin × degreeLT K s →ₗ[K] Fin D → K :=
    (LinearMap.funLeft K K (Fin.natAdd e) ∘ₗ Submodule.subtype _).coprod
      (coeffVectorLinearMap D ∘ₗ (degreeLT K s).subtype)
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have hWitness : polynomialOfCoeffs (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      rw [← polynomial_of_coeffs_eq_self3 (n := D) (p := -r) fun i hi ↦ by
        rw [coeff_neg, coeff_eq_zero_of_mem_degree_lt hr (by omega), neg_zero]]
      refine congrArg polynomialOfCoeffs (funext fun j ↦ ?_)
      simpa [Θ, coeffVectorLinearMap, eq_neg_iff_add_eq_zero] using congrFun hx j
    have hu := (sylvester_mul_vec_eq_zero_iff hδ.le hφ c).1 hc
    rw [hWitness] at hu
    set u := polynomialOfCoeffs (fun j : Fin e => c (Fin.castAdd D j))
    have hr0 : r = 0 := by
      have hdvd : δ / g ∣ r * (φ / g) := ⟨u, mul_left_cancel₀ hg0 <| by
        linear_combination r * hφg - u * hGMulDivDelta - hu⟩
      by_contra hNonzero
      have := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right hdvd) hNonzero
      have := (natDegree_lt_iff_degree_lt hNonzero).2 (mem_degreeLT.1 hr)
      omega
    subst hr0
    have hu0 : u = 0 := by simpa [hDeltaNeZero] using hu
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j => simpa [u, coeff_polynomial_of_coeffs2] using congrArg (coeff · j) hu0
      | right j => simpa [coeff_polynomial_of_coeffs2] using congrArg (coeff · j) hWitness
    subst hc0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvesterMatrix e D δ φ).mulVecLin
  rw [finrank_prod, finrank_fin_fun, (degreeLTEquiv K s).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

end

end ArithBounds
