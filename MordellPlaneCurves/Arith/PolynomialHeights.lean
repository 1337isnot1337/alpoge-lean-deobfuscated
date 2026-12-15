import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial Dehomogenization, Infinitesimal Derivations, and Sylvester Rank Bounds

Reading edition of project 11 foundational polynomial arithmetic leaves:
- `P.M06486` (lines 1–282): dehomogenization (`dehomogenize`), homogenization (`homogenize`),
  coefficient recovery, injectivity on homogeneous forms, and divisibility/gcd degree bounds.
- `P.M20366` (lines 1–196): coefficientwise differentiation (`coeffDerivative`), infinitesimal
  derivation (`mixedWronskian`), iterated Wronskian (`iteratedWronskian`), and the product
  differential equation (`SatisfiesDifferentialEquation`, `differential_equation_of_product`).
- `P.M51868` (lines 1–197): coefficient-vector polynomials (`polynomialOfCoeffs`), Sylvester matrix
  (`sylvesterColumn`, `sylvesterMatrix`), and Sylvester rank–gcd bounds
  (`natDegree_common_divisor_add_rank_le`, `le_natDegree_gcd_add_sylvester_rank`).

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

/-! ### Homogeneous Binary Form Dehomogenization (`P.M06486`) -/

section Dehomogenization

-- Project 11 · P.M06486 · lines 9–33
section

variable {R : Type} [CommRing R]

/-- Dehomogenize a bivariate polynomial by evaluating `(X₀, X₁) ↦ (1, X)`. (`w295700`) -/
def dehomogenize : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

-- w436780
private theorem weight_one_fin_two_dehom (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

/-- Every monomial in the support of a homogeneous bivariate form of degree `n` satisfies
`m 0 + m 1 = n`. (`w697161`) -/
theorem exponent_sum_eq_degree {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  weight_one_fin_two_dehom m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

-- w870048
private theorem coeff_zero_of_exponent_sum_ne {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (exponent_sum_eq_degree hP h)

-- w673517
private theorem support_eq_of_coordinate_eq {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := exponent_sum_eq_degree hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

-- Project 11 · P.M06486 · lines 35–43
section

/-- A homogeneous bivariate form of degree `n` has at most `n + 1` nonzero coefficients. (`w929793`) -/
theorem card_support_le_degree_add_one {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := exponent_sum_eq_degree hc hm; simp; omega)
    fun m hm m' hm' h ↦ support_eq_of_coordinate_eq hc (exponent_sum_eq_degree hc hm') hm 1 h

end

-- Project 11 · P.M06486 · lines 45–101
section

variable {R : Type} [CommRing R]

/-- Formula for the `k`-th coefficient of `dehomogenize P`. (`w344811`) -/
theorem coeff_dehomogenize_eq_sum (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (dehomogenize P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [dehomogenize, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

/-- For a homogeneous form `P` of degree `n` and `m 0 + m 1 = n`, `(dehomogenize P).coeff (m 1) = P.coeff m`. (`w048998`) -/
theorem coeff_dehomogenize_of_degree_eq {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (dehomogenize P).coeff (m 1) = P.coeff m := by
  rw [coeff_dehomogenize_eq_sum, Finset.sum_eq_single m
    (fun b hb hne ↦ ite_eq_right fun h ↦ hne (support_eq_of_coordinate_eq hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

/-- Every coefficient of `dehomogenize P` equals some coefficient of `P` when `P` is homogeneous. (`w898974`) -/
theorem exists_coeff_eq_dehomogenize_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (dehomogenize P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := coeff_dehomogenize_of_degree_eq hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [coeff_dehomogenize_eq_sum, coeff_zero_of_exponent_sum_ne hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := exponent_sum_eq_degree hP hb
    omega

/-- Two homogeneous bivariate forms of the same degree `n` with equal dehomogenizations are equal. (`w169036`) -/
theorem eq_of_dehomogenize_eq {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : dehomogenize P = dehomogenize Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeff_dehomogenize_of_degree_eq hP m hm,
      ← coeff_dehomogenize_of_degree_eq hQ m hm, h]
  · rw [coeff_zero_of_exponent_sum_ne hP hm, coeff_zero_of_exponent_sum_ne hQ hm]

/-- Evaluation at `(0, 1)` of a degree-`n` homogeneous form equals the degree-`n` coefficient of its dehomogenization. (`w199869`) -/
theorem eval_zero_one_eq_coeff_dehomogenize {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (dehomogenize P).coeff n := by
  rw [MvPolynomial.eval_eq', coeff_dehomogenize_eq_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := exponent_sum_eq_degree hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

/-- Dehomogenization does not increase degree. (`w077864`) -/
theorem nat_degree_dehomogenize_le_total_degree (P : MvPolynomial (Fin 2) R) :
    (dehomogenize P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeff_dehomogenize_eq_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

/-- Dehomogenization commutes with coefficient ring homomorphisms. (`w582037`) -/
theorem map_dehomogenize {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (dehomogenize P).map f = dehomogenize (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp dehomogenize)
    (g := dehomogenize.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [dehomogenize]) fun i ↦ by fin_cases i <;> simp [dehomogenize]) P

end

-- Project 11 · P.M06486 · lines 103–173
section

variable {K : Type} [Field K]

/-- For a factor `h` of a homogeneous form `Δ` with `Δ(0, 1) ≠ 0`, `h.totalDegree ≤ (dehomogenize h).natDegree`. (`w826164`) -/
theorem total_degree_le_nat_degree_dehomogenize {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (hΔ01 : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (dehomogenize h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [eval_zero_one_eq_coeff_dehomogenize hΔ] at hΔ01
  have hNonzero : h * q ≠ 0 := by rintro h0; simp [h0] at hΔ01
  have hDegEq : (dehomogenize (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((nat_degree_dehomogenize_le_total_degree _).trans hΔ.totalDegree_le)
      hΔ01
  have hTotalDegree := hΔ.totalDegree hNonzero
  have hne' : dehomogenize (h * q) ≠ 0 := by rintro h0; simp [h0] at hΔ01
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hNonzero)
    (right_ne_zero_of_mul hNonzero)] at hTotalDegree
  rw [map_mul] at hDegEq hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hDegEq
  have := nat_degree_dehomogenize_le_total_degree h
  have := nat_degree_dehomogenize_le_total_degree q
  omega

/-- Homogenize a univariate polynomial `g : K[X]` to degree `k` in `K[X₀, X₁]`. (`v089293`) -/
def homogenize (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

/-- `homogenize k g` is homogeneous of degree `k`. (`v786488`) -/
theorem homogenize_is_homogeneous (k : ℕ) (g : K[X]) : (homogenize k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

/-- Dehomogenization is left inverse to `homogenize k` whenever `g.natDegree ≤ k`. (`w232234`) -/
theorem dehomogenize_homogenize {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    dehomogenize (homogenize k g) = g := by
  rw [homogenize, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [dehomogenize, C_mul_X_pow_eq_monomial]

/-- A divisor `g` of `dehomogenize P` homogenizes to a divisor of `P`. (`v972871`) -/
theorem homogenize_dvd_of_dvd_dehomogenize {P : MvPolynomial (Fin 2) K} {n : ℕ}
    (hP : P.IsHomogeneous n) {g : K[X]} (hg : g ∣ dehomogenize P) :
    homogenize g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : dehomogenize P = 0
  · rw [eq_of_dehomogenize_eq hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have hDegSum : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (nat_degree_dehomogenize_le_total_degree P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * homogenize r.natDegree r,
    eq_of_dehomogenize_eq hP ?_ ?_⟩
  · convert (homogenize_is_homogeneous _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (homogenize_is_homogeneous _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, dehomogenize_homogenize le_rfl, dehomogenize_homogenize le_rfl,
      hr]
    simp [dehomogenize]

/-- Common divisor degree bounds on homogeneous forms transfer to the gcd of their dehomogenizations. (`w598669`) -/
theorem nat_degree_gcd_dehomogenize_add_lt [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (hNonzero : dehomogenize Δ ≠ 0) :
    (gcd (dehomogenize Φ) (dehomogenize Δ)).natDegree + c < μ := by
  set g := gcd (dehomogenize Φ) (dehomogenize Δ)
  have hg0 : g ≠ 0 := fun h ↦ hNonzero ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : homogenize g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← dehomogenize_homogenize (le_refl g.natDegree), h, map_zero]
  have := hR _ (homogenize_dvd_of_dvd_dehomogenize hΔ (gcd_dvd_right _ _))
    (homogenize_dvd_of_dvd_dehomogenize hΦ (gcd_dvd_left _ _))
  rwa [(homogenize_is_homogeneous g.natDegree g).totalDegree hne'] at this

end

-- Project 11 · P.M06486 · lines 175–199
section

/-- Homogeneity descends along injective ring homomorphisms. (`w366945`) -/
theorem is_homogeneous_of_map_injective {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

/-- Scaling evaluation of a homogeneous bivariate form of degree `n`. (`w119904`) -/
theorem eval_scaled_of_is_homogeneous {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← exponent_sum_eq_degree hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

/-- Partial derivatives of a degree-`n` homogeneous bivariate form are homogeneous of degree `n - 1`. (`w351137`) -/
theorem pderiv_is_homogeneous {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

-- Project 11 · P.M06486 · lines 201–280
section

variable {R : Type} [CommRing R]

-- w671063
private theorem aeval_one_X_eq_dehomogenize (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = dehomogenize p :=
  rfl

/-- Coefficient of `MvPolynomial.aeval ![1, X] p` as a filtered sum. (`w301819`) -/
theorem coeff_aeval_one_X_eq_sum_filter (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [aeval_one_X_eq_dehomogenize, coeff_dehomogenize_eq_sum, Finset.sum_filter, eq_comm]

/-- Coefficient of `MvPolynomial.aeval ![X, 1] p` as a filtered sum. (`w042848`) -/
theorem coeff_aeval_X_one_eq_sum_filter (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

/-- In a homogeneous bivariate form, a single coordinate determines the monomial in the support. (`w393080`) -/
theorem support_eq_of_coord_eq {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (he' : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  support_eq_of_coordinate_eq hp (exponent_sum_eq_degree hp he') he i h

/-- Filtering the support of a homogeneous bivariate form by coordinate `i` collapses to a single term. (`w152062`) -/
theorem sum_coeff_filter_eq_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (support_eq_of_coord_eq hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

/-- Every coefficient of `MvPolynomial.aeval ![1, X] p` is `0` or a coefficient of `p`. (`w314758`) -/
theorem coeff_aeval_one_X_eq_zero_or_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (exists_coeff_eq_dehomogenize_coeff hp k)

/-- The degree-`n` coefficient of `MvPolynomial.aeval ![1, X] p` equals `p.coeff (Finsupp.single 1 n)`. (`w744057`) -/
theorem coeff_aeval_one_X_degree {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := coeff_dehomogenize_of_degree_eq hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

/-- Dehomogenization of a nonzero homogeneous bivariate form at `(X, 1)` is nonzero. (`w583992`) -/
theorem aeval_X_one_ne_zero {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, coeff_aeval_X_one_eq_sum_filter,
    sum_coeff_filter_eq_coeff hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

/-- Degree bound on `MvPolynomial.aeval ![X, 1] p` for homogeneous `p` of degree `n`. (`w496658`) -/
theorem nat_degree_aeval_X_one_le {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeff_aeval_X_one_eq_sum_filter]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := exponent_sum_eq_degree hp he.1
  omega

end

section

/-- Evaluating `MvPolynomial.aeval ![X, 1] p` at `x` equals `MvPolynomial.eval ![x, 1] p`. (`w450815`) -/
theorem eval_aeval_X_one {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

/-- Evaluating `MvPolynomial.aeval ![1, X] p` at `x : S` equals `MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p)`. (`w313900`) -/
theorem aeval_aeval_one_X {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end Dehomogenization

/-! ### Bivariate Infinitesimal Derivations and Iterated Wronskians (`P.M20366`) -/

section InfinitesimalDerivations

-- Project 11 · P.M20366 · lines 9–24
section CommRing

variable {R : Type} [CommRing R]

/-- Coefficientwise derivative of a bivariate polynomial `u : R[X][X]`. (`w059040`) -/
def coeffDerivative (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

/-- Mixed Wronskian `G' * coeffDerivative u - coeffDerivative G * u'` of `G` and `u`. (`w009119`) -/
def mixedWronskian (G u : R[X][X]) : R[X][X] :=
  derivative G * coeffDerivative u - coeffDerivative G * derivative u

/-- Iterated Wronskian `G' * mixedWronskian G u - u * mixedWronskian G G'`. (`w885033`) -/
def iteratedWronskian (G u : R[X][X]) : R[X][X] :=
  derivative G * mixedWronskian G u - u * mixedWronskian G (derivative G)

end CommRing

/-- Differential equation `iteratedWronskian G u = G * w` characterizing tangent-preserving derivations. (`w957855`) -/
def SatisfiesDifferentialEquation {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  iteratedWronskian G u = G * w

-- Project 11 · P.M20366 · lines 25–80
section CommRing

variable {R : Type} [CommRing R]

/-- Coefficient `i` of `coeffDerivative u` is `derivative (u.coeff i)`. (`w290188`) -/
theorem coeff_coeff_derivative (u : R[X][X]) (i : ℕ) :
    (coeffDerivative u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [coeffDerivative, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

/-- `coeffDerivative 0 = 0`. (`w313829`) -/
theorem coeff_derivative_zero {K : Type} [Field K] : coeffDerivative (0 : K[X][X]) = 0 := by
  simp [coeffDerivative]

/-- Additivity of `coeffDerivative`. (`w908583`) -/
theorem coeff_derivative_add {R : Type} [CommRing R] (P Q : R[X][X]) :
    coeffDerivative (P + Q) = coeffDerivative P + coeffDerivative Q := by
  ext1 i
  simp [coeff_coeff_derivative]

section Field

variable {K : Type} [Field K]

/-- Leibniz rule for `coeffDerivative`. (`w847710`) -/
theorem coeff_derivative_mul (a b : K[X][X]) :
    coeffDerivative (a * b) = coeffDerivative a * b + a * coeffDerivative b := by
  ext1 n
  simp [coeff_coeff_derivative, coeff_mul, derivative_mul, Finset.sum_add_distrib]

/-- `coeffDerivative` on a constant polynomial `C q`. (`w706795`) -/
theorem coeff_derivative_C (q : K[X]) : coeffDerivative (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [coeff_coeff_derivative, coeff_C, *]

/-- `coeffDerivative (C (C c)) = 0`. (`w114628`) -/
theorem coeff_derivative_C_C (c : K) : coeffDerivative (C (C c) : K[X][X]) = 0 := by
  rw [coeff_derivative_C, derivative_C, map_zero]

end Field

/-- Scalar linearity of `coeffDerivative`. (`w985794`) -/
theorem coeff_derivative_const_mul {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    coeffDerivative (C (C c) * P) = C (C c) * coeffDerivative P := by
  ext1 i
  simp [coeff_coeff_derivative, coeff_C_mul]

/-- `coeffDerivative` does not increase degree. (`w630013`) -/
theorem nat_degree_coeff_derivative_le {K : Type} [Field K] (Q : K[X][X]) :
    (coeffDerivative Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [coeff_coeff_derivative, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

/-- `coeffDerivative` commutes with `map (mapRingHom φ)`. (`w725748`) -/
theorem map_coeff_derivative {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (coeffDerivative u).map (mapRingHom φ) = coeffDerivative (u.map (mapRingHom φ)) := by
  ext1 i
  simp [coeff_coeff_derivative, derivative_map]

-- Project 11 · P.M20366 · lines 81–132
section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

-- w413170
private theorem coeff_derivative_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    coeffDerivative (∑ i ∈ s, f i) = ∑ i ∈ s, coeffDerivative (f i) := by
  ext1 n
  simp [coeff_coeff_derivative, finsetSum_coeff]

/-- Additivity of `mixedWronskian G`. (`w736136`) -/
theorem infinitesimal_derivation_add (a b : K[X][X]) :
    mixedWronskian G (a + b) = mixedWronskian G a + mixedWronskian G b := by
  simp only [mixedWronskian, coeff_derivative_add, derivative_add]
  ring

/-- `mixedWronskian G` commutes with finite sums. (`w387151`) -/
theorem infinitesimal_derivation_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    mixedWronskian G (∑ i ∈ s, f i) = ∑ i ∈ s, mixedWronskian G (f i) := by
  simp only [mixedWronskian, coeff_derivative_sum, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

/-- Leibniz rule for `mixedWronskian G`. (`w541227`) -/
theorem infinitesimal_derivation_mul (a b : K[X][X]) :
    mixedWronskian G (a * b) = mixedWronskian G a * b + a * mixedWronskian G b := by
  simp only [mixedWronskian, coeff_derivative_mul, derivative_mul]
  ring

/-- `mixedWronskian G (C q) = derivative G * C (derivative q)`. (`w947990`) -/
theorem infinitesimal_derivation_C (q : K[X]) :
    mixedWronskian G (C q) = derivative G * C (derivative q) := by
  simp [mixedWronskian, coeff_derivative_C]

/-- `mixedWronskian G 1 = 0`. (`w818627`) -/
theorem infinitesimal_derivation_one : mixedWronskian G 1 = 0 := by
  simpa using infinitesimal_derivation_C G 1

/-- `mixedWronskian G G = 0`. (`w941127`) -/
theorem infinitesimal_derivation_self : mixedWronskian G G = 0 := by
  rw [mixedWronskian, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

/-- Scalar homogeneity of `mixedWronskian G`. (`w751930`) -/
theorem infinitesimal_derivation_const_mul (G u : K[X][X]) (c : K) :
    mixedWronskian G (C (C c) * u) = C (C c) * mixedWronskian G u := by
  simp only [mixedWronskian, coeff_derivative_const_mul, derivative_C_mul]
  ring

/-- `mixedWronskian` commutes with `map (mapRingHom f)`. (`w019337`) -/
theorem map_infinitesimal_derivation {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (mixedWronskian G u).map (mapRingHom f) =
      mixedWronskian (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [mixedWronskian, derivative_map, map_coeff_derivative]

end Field

-- Project 11 · P.M20366 · lines 134–194
section CommRing

variable {R : Type} [CommRing R]

/-- Additivity of `iteratedWronskian G`. (`w464935`) -/
theorem iteratedWronskian_add (G P Q : R[X][X]) :
    iteratedWronskian G (P + Q) = iteratedWronskian G P + iteratedWronskian G Q := by
  simp only [iteratedWronskian, mixedWronskian, coeff_derivative_add, derivative_add]
  ring

/-- Scalar linearity of `iteratedWronskian G`. (`w670570`) -/
theorem iteratedWronskian_const_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    iteratedWronskian G (C (C c) * P) = C (C c) * iteratedWronskian G P := by
  simp only [iteratedWronskian, mixedWronskian, coeff_derivative_const_mul, derivative_C_mul]
  ring

/-- Finite `R`-linear combination rule for `iteratedWronskian G`. (`w653942`) -/
theorem iteratedWronskian_sum_const_mul (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R)
    (m : ι → R[X][X]) :
    iteratedWronskian G (∑ k ∈ s, C (C (v k)) * m k) =
      ∑ k ∈ s, C (C (v k)) * iteratedWronskian G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedWronskian, mixedWronskian, coeffDerivative]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, iteratedWronskian_add,
      iteratedWronskian_const_mul, ih]

/-- `iteratedWronskian G (derivative G) = 0`. (`w801523`) -/
theorem iteratedWronskian_derivative_self (G : R[X][X]) :
    iteratedWronskian G (derivative G) = 0 := by
  rw [iteratedWronskian, mul_comm, sub_self]

/-- `iteratedWronskian` commutes with `map (mapRingHom φ)`. (`w918333`) -/
theorem iteratedWronskian_map {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (iteratedWronskian G u).map (mapRingHom φ) =
      iteratedWronskian (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [iteratedWronskian, mixedWronskian, derivative_map, map_coeff_derivative]

end CommRing

section Field

variable {K : Type} [Field K]

/-- `SatisfiesDifferentialEquation` pushes forward along field homomorphisms. (`w582829`) -/
theorem differential_equation_map {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : SatisfiesDifferentialEquation G u w) :
    SatisfiesDifferentialEquation (G.map (mapRingHom f)) (u.map (mapRingHom f))
      (w.map (mapRingHom f)) := by
  unfold SatisfiesDifferentialEquation at *
  rw [← iteratedWronskian_map, h, Polynomial.map_mul]

/-- Explicit solution of `SatisfiesDifferentialEquation` for a product `G₁ * G₂` with `u = G₁' * G₂`. (`w734206`) -/
theorem differential_equation_of_product (G₁ G₂ : K[X][X]) :
    SatisfiesDifferentialEquation (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * coeffDerivative G₁ - coeffDerivative G₂ * derivative G₁))) +
        derivative G₂ * mixedWronskian (G₁ * G₂) (derivative G₁) -
          derivative G₁ * mixedWronskian (G₁ * G₂) (derivative G₂)) := by
  simp only [SatisfiesDifferentialEquation, iteratedWronskian, mixedWronskian, derivative_mul,
    derivative_add, coeff_derivative_mul, coeff_derivative_add]
  ring

/-- A monic polynomial of positive degree whose degree does not vanish in `K` has nonzero derivative. (`w945389`) -/
theorem derivative_ne_zero_of_monic {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end InfinitesimalDerivations

/-! ### Sylvester Matrix Rank and Polynomial GCD Bounds (`P.M51868`) -/

section Sylvester

open Module

-- Project 11 · P.M51868 · lines 9–95
section

variable {R : Type} [CommRing R]

/-- Build a polynomial of degree `< n` from a coefficient vector `v : Fin n → R`. (`w605386`) -/
def polynomialOfCoeffs {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

/-- Coefficient formula for `polynomialOfCoeffs`. (`w893131`) -/
theorem coeff_polynomial_of_coeffs {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (polynomialOfCoeffs v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  simp only [polynomialOfCoeffs, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · simpa [Fin.ext_iff, eq_comm] using Finset.sum_ite_eq Finset.univ (⟨i, h⟩ : Fin n) v
  · exact Finset.sum_eq_zero fun j _ ↦ by simp only [ite_eq_right_iff]; omega

/-- Reconstruct `p` from its first `n` coefficients when all coefficients at indices `≥ n` vanish. (`w559261`) -/
theorem polynomial_of_coeffs_eq_self {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    polynomialOfCoeffs (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [coeff_polynomial_of_coeffs]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

/-- Coefficients of `p * q` vanish at indices `≥ a + b` when `p` has support `< a` and `q.natDegree ≤ b`. (`w739499`) -/
theorem coeff_mul_eq_zero_of_add_le {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0)
    (hq : q.natDegree ≤ b) (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

/-- Columns of the `(e + D) × (e + D)` Sylvester matrix for `(δ, φ)`. (`w845157`) -/
def sylvesterColumn (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

/-- The `(e + D) × (e + D)` Sylvester matrix of `(δ, φ)`. (`w947286`) -/
def sylvesterMatrix (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (sylvesterColumn e D δ φ j).coeff i

/-- `sylvesterMatrix` commutes with coefficient ring homomorphisms. (`w845592`) -/
theorem sylvesterMatrix_map {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (sylvesterMatrix e D δ φ).map f = sylvesterMatrix e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases <;>
    simp [sylvesterMatrix, sylvesterColumn, ← coeff_map, Polynomial.map_mul]

/-- Linear combinations of Sylvester columns equal `u * δ + v * φ` for bounded-degree `(u, v)`. (`w603335`) -/
theorem sum_smul_sylvesterColumn (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • sylvesterColumn e D δ φ j =
      polynomialOfCoeffs (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        polynomialOfCoeffs (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  simp only [Fin.sum_univ_add, sylvesterColumn, Fin.addCases_left, Fin.addCases_right,
    polynomialOfCoeffs, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]

/-- Action of `sylvesterMatrix` on a coefficient vector `c`. (`w187373`) -/
theorem sylvesterMatrix_mulVec_apply (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (sylvesterMatrix e D δ φ).mulVec c i = (∑ j, c j • sylvesterColumn e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, sylvesterMatrix, finsetSum_coeff, mul_comm]

/-- Coefficients of Sylvester columns vanish at indices `≥ e + D` when `δ.natDegree ≤ D` and `φ.natDegree ≤ e`. (`w381924`) -/
theorem sylvesterColumn_coeff_eq_zero_of_le {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D)
    (hφ : φ.natDegree ≤ e) (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) :
    (sylvesterColumn e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases <;>
  · simp only [sylvesterColumn, Fin.addCases_left, Fin.addCases_right, coeff_X_pow_mul']
    split_ifs
    exacts [coeff_eq_zero_of_natDegree_lt (by omega), rfl]

-- w209554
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

-- w247458
private theorem coeff_eq_zero_of_mem_degree_lt {k i : ℕ} {p : R[X]} (hp : p ∈ degreeLT R k)
    (hi : k ≤ i) : p.coeff i = 0 :=
  coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast hi))

-- w319847
private def coeffVectorLinearMap (n : ℕ) : R[X] →ₗ[R] Fin n → R :=
  LinearMap.pi fun j ↦ lcoeff R j

end

-- Project 11 · P.M51868 · lines 97–195
section

variable {K : Type} [Field K]

/-- Any common divisor `h` of `δ` and `φ` satisfies `h.natDegree + (sylvesterMatrix e D δ φ).rank ≤ e + D`. (`w257917`) -/
theorem natDegree_common_divisor_add_rank_le {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D)
    (hδ0 : δ ≠ 0) (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (sylvesterMatrix e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hδ0
  have hδ'0 : δ' ≠ 0 := right_ne_zero_of_mul hδ0
  set k := h.natDegree
  have hkδ' : k + δ'.natDegree ≤ D := (natDegree_mul hh0 hδ'0).symm.le.trans hδ
  have hu : ∀ w ∈ degreeLT K k, ∀ i, e ≤ i → (w * φ').coeff i = 0 := by
    intro w hw i hi
    rcases eq_or_ne φ' 0 with rfl | hφ'0
    · simp
    · have := (natDegree_mul hh0 hφ'0).symm.le.trans hφ
      exact coeff_mul_eq_zero_of_add_le (fun _ ↦ coeff_eq_zero_of_mem_degree_lt hw) le_rfl i (by omega)
  have hv : ∀ w ∈ degreeLT K k, ∀ i, D ≤ i → (w * -δ').coeff i = 0 := fun w hw i hi ↦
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
    rw [polynomial_of_coeffs_eq_self (hu w hw), polynomial_of_coeffs_eq_self (hv w hw)]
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
      · exact hv w hw i hi
    simpa [hδ'0, Subtype.ext_iff] using this
  have hle := (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono hRangePsiLeKer)
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin
  rw [(degreeLTEquiv K k).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

/-- The gcd degree plus the Sylvester rank is at least `e + D` when `δ.natDegree = D` and `φ.natDegree ≤ e`. (`w444649`) -/
theorem le_natDegree_gcd_add_sylvester_rank [DecidableEq K] {e D : ℕ} {δ φ : K[X]}
    (hδ : δ.natDegree = D) (hδ0 : δ ≠ 0) (hφ : φ.natDegree ≤ e) :
    e + D ≤ (gcd φ δ).natDegree + (sylvesterMatrix e D δ φ).rank := by
  set g := gcd φ δ
  have hg0 : g ≠ 0 := fun h ↦ hδ0 ((gcd_eq_zero_iff _ _).1 h).2
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd hδ0
  have hδg : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have hδ'0 : δ / g ≠ 0 := fun h ↦ hδ0 (by rw [← hδg, h, mul_zero])
  set s := (δ / g).natDegree
  have hgs : g.natDegree + s = D := by rw [← natDegree_mul hg0 hδ'0, hδg, hδ]
  let Θ :
      LinearMap.ker (sylvesterMatrix e D δ φ).mulVecLin × degreeLT K s →ₗ[K] Fin D → K :=
    (LinearMap.funLeft K K (Fin.natAdd e) ∘ₗ Submodule.subtype _).coprod
      (coeffVectorLinearMap D ∘ₗ (degreeLT K s).subtype)
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have hv : polynomialOfCoeffs (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      rw [← polynomial_of_coeffs_eq_self (n := D) (p := -r) fun i hi ↦ by
        rw [coeff_neg, coeff_eq_zero_of_mem_degree_lt hr (by omega), neg_zero]]
      refine congrArg polynomialOfCoeffs (funext fun j ↦ ?_)
      simpa [Θ, coeffVectorLinearMap, eq_neg_iff_add_eq_zero] using congrFun hx j
    have hu := (sylvester_mul_vec_eq_zero_iff hδ.le hφ c).1 hc
    rw [hv] at hu
    set u := polynomialOfCoeffs (fun j : Fin e => c (Fin.castAdd D j))
    have hr0 : r = 0 := by
      have hdvd : δ / g ∣ r * (φ / g) := ⟨u, mul_left_cancel₀ hg0 <| by
        linear_combination r * hφg - u * hδg - hu⟩
      by_contra hrne
      have := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right hdvd) hrne
      have := (natDegree_lt_iff_degree_lt hrne).2 (mem_degreeLT.1 hr)
      omega
    subst hr0
    have hu0 : u = 0 := by simpa [hδ0] using hu
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j => simpa [u, coeff_polynomial_of_coeffs] using congrArg (coeff · j) hu0
      | right j => simpa [coeff_polynomial_of_coeffs] using congrArg (coeff · j) hv
    subst hc0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvesterMatrix e D δ φ).mulVecLin
  rw [finrank_prod, finrank_fin_fun, (degreeLTEquiv K s).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

end

end Sylvester

end MordellPlaneCurvesReading.Arith
