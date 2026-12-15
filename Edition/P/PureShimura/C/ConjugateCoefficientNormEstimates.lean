/- Reading edition
Develops a conjugate coefficient norm on multivariate polynomials, shifted homogeneity and
coefficient-ring predicates, and tracks them through iterated derivative recursions to
bound growth of derivatives of generated functions.
-/

import Mathlib
import P.PureShimura.D.DerivationAlgebraIntegralityStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.Auxiliary56
open MvPolynomial

section
variable {σ : Type} [DecidableEq σ]

def conjCoeffNorm (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : ℝ := ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖

theorem conjCoeffNorm_eq_sum_of_support_subset (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ)) (h : p.support ⊆ S) :
    conjCoeffNorm τ p = ∑ μ ∈ S, ‖τ (p.coeff μ)‖ :=
  Finset.sum_subset h fun μ _ hμ => by rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, norm_zero]

theorem conjCoeffNorm_nonneg (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : 0 ≤ conjCoeffNorm τ p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem conjCoeffNorm_zero (τ : ℂ ≃+* ℂ) : conjCoeffNorm τ (0 : MvPolynomial σ ℂ) = 0 := by
  simp [conjCoeffNorm]

theorem conjCoeffNorm_add_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : conjCoeffNorm τ (p + q) ≤ conjCoeffNorm τ p + conjCoeffNorm τ q := by
  rw [conjCoeffNorm_eq_sum_of_support_subset τ (p + q) _ MvPolynomial.support_add, conjCoeffNorm_eq_sum_of_support_subset τ p _ Finset.subset_union_left,
    conjCoeffNorm_eq_sum_of_support_subset τ q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
  exact norm_add_le _ _

theorem conjCoeffNorm_neg (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : conjCoeffNorm τ (-p) = conjCoeffNorm τ p := by
  simp [conjCoeffNorm, MvPolynomial.support_neg]

theorem conjCoeffNorm_sub_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : conjCoeffNorm τ (p - q) ≤ conjCoeffNorm τ p + conjCoeffNorm τ q := by
  rw [sub_eq_add_neg, ← conjCoeffNorm_neg τ q]; exact conjCoeffNorm_add_le τ p (-q)

theorem conjCoeffNorm_sum_le {ι : Type} (τ : ℂ ≃+* ℂ) (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    conjCoeffNorm τ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, conjCoeffNorm τ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjCoeffNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (conjCoeffNorm_add_le τ _ _).trans (add_le_add le_rfl ih)

theorem conjCoeffNorm_smul_le (τ : ℂ ≃+* ℂ) (c : ℂ) (p : MvPolynomial σ ℂ) : conjCoeffNorm τ (c • p) ≤ ‖τ c‖ * conjCoeffNorm τ p := by
  rw [conjCoeffNorm_eq_sum_of_support_subset τ (c • p) p.support MvPolynomial.support_smul, conjCoeffNorm, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun μ _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul, norm_mul]

theorem conjCoeffNorm_nsmul_le (τ : ℂ ≃+* ℂ) (n : ℕ) (p : MvPolynomial σ ℂ) : conjCoeffNorm τ (n • p) ≤ n * conjCoeffNorm τ p := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  refine (conjCoeffNorm_smul_le τ _ p).trans (le_of_eq ?_)
  rw [map_natCast, Complex.norm_natCast]

theorem conjCoeffNorm_monomial_le (τ : ℂ ≃+* ℂ) (μ : σ →₀ ℕ) (c : ℂ) : conjCoeffNorm τ (monomial μ c) ≤ ‖τ c‖ := by
  rw [conjCoeffNorm_eq_sum_of_support_subset τ _ {μ} MvPolynomial.support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem conjCoeffNorm_mul_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : conjCoeffNorm τ (p * q) ≤ conjCoeffNorm τ p * conjCoeffNorm τ q := by
  have h : p * q = ∑ α ∈ p.support, ∑ β ∈ q.support, monomial (α + β) (p.coeff α * q.coeff β) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  have e : conjCoeffNorm τ p * conjCoeffNorm τ q = ∑ α ∈ p.support, ∑ β ∈ q.support, ‖τ (p.coeff α)‖ * ‖τ (q.coeff β)‖ := by
    unfold conjCoeffNorm; rw [Finset.sum_mul_sum]
  rw [h, e]
  refine (conjCoeffNorm_sum_le τ _ _).trans (Finset.sum_le_sum fun α _ => (conjCoeffNorm_sum_le τ _ _).trans (Finset.sum_le_sum fun β _ => ?_))
  refine (conjCoeffNorm_monomial_le τ _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul]

theorem pderiv_eq_sum_monomial (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i p = ∑ α ∈ p.support, monomial (α - Finsupp.single i 1) (p.coeff α * α i) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [MvPolynomial.pderiv_monomial]

theorem conjCoeffNorm_pderiv_le (τ : ℂ ≃+* ℂ) (i : σ) (p : MvPolynomial σ ℂ) (D : ℕ) (hD : ∀ μ ∈ p.support, μ.degree ≤ D) :
    conjCoeffNorm τ (pderiv i p) ≤ D * conjCoeffNorm τ p := by
  have e : (D : ℝ) * conjCoeffNorm τ p = ∑ α ∈ p.support, D * ‖τ (p.coeff α)‖ := by unfold conjCoeffNorm; rw [Finset.mul_sum]
  rw [pderiv_eq_sum_monomial, e]
  refine (conjCoeffNorm_sum_le τ _ _).trans (Finset.sum_le_sum fun α hα => (conjCoeffNorm_monomial_le τ _ _).trans ?_)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.le_degree i α).trans (hD α hα)) (norm_nonneg _)

def isShiftedHomogeneous (p : MvPolynomial σ ℂ) (t N : ℕ) : Prop := ∀ μ ∈ p.support, μ.degree + t = N

theorem isShiftedHomogeneous_zero (t N : ℕ) : isShiftedHomogeneous (0 : MvPolynomial σ ℂ) t N := by
  intro μ h; simp at h

theorem isShiftedHomogeneous_add {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : isShiftedHomogeneous p t N) (hq : isShiftedHomogeneous q t N) :
    isShiftedHomogeneous (p + q) t N := fun μ h => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h | h
  exacts [hp μ h, hq μ h]

theorem isShiftedHomogeneous_neg {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : isShiftedHomogeneous p t N) : isShiftedHomogeneous (-p) t N := fun μ h =>
  hp μ (by rwa [MvPolynomial.support_neg] at h)

theorem isShiftedHomogeneous_sub {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : isShiftedHomogeneous p t N) (hq : isShiftedHomogeneous q t N) :
    isShiftedHomogeneous (p - q) t N := by
  rw [sub_eq_add_neg]; exact isShiftedHomogeneous_add hp (isShiftedHomogeneous_neg hq)

theorem isShiftedHomogeneous_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) {t N : ℕ} (h : ∀ j ∈ s, isShiftedHomogeneous (f j) t N) :
    isShiftedHomogeneous (∑ j ∈ s, f j) t N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isShiftedHomogeneous_zero (σ := σ) t N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isShiftedHomogeneous_add (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isShiftedHomogeneous_nsmul (n : ℕ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : isShiftedHomogeneous p t N) : isShiftedHomogeneous (n • p) t N := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]; exact fun μ h => hp μ (MvPolynomial.support_smul h)

theorem isShiftedHomogeneous_mul {p q : MvPolynomial σ ℂ} {t₁ N₁ t₂ N₂ : ℕ} (hp : isShiftedHomogeneous p t₁ N₁) (hq : isShiftedHomogeneous q t₂ N₂) :
    isShiftedHomogeneous (p * q) (t₁ + t₂) (N₁ + N₂) := fun μ h => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q h)
  have h1 := hp a ha; have h2 := hq b hb; rw [map_add]; omega

theorem isShiftedHomogeneous_reindex {p : MvPolynomial σ ℂ} {t N t' N' : ℕ} (hp : isShiftedHomogeneous p t N) (h : ∀ s, s + t = N → s + t' = N') :
    isShiftedHomogeneous p t' N' := fun μ hμ => h _ (hp μ hμ)

theorem add_single_mem_support_of_pderiv2 (i : σ) (p : MvPolynomial σ ℂ) (ν : σ →₀ ℕ) (h : ν ∈ (pderiv i p).support) :
    ν + Finsupp.single i 1 ∈ p.support := by
  rw [MvPolynomial.mem_support_iff, pderiv_eq_sum_monomial, MvPolynomial.coeff_sum] at h
  obtain ⟨α, hα, hSummandNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_monomial] at hSummandNeZero
  split_ifs at hSummandNeZero with he
  · have h1 : α i ≠ 0 := by intro h0; apply hSummandNeZero; simp [h0]
    have h2 : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1)
    rw [← he, tsub_add_cancel_of_le h2]; exact hα
  · exact absurd rfl hSummandNeZero

theorem isShiftedHomogeneous_pderiv (i : σ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : isShiftedHomogeneous p t N) : isShiftedHomogeneous (pderiv i p) (t + 1) N :=
  fun ν h => by
  have := hp _ (add_single_mem_support_of_pderiv2 i p ν h); rw [map_add, Finsupp.degree_single] at this; omega

theorem isShiftedHomogeneous_of_isHomogeneous (p : MvPolynomial σ ℂ) (D : ℕ) (h : p.IsHomogeneous D) : isShiftedHomogeneous p 0 D := by
  intro μ hμ
  have := h (MvPolynomial.mem_support_iff.mp hμ)
  rw [add_zero, Finsupp.degree_eq_weight_one]; exact this

def coeffsIn (S : Subring ℂ) (p : MvPolynomial σ ℂ) : Prop := ∀ μ, p.coeff μ ∈ S

theorem coeffsIn_add {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coeffsIn S p) (hq : coeffsIn S q) : coeffsIn S (p + q) :=
  fun μ => by rw [MvPolynomial.coeff_add]; exact add_mem (hp μ) (hq μ)

theorem coeffsIn_sub {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coeffsIn S p) (hq : coeffsIn S q) : coeffsIn S (p - q) :=
  fun μ => by rw [coeff_sub]; exact sub_mem (hp μ) (hq μ)

theorem coeffsIn_mul {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coeffsIn S p) (hq : coeffsIn S q) : coeffsIn S (p * q) :=
  fun μ => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem coeffsIn_sum {S : Subring ℂ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (h : ∀ j ∈ s, coeffsIn S (f j)) :
    coeffsIn S (∑ j ∈ s, f j) := fun μ => by
  rw [coeff_sum]; exact sum_mem fun j hj => h j hj μ

theorem coeffsIn_nsmul {S : Subring ℂ} (n : ℕ) {p : MvPolynomial σ ℂ} (hp : coeffsIn S p) : coeffsIn S (n • p) := fun μ => by
  rw [← Nat.cast_smul_eq_nsmul ℂ, coeff_smul, smul_eq_mul]; exact mul_mem (natCast_mem S n) (hp μ)

theorem coeffsIn_pderiv {S : Subring ℂ} (i : σ) {p : MvPolynomial σ ℂ} (hp : coeffsIn S p) : coeffsIn S (pderiv i p) :=
  fun μ => by
  rw [pderiv_eq_sum_monomial, coeff_sum]
  refine sum_mem fun α _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact mul_mem (hp α) (natCast_mem S _)
  · exact zero_mem S

theorem derivation_aeval_eq_pderiv_mul {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (D : Derivation ℂ R R) (i : σ) (u : R)
    (hD : ∀ j, D (x j) = if j = i then u else 0) (p : MvPolynomial σ ℂ) :
    D (aeval x p) = aeval x (pderiv i p) * u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p j hp =>
    have e1 : D (aeval x (p * X j)) = aeval x p * D (x j) + x j * D (aeval x p) := by
      rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [e1, e2, hp, hD, pderiv_X]
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; simp only [Pi.single_eq_same, map_add, map_mul, map_one, aeval_X]; ring
    · rw [if_neg h]; simp only [Pi.single_eq_of_ne h, map_add, map_mul, map_zero, aeval_X]; ring

theorem norm_prod_pow_le_norm_pow_degree [Fintype σ] (z : σ → ℂ) (α : σ →₀ ℕ) : ‖∏ i ∈ α.support, z i ^ α i‖ ≤ ‖z‖ ^ α.degree := by
  rw [norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _

theorem norm_aeval_mul_pow_le_conjCoeffNorm [Fintype σ] {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (p : MvPolynomial σ ℂ) (t N : ℕ) (hp : isShiftedHomogeneous p t N) :
    ‖χ (aeval x p)‖ * ‖χ ∘ x‖ ^ t ≤ conjCoeffNorm τ p * ‖χ ∘ x‖ ^ N := by
  have e : conjCoeffNorm τ p * ‖χ ∘ x‖ ^ N = ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖ * ‖χ ∘ x‖ ^ N := by
    unfold conjCoeffNorm; rw [Finset.sum_mul]
  rw [e]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [aeval_monomial, map_mul, hχ, Finsupp.prod, map_prod, norm_mul, mul_assoc, ← hp μ hμ, pow_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  simp only [map_pow]
  exact norm_prod_pow_le_norm_pow_degree (χ ∘ x) μ

theorem sum_count_eq_length [Fintype σ] (l : List σ) : ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem factorial_length_le_card_pow_mul_prod [Fintype σ] (l : List σ) :
    l.length.factorial ≤ Fintype.card σ ^ l.length * ∏ i, (l.count i).factorial := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset σ) (fun i => l.count i)
  rw [sum_count_eq_length] at h1
  have h2 : Nat.multinomial Finset.univ (fun i => l.count i) ≤ Fintype.card σ ^ l.length := by
    have h3 := Finset.sum_pow_eq_sum_piAntidiag (R := ℕ) (Finset.univ : Finset σ) (fun _ => 1) l.length
    simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    rw [h3]
    exact Finset.single_le_sum (f := fun k => Nat.multinomial Finset.univ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_piAntidiag.mpr ⟨sum_count_eq_length l, fun i _ => Finset.mem_univ i⟩)
  rw [← h1, mul_comm]; exact Nat.mul_le_mul_right _ h2

theorem card_support_le_of_shifted_homogeneous [Fintype σ] (p : MvPolynomial σ ℂ) (D : ℕ) (hp : isShiftedHomogeneous p 0 D) :
    p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  have : p.support.card ≤ (Finset.univ : Finset (σ → Fin (D + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun μ i => ⟨min (μ i) D, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      (by intro a _; simp) ?_
    intro μ hμ ν hν h
    ext i
    have h1 : min (μ i) D = min (ν i) D := congrArg Fin.val (congrFun h i)
    have hMuLeD : μ i ≤ D := (Finsupp.le_degree i μ).trans (by have := hp μ hμ; omega)
    have hNuLeD : ν i ≤ D := (Finsupp.le_degree i ν).trans (by have := hp ν hν; omega)
    rwa [min_eq_left hMuLeD, min_eq_left hNuLeD] at h1
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

end

theorem pow_div_le_exp_of_factorial_bound (n k F e : ℕ) (β L T : ℝ) (hF : 0 < F) (hFactorialLe5 : (n.factorial : ℝ) ≤ (e + 1 : ℝ) ^ n * F)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hT : 1 ≤ T) (hq : β * (e + 1) * Real.exp 1 ≤ Real.exp T) :
    (β * (k + n + L)) ^ n / F ≤ Real.exp (L + (k + n) * T) := by
  have hx : 0 ≤ (k + n + L : ℝ) := by positivity
  have h1 : (k + n + L : ℝ) ^ n ≤ Real.exp (k + n + L) * n.factorial := by
    have := Real.pow_div_factorial_le_exp _ hx n
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_iff₀ (by exact_mod_cast hF)]
  calc (β * (k + n + L)) ^ n = β ^ n * (k + n + L) ^ n := mul_pow _ _ _
    _ ≤ β ^ n * (Real.exp (k + n + L) * n.factorial) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ n)
    _ ≤ β ^ n * (Real.exp (k + n + L) * ((e + 1) ^ n * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFactorialLe5 (Real.exp_pos _).le) (pow_nonneg hβ n)
    _ = (β * (e + 1) * Real.exp 1) ^ n * Real.exp (k + L) * F := by
        rw [mul_pow, mul_pow, show (k + n + L : ℝ) = n * 1 + (k + L) by ring, Real.exp_add, Real.exp_nat_mul]; ring
    _ ≤ Real.exp T ^ n * Real.exp (k + L) * F := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hq n
    _ = Real.exp (n * T + (k + L)) * F := by rw [Real.exp_add (n * T) (k + L), Real.exp_nat_mul]
    _ ≤ Real.exp (L + (k + n) * T) * F := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hT)]

theorem derivative_growth_le_exp_pow (e d : ℕ) (Y amp : ℝ) (hY : (d + 2 : ℝ) ≤ Y) (hANonneg8 : 0 ≤ amp) (hA : amp ≤ (d + 2 : ℝ) ^ (e + 1)) :
    ((2 * d + 1) * (amp * Real.exp Y) + 1) * (e + 1) * Real.exp 1 ≤ Real.exp (Y ^ (2 * e + 5)) := by
  set E := Real.exp Y with hE
  have hTwoLeY : (2 : ℝ) ≤ Y := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hYE : Y + 1 ≤ E := Real.add_one_le_exp Y
  have hTwoLeE : (2 : ℝ) ≤ E := by linarith
  have hENonneg : 0 ≤ E := by linarith
  have he1 : Real.exp 1 ≤ E := Real.exp_le_exp.mpr (by linarith)
  have heSuccLePow : (e + 1 : ℝ) ≤ E ^ e := by
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    have h2 : ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) hTwoLeE e)
  have hYPowMulENonneg : 0 ≤ Y ^ (e + 1) * E := by positivity
  have hB : (2 * d + 1) * (amp * E) + 1 ≤ 2 * Y ^ (e + 2) * E := by
    have h1 : amp * E ≤ Y ^ (e + 1) * E :=
      mul_le_mul_of_nonneg_right (hA.trans (pow_le_pow_left₀ (by positivity) hY _)) hENonneg
    have h2 : 1 ≤ Y ^ (e + 1) * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    have h3 : (2 * d + 2 : ℝ) ≤ 2 * Y := by linarith
    calc (2 * d + 1) * (amp * E) + 1 ≤ (2 * d + 1) * (Y ^ (e + 1) * E) + Y ^ (e + 1) * E :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      _ = (2 * d + 2) * (Y ^ (e + 1) * E) := by ring
      _ ≤ 2 * Y * (Y ^ (e + 1) * E) := mul_le_mul_of_nonneg_right h3 hYPowMulENonneg
      _ = 2 * Y ^ (e + 2) * E := by ring
  have hYPowLeEPow : Y ^ (e + 2) ≤ E ^ (e + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hExponentMulYLeYPow : ((2 * e + 5 : ℕ) : ℝ) * Y ≤ Y ^ (2 * e + 5) := by
    have h1 : 2 * e + 5 ≤ 2 ^ (2 * e + 4) := Nat.lt_two_pow_self
    have h2 : ((2 * e + 5 : ℕ) : ℝ) ≤ ((2 ^ (2 * e + 4) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    have h3 : (2 : ℝ) ^ (2 * e + 4) ≤ Y ^ (2 * e + 4) := pow_le_pow_left₀ (by norm_num) hTwoLeY _
    rw [pow_succ]
    nlinarith
  calc ((2 * d + 1) * (amp * E) + 1) * (e + 1) * Real.exp 1 ≤ (2 * Y ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul (mul_le_mul hB heSuccLePow (by positivity) (by positivity)) he1 (Real.exp_pos _).le (by positivity)
    _ ≤ (E * E ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hENonneg
        exact mul_le_mul_of_nonneg_right (mul_le_mul hTwoLeE hYPowLeEPow (by positivity) hENonneg) hENonneg
    _ = E ^ (2 * e + 5) := by ring
    _ = Real.exp (((2 * e + 5 : ℕ) : ℝ) * Y) := by rw [hE, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Y ^ (2 * e + 5)) := Real.exp_le_exp.mpr hExponentMulYLeYPow

theorem exists_conj_norm_bound_of_algebraic (z : ℂ) (hz : IsIntegral ℚ z) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ B := by
  have hn : ∀ a ∈ ((minpoly ℚ z).aroots ℂ).map (‖·‖), (0 : ℝ) ≤ a := by
    intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact norm_nonneg _
  refine ⟨(((minpoly ℚ z).aroots ℂ).map (‖·‖)).sum, Multiset.sum_nonneg hn, fun τ => ?_⟩
  have hr : τ z ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hz, ?_⟩
    have := Polynomial.aeval_algHom_apply (τ.toRingHom.toRatAlgHom) z (minpoly ℚ z)
    rw [minpoly.aeval, map_zero] at this
    exact this
  exact Multiset.single_le_sum hn _ (Multiset.mem_map_of_mem _ hr)

theorem exists_conjCoeffNorm_bound_of_algebraic {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ) (hq : ∀ μ, IsIntegral ℚ (q.coeff μ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ ≃+* ℂ, conjCoeffNorm τ q ≤ M := by
  choose B hB0 hB using fun μ => exists_conj_norm_bound_of_algebraic (q.coeff μ) (hq μ)
  exact ⟨∑ μ ∈ q.support, B μ, Finset.sum_nonneg fun μ _ => hB0 μ,
    fun τ => by unfold conjCoeffNorm; exact Finset.sum_le_sum fun μ _ => hB μ τ⟩

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

def basisCombination4 (x : σ → R) (φ : Fin m → R) (P : Fin m → MvPolynomial σ ℂ) : R := ∑ b, aeval x (P b) * φ b

def derivCoeffStep (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (i : σ) (n : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) : Fin m → MvPolynomial σ ℂ :=
  fun b => pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b - n • (pderiv i 𝔇 * P b)

def iteratedDerivCoeffs (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (P₀ : Fin m → MvPolynomial σ ℂ) :
    List σ → Fin m → MvPolynomial σ ℂ
  | [] => P₀
  | i :: l => derivCoeffStep 𝔇 Q i l.length (iteratedDerivCoeffs 𝔇 Q P₀ l)

def coeffVectorNorm (τ : ℂ ≃+* ℂ) (P : Fin m → MvPolynomial σ ℂ) : ℝ := ∑ b, conjCoeffNorm τ (P b)

theorem basisCombination_derivCoeffStep (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = basisCombination4 x φ (Q i a)) (i : σ) (n : ℕ) (P : Fin m → MvPolynomial σ ℂ) :
    basisCombination4 x φ (derivCoeffStep 𝔇 Q i n P) = δ i (basisCombination4 x φ P) - ((n : R) * aeval x (pderiv i 𝔇)) * basisCombination4 x φ P := by
  have hD : ∀ j, δ i (x j) = if j = i then aeval x 𝔇 else 0 := by
    intro j; split_ifs with h
    · subst h; exact hxi j
    · exact hxl i j h
  have hc := derivation_aeval_eq_pderiv_mul x (δ i) i (aeval x 𝔇) hD
  have h1 : δ i (basisCombination4 x φ P) = ∑ b, aeval x (pderiv i (P b) * 𝔇) * φ b + ∑ b, aeval x (∑ a, P a * Q i a b) * φ b := by
    have e1 : δ i (basisCombination4 x φ P) = ∑ b, (aeval x (P b) * basisCombination4 x φ (Q i b) + φ b * (aeval x (pderiv i (P b)) * aeval x 𝔇)) := by
      unfold basisCombination4
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, hQ]
      rfl
    rw [e1, Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    · unfold basisCombination4
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
  have h2 : ((n : R) * aeval x (pderiv i 𝔇)) * basisCombination4 x φ P = ∑ b, aeval x (n • (pderiv i 𝔇 * P b)) * φ b := by
    unfold basisCombination4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_nsmul, map_mul, nsmul_eq_mul]; ring
  rw [h1, h2]
  unfold basisCombination4 derivCoeffStep
  simp only [map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem basisCombination_iteratedDerivCoeffs (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = basisCombination4 x φ (Q i a)) (P₀ : Fin m → MvPolynomial σ ℂ) (l : List σ) :
    basisCombination4 x φ (iteratedDerivCoeffs 𝔇 Q P₀ l) = iteratedDerivation3 x δ 𝔇 l (basisCombination4 x φ P₀) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [iteratedDerivCoeffs, basisCombination_derivCoeffStep x δ 𝔇 φ Q hxi hxl hQ, ih]
    simp only [iteratedDerivation3, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl

theorem isShiftedHomogeneous_derivCoeffStep (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (hBaseDegree : isShiftedHomogeneous 𝔇 0 (d + 1)) (hQDegree : ∀ i a b, isShiftedHomogeneous (Q i a b) (κ b) (κ a + d)) (i : σ) (n N : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, isShiftedHomogeneous (P b) (κ b) N) (b : Fin m) :
    isShiftedHomogeneous (derivCoeffStep 𝔇 Q i n P b) (κ b) (N + d) := by
  unfold derivCoeffStep
  refine isShiftedHomogeneous_sub (isShiftedHomogeneous_add ?_ ?_) ?_
  · exact isShiftedHomogeneous_reindex (isShiftedHomogeneous_mul (isShiftedHomogeneous_pderiv i (hP b)) hBaseDegree) (fun s hs => by omega)
  · exact isShiftedHomogeneous_sum _ _ fun a _ => isShiftedHomogeneous_reindex (isShiftedHomogeneous_mul (hP a) (hQDegree i a b)) (fun s hs => by omega)
  · exact isShiftedHomogeneous_nsmul n (isShiftedHomogeneous_reindex (isShiftedHomogeneous_mul (isShiftedHomogeneous_pderiv i hBaseDegree) (hP b)) (fun s hs => by omega))

theorem isShiftedHomogeneous_iteratedDerivCoeffs (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (hBaseDegree : isShiftedHomogeneous 𝔇 0 (d + 1)) (hQDegree : ∀ i a b, isShiftedHomogeneous (Q i a b) (κ b) (κ a + d)) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, isShiftedHomogeneous (P₀ b) (κ b) k) (l : List σ) (b : Fin m) :
    isShiftedHomogeneous (iteratedDerivCoeffs 𝔇 Q P₀ l b) (κ b) (k + l.length * d) := by
  induction l generalizing b with
  | nil => simpa [iteratedDerivCoeffs] using h0 b
  | cons i l ih =>
    have e : k + (i :: l).length * d = k + l.length * d + d := by rw [List.length_cons]; ring
    rw [e]
    exact isShiftedHomogeneous_derivCoeffStep 𝔇 Q κ d hBaseDegree hQDegree i _ _ _ ih b

theorem coeffsIn_iteratedDerivCoeffs (S : Subring ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hBaseDegree : coeffsIn S 𝔇) (hQ : ∀ i a b, coeffsIn S (Q i a b)) (P₀ : Fin m → MvPolynomial σ ℂ)
    (h0 : ∀ b, coeffsIn S (P₀ b)) (l : List σ) (b : Fin m) : coeffsIn S (iteratedDerivCoeffs 𝔇 Q P₀ l b) := by
  induction l generalizing b with
  | nil => exact h0 b
  | cons i l ih =>
    exact coeffsIn_sub (coeffsIn_add (coeffsIn_mul (coeffsIn_pderiv i (ih b)) hBaseDegree)
      (coeffsIn_sum _ _ fun a _ => coeffsIn_mul (ih a) (hQ i a b))) (coeffsIn_nsmul _ (coeffsIn_mul (coeffsIn_pderiv i hBaseDegree) (ih b)))

theorem coeffVectorNorm_derivCoeffStep_le (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (hBaseDegree : isShiftedHomogeneous 𝔇 0 (d + 1)) (hA : conjCoeffNorm τ 𝔇 ≤ A) (i : σ) (hL : ∀ a, ∑ b, conjCoeffNorm τ (Q i a b) ≤ L)
    (n N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, isShiftedHomogeneous (P b) (κ b) N) :
    coeffVectorNorm τ (derivCoeffStep 𝔇 Q i n P) ≤ (N * A + L + n * ((d + 1) * A)) * coeffVectorNorm τ P := by
  have hSupportDegreeLeN : ∀ b, ∀ μ ∈ (P b).support, μ.degree ≤ N := fun b μ hμ => by have := hP b μ hμ; omega
  have hSupportDegree : ∀ μ ∈ 𝔇.support, μ.degree ≤ d + 1 := fun μ hμ => by have := hBaseDegree μ hμ; omega
  have hANonneg8 : 0 ≤ A := (conjCoeffNorm_nonneg τ 𝔇).trans hA
  have hpd : conjCoeffNorm τ (pderiv i 𝔇) ≤ (d + 1) * A := by
    refine (conjCoeffNorm_pderiv_le τ i 𝔇 (d + 1) hSupportDegree).trans ?_
    push_cast; exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hb : ∀ b, conjCoeffNorm τ (derivCoeffStep 𝔇 Q i n P b) ≤
      (N * A + n * ((d + 1) * A)) * conjCoeffNorm τ (P b) + ∑ a, conjCoeffNorm τ (P a) * conjCoeffNorm τ (Q i a b) := by
    intro b
    unfold derivCoeffStep
    have t1 : conjCoeffNorm τ (pderiv i (P b) * 𝔇) ≤ N * conjCoeffNorm τ (P b) * A :=
      (conjCoeffNorm_mul_le τ _ _).trans (mul_le_mul (conjCoeffNorm_pderiv_le τ i (P b) N (hSupportDegreeLeN b)) hA (conjCoeffNorm_nonneg τ 𝔇)
        (mul_nonneg (Nat.cast_nonneg _) (conjCoeffNorm_nonneg τ _)))
    have t2 : conjCoeffNorm τ (∑ a, P a * Q i a b) ≤ ∑ a, conjCoeffNorm τ (P a) * conjCoeffNorm τ (Q i a b) :=
      (conjCoeffNorm_sum_le τ _ _).trans (Finset.sum_le_sum fun a _ => conjCoeffNorm_mul_le τ _ _)
    have hSmulDerivProductBound : conjCoeffNorm τ (n • (pderiv i 𝔇 * P b)) ≤ n * ((d + 1) * A * conjCoeffNorm τ (P b)) :=
      (conjCoeffNorm_nsmul_le τ n _).trans (mul_le_mul_of_nonneg_left ((conjCoeffNorm_mul_le τ _ _).trans
        (mul_le_mul_of_nonneg_right hpd (conjCoeffNorm_nonneg τ _))) (Nat.cast_nonneg n))
    have hSubBound := conjCoeffNorm_sub_le τ (pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b) (n • (pderiv i 𝔇 * P b))
    have hAddBound := conjCoeffNorm_add_le τ (pderiv i (P b) * 𝔇) (∑ a, P a * Q i a b)
    calc _ ≤ N * conjCoeffNorm τ (P b) * A + ∑ a, conjCoeffNorm τ (P a) * conjCoeffNorm τ (Q i a b) + n * ((d + 1) * A * conjCoeffNorm τ (P b)) := by
          linarith
      _ = _ := by ring
  unfold coeffVectorNorm
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have : ∑ a, ∑ b, conjCoeffNorm τ (P a) * conjCoeffNorm τ (Q i a b) ≤ L * ∑ a, conjCoeffNorm τ (P a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL a) (conjCoeffNorm_nonneg τ _)
  nlinarith [this]

theorem coeffVectorNorm_iteratedDerivCoeffs_le (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (hBaseDegree : isShiftedHomogeneous 𝔇 0 (d + 1)) (hQDegree : ∀ i a b, isShiftedHomogeneous (Q i a b) (κ b) (κ a + d))
    (hA : conjCoeffNorm τ 𝔇 ≤ A) (hL : ∀ i a, ∑ b, conjCoeffNorm τ (Q i a b) ≤ L) (hLNonneg17 : 0 ≤ L) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, isShiftedHomogeneous (P₀ b) (κ b) k) (l : List σ) :
    coeffVectorNorm τ (iteratedDerivCoeffs 𝔇 Q P₀ l) ≤ (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * coeffVectorNorm τ P₀ := by
  have hANonneg8 : 0 ≤ A := (conjCoeffNorm_nonneg τ 𝔇).trans hA
  have hCoefNonneg : 0 ≤ (2 * d + 1) * A + 1 := by positivity
  induction l with
  | nil => simp [iteratedDerivCoeffs]
  | cons i l ih =>
    have hs := coeffVectorNorm_derivCoeffStep_le τ 𝔇 Q κ d A L hBaseDegree hA i (hL i) l.length (k + l.length * d) (iteratedDerivCoeffs 𝔇 Q P₀ l)
      (isShiftedHomogeneous_iteratedDerivCoeffs 𝔇 Q κ d hBaseDegree hQDegree k P₀ h0 l)
    have hIterateSumNonneg : 0 ≤ coeffVectorNorm τ (iteratedDerivCoeffs 𝔇 Q P₀ l) := Finset.sum_nonneg fun _ _ => conjCoeffNorm_nonneg τ _
    have hr0 : 0 ≤ coeffVectorNorm τ P₀ := Finset.sum_nonneg fun _ _ => conjCoeffNorm_nonneg τ _
    have hf : ((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A) ≤
        ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) := by
      have key : ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) - (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A))
          = 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by push_cast; ring
      have : 0 ≤ 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by positivity
      linarith
    have hLengthPowBound : (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length ≤
        (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hCoefNonneg) _
    simp only [iteratedDerivCoeffs, List.length_cons]
    push_cast
    calc coeffVectorNorm τ (derivCoeffStep 𝔇 Q i l.length (iteratedDerivCoeffs 𝔇 Q P₀ l))
        ≤ (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A)) * coeffVectorNorm τ (iteratedDerivCoeffs 𝔇 Q P₀ l) := hs
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * coeffVectorNorm τ P₀) :=
          mul_le_mul hf ih hIterateSumNonneg (by positivity)
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length * coeffVectorNorm τ P₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLengthPowBound hr0) (by positivity)
      _ = _ := by ring

theorem aeval_monomial_mul_eq_smul (x : σ → R) (μ : σ →₀ ℕ) (c : ℂ) (r : R) :
    aeval x (monomial μ c) * r = c • (aeval x (monomial μ (1 : ℂ)) * r) := by
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, Algebra.smul_def, mul_assoc]

theorem boundedRepresentation_basisCombination (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (K : Set ℂ) (hSK : ∀ c ∈ S, c ∈ K)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, isShiftedHomogeneous (P b) (κ b) N) (hS : ∀ b, coeffsIn S (P b)) :
    BoundedRepresentation x φ κ K N (basisCombination4 x φ P) := by
  unfold BoundedRepresentation basisCombination4
  refine AddSubmonoid.sum_mem _ fun b _ => ?_
  rw [(P b).as_sum, map_sum, Finset.sum_mul]
  refine AddSubmonoid.sum_mem _ fun μ hμ => AddSubmonoid.subset_closure
    ⟨(P b).coeff μ, hSK _ (hS b μ), aeval x (monomial μ (1 : ℂ)) * φ b, ⟨b, μ, hP b μ hμ, rfl⟩, aeval_monomial_mul_eq_smul x μ _ _⟩

theorem exists_coeffs_of_boundedRepresentation (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (N : ℕ) (r : R)
    (h : BoundedRepresentation x φ κ (S : Set ℂ) N r) :
    ∃ P : Fin m → MvPolynomial σ ℂ, r = basisCombination4 x φ P ∧ (∀ b, isShiftedHomogeneous (P b) (κ b) N) ∧ ∀ b, coeffsIn S (P b) := by
  unfold BoundedRepresentation at h
  induction h using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨c, hc, g, ⟨a, μ, hμ, rfl⟩, rfl⟩ := hu
    refine ⟨Pi.single a (monomial μ c), ?_, ?_, ?_⟩
    · unfold basisCombination4
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
      exact (aeval_monomial_mul_eq_smul x μ c (φ a)).symm
    · intro b
      by_cases hb : b = a
      · subst hb
        intro ν hν
        rw [Pi.single_eq_same] at hν
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
        exact hμ
      · rw [Pi.single_eq_of_ne hb]; exact isShiftedHomogeneous_zero _ _
    · intro b ν
      by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same, coeff_monomial]
        split_ifs
        · exact hc
        · exact zero_mem S
      · rw [Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem S
  | zero =>
    exact ⟨0, by simp [basisCombination4], fun b => isShiftedHomogeneous_zero _ _, fun b μ => by simp [zero_mem]⟩
  | add u v _ _ hu hWitness =>
    obtain ⟨P, rfl, hP1, hP2⟩ := hu
    obtain ⟨P', rfl, hPPrimeFirst, hPPrimeSecond⟩ := hWitness
    refine ⟨P + P', ?_, fun b => isShiftedHomogeneous_add (hP1 b) (hPPrimeFirst b), fun b => coeffsIn_add (hP2 b) (hPPrimeSecond b)⟩
    simp only [basisCombination4, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem norm_basisCombination_le (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (C₀ : ℝ) (hφ : ∀ b, ‖χ (φ b)‖ ≤ Real.exp C₀ * ‖χ ∘ x‖ ^ κ b)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, isShiftedHomogeneous (P b) (κ b) N) :
    ‖χ (basisCombination4 x φ P)‖ ≤ Real.exp C₀ * coeffVectorNorm τ P * ‖χ ∘ x‖ ^ N := by
  unfold basisCombination4 coeffVectorNorm
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [map_mul, norm_mul]
  calc ‖χ (aeval x (P b))‖ * ‖χ (φ b)‖ ≤ ‖χ (aeval x (P b))‖ * (Real.exp C₀ * ‖χ ∘ x‖ ^ κ b) :=
        mul_le_mul_of_nonneg_left (hφ b) (norm_nonneg _)
    _ = Real.exp C₀ * (‖χ (aeval x (P b))‖ * ‖χ ∘ x‖ ^ κ b) := by ring
    _ ≤ Real.exp C₀ * (conjCoeffNorm τ (P b) * ‖χ ∘ x‖ ^ N) :=
        mul_le_mul_of_nonneg_left (norm_aeval_mul_pow_le_conjCoeffNorm x τ χ hχ (P b) (κ b) N (hP b)) (Real.exp_pos _).le
    _ = _ := by ring

end

theorem degree_bound_holds3 : transcendentalRatioDiscVariation := by
  intro e
  refine ⟨2 * e + 5, ?_⟩
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ hKappa hY
  obtain ⟨-, -, -, hDerivative, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (hDerivative i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (hDerivative i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = basisCombination4 x φ P ∧
      (∀ b, isShiftedHomogeneous (P b) (κ b) (κ a + d)) ∧ ∀ b, coeffsIn algebraicSubring (P b) :=
    fun i a => exists_coeffs_of_boundedRepresentation x φ κ algebraicSubring (κ a + d) _ ((hφ a).2 i)
  choose Q hQ hQDegree hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M hAtlasBound hM using fun i a b => exists_conjCoeffNorm_bound_of_algebraic (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have hLNonneg17 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hAtlasBound i a b
  have hL : ∀ τ i a, ∑ b, conjCoeffNorm τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => hAtlasBound i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => hAtlasBound i' a' b) (Finset.mem_univ i)))
  have hDegreeRange : isShiftedHomogeneous 𝔇 0 (d + 1) := isShiftedHomogeneous_of_isHomogeneous 𝔇 (d + 1) hh
  have hSupportCardNonneg : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, conjCoeffNorm τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold conjCoeffNorm
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (hKappa μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSupportCardBound : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := card_support_le_of_shifted_homogeneous 𝔇 (d + 1) hDegreeRange
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have hIntegralOnSf : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (hKappa μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => hIntegralOnSf z hz
  let coeffRing : Subring ℂ := K.toSubalgebra.toSubring
  have hDCoeffsMem : coeffsIn coeffRing 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem coeffRing
  have hQCoeffsMem : ∀ i a b, coeffsIn coeffRing (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem coeffRing
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have hInitialEvalEq : basisCombination4 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold basisCombination4
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, isShiftedHomogeneous (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact isShiftedHomogeneous_zero _ _
  have hInitialCoeffsMem : ∀ b, coeffsIn coeffRing (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem coeffRing
      · exact zero_mem coeffRing
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem coeffRing
  have hIteratedDerivativeEq := basisCombination_iteratedDerivCoeffs x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [hInitialEvalEq] at hIteratedDerivativeEq
  have hIterateDegreeBound := isShiftedHomogeneous_iteratedDerivCoeffs 𝔇 Q κ d hDegreeRange hQDegree k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← hIteratedDerivativeEq]
    exact boundedRepresentation_basisCombination x φ κ coeffRing K (fun c hc => hc) _ _ hIterateDegreeBound (coeffsIn_iteratedDerivCoeffs coeffRing 𝔇 Q hDCoeffsMem hQCoeffsMem P₀ hInitialCoeffsMem l)
  · intro τ χ hχ
    have hr0 : coeffVectorNorm τ P₀ ≤ 1 := by
      unfold coeffVectorNorm
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, conjCoeffNorm_zero])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (conjCoeffNorm_monomial_le τ μ 1).trans (by simp)
    have hIterateNormBound := coeffVectorNorm_iteratedDerivCoeffs_le τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L hDegreeRange hQDegree (hA τ) (hL τ) hLNonneg17 k P₀ h0 l
    have hb := norm_basisCombination_le x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ hIterateDegreeBound
    have hCoefNonneg : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg hSupportCardNonneg (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < multinomialDenom l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have hFactorialLe5 : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (multinomialDenom l : ℕ) := by
      have := factorial_length_le_card_pow_mul_prod l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := derivative_growth_le_exp_pow e d Y _ hY hSupportCardNonneg hSupportCardBound
    have hArithmeticBound := pow_div_le_exp_of_factorial_bound l.length k (multinomialDenom l) e _ L (Y ^ (2 * e + 5)) hF hFactorialLe5 hCoefNonneg hLNonneg17 hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (multinomialDenom l : ℂ))‖ = 1 / (multinomialDenom l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold normalizedDerivative2
    rw [Algebra.smul_def, map_mul, hχ, ← hIteratedDerivativeEq, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (multinomialDenom l : ℝ) * ‖χ (basisCombination4 x φ (iteratedDerivCoeffs 𝔇 Q P₀ l))‖
        ≤ 1 / (multinomialDenom l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hIterateNormBound.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / multinomialDenom l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hArithmeticBound (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring

end PureShimura2.Auxiliary56
