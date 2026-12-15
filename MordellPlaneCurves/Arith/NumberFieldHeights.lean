import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Number-Field House Norms and Determinant Bounds for Bivariate Polynomials

Reading edition of project 11, `P.M94190` (lines 1–298).
Develops house and log-house inequalities over a number field `F` and its ring of integers
`𝓞 F`, defines `integralBivariateHouseNorm` on `(𝓞 F)[X₀, X₁]` and `houseLength` on `F[X₀, X₁]`,
proves subadditivity, submultiplicativity, support-cardinality bounds, determinant house bounds
(`house_det_le`), and norm divisibility (`dvd_algebraNorm`).

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField

-- Project 11 · P.M94190 · lines 9–42
section

variable {F : Type} [Field F] [NumberField F]

-- w517661
private theorem house_neg (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

/-- Nonnegativity of `house` on algebraic integers. (`w315641`) -/
theorem house_coe_nonneg (x : 𝓞 F) : 0 ≤ house (x : F) :=
  house_nonneg _

/-- Triangle inequality for `house` on `𝓞 F`. (`w643845`) -/
theorem house_coe_add_le (x y : 𝓞 F) :
    house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  push_cast
  exact house_add_le _ _

/-- Submultiplicativity of `house` on `𝓞 F`. (`w882271`) -/
theorem house_coe_mul_le (x y : 𝓞 F) :
    house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  push_cast
  exact house_mul_le _ _

/-- Negation invariance of `house` on `𝓞 F`. (`w351187`) -/
theorem house_coe_neg (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  push_cast
  exact house_neg _

/-- `house (0 : F) = 0`. (`w016771`) -/
theorem house_zero : house (0 : F) = 0 := by
  simp [house]

/-- `house (1 : F) = 1`. (`w171628`) -/
theorem house_one : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

end

-- Project 11 · P.M94190 · lines 44–57
section

/-- Difference bound for `house`. (`w842730`) -/
theorem house_sub_le {F : Type} [Field F] [NumberField F] (u v : F) :
    house (u - v) ≤ house u + house v := by
  simpa only [sub_eq_add_neg, house_neg] using house_add_le u (-v)

/-- Finite sum bound for `house` on `𝓞 F`. (`w605448`) -/
theorem house_sum_le_card_mul {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι)
    (f : ι → 𝓞 F) {B : ℝ} (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  push_cast
  refine (house_sum_le_sum_house _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ B h

end

-- Project 11 · P.M94190 · lines 59–296
section

variable {F : Type} [Field F] [NumberField F]

/-- `house (n : F) = n` for natural numbers `n`. (`w773364`) -/
theorem house_natCast (n : ℕ) : house (n : F) = n := by
  simpa using house_intCast (K := F) n

/-- If `house x ≤ 1`, then `Real.log (max 1 (house x)) = 0`. (`w140253`) -/
theorem logHouse_eq_zero_of_le_one {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

/-- Extract `x ≤ Real.exp L` from `Real.log (max 1 x) ≤ L`. (`w267072`) -/
theorem le_exp_of_log_max_le {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

/-- Convert `house x ≤ Real.exp B` with `0 ≤ B` into `Real.log (max 1 (house x)) ≤ B`. (`w970215`) -/
theorem logHouse_le_of_le_exp {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hB) h)

/-- Subadditivity of log-house under multiplication. (`w133091`) -/
theorem logHouse_mul_le (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

/-- Log-house bound for finite sums. (`w044210`) -/
theorem logHouse_sum_le {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity)) ?_)
  calc house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
        refine (house_sum_le_sum_house s f).trans ?_
        simpa using Finset.sum_le_card_nsmul s _ _ fun i hi ↦ le_exp_of_log_max_le (h i hi)
    _ ≤ Real.exp s.card * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (s.card : ℝ)]
    _ = Real.exp (b + s.card) := by rw [← Real.exp_add, add_comm]

/-- Log-house bound for binary sums. (`w306361`) -/
theorem logHouse_add_le {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  simpa [Fin.sum_univ_two] using
    logHouse_sum_le Finset.univ ![x, y] hb (by simp [Fin.forall_fin_two, hx, hy])

/-- Log-house bound for natural numbers cast to `F`. (`w721728`) -/
theorem logHouse_natCast_le (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  rw [house_natCast, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp n.cast_nonneg) (by linarith [Real.add_one_le_exp (n : ℝ)])

/-- `Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0`. (`w432915`) -/
theorem logHouse_zero : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by
  simp [house_zero]

/-- Log-house bound for `(n : 𝓞 F) + 1`. (`w713205`) -/
theorem logHouse_natCast_add_one_le (n : ℕ) :
    Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  simpa using logHouse_natCast_le (F := F) (n + 1)

/-- Sum of coefficient houses for a bivariate polynomial over `𝓞 F`. (`w076739`) -/
def integralBivariateHouseNorm (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

/-- Nonnegativity of `integralBivariateHouseNorm`. (`w392043`) -/
theorem integral_house_norm_nonneg (p : MvPolynomial (Fin 2) (𝓞 F)) :
    0 ≤ integralBivariateHouseNorm p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

/-- Express `integralBivariateHouseNorm p` as a sum over any superset of `p.support`. (`w787258`) -/
theorem integral_house_norm_eq_sum_of_subset (p : MvPolynomial (Fin 2) (𝓞 F))
    {s : Finset (Fin 2 →₀ ℕ)} (hs : p.support ⊆ s) :
    integralBivariateHouseNorm p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  simp [house_zero]

/-- Each coefficient house is bounded by `integralBivariateHouseNorm`. (`w065331`) -/
theorem house_coeff_le_integral_house_norm (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ integralBivariateHouseNorm p := by
  rw [integral_house_norm_eq_sum_of_subset p (Finset.subset_insert m p.support)]
  exact Finset.single_le_sum (f := fun m ↦ house ((p.coeff m : 𝓞 F) : F))
    (fun _ _ ↦ house_nonneg _) (Finset.mem_insert_self m _)

/-- `integralBivariateHouseNorm 0 = 0`. (`w445239`) -/
theorem integral_house_norm_zero :
    integralBivariateHouseNorm (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [integralBivariateHouseNorm]

/-- `integralBivariateHouseNorm` of a monomial equals the house of its coefficient. (`w675124`) -/
theorem integral_house_norm_monomial (m : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    integralBivariateHouseNorm (MvPolynomial.monomial m c) = house (c : F) := by
  rw [integral_house_norm_eq_sum_of_subset _ MvPolynomial.support_monomial_subset,
    Finset.sum_singleton]
  simp

/-- `integralBivariateHouseNorm 1 ≤ 1`. (`w156286`) -/
theorem integral_house_norm_one_le :
    integralBivariateHouseNorm (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, integral_house_norm_monomial]
  simp [house_one]

/-- Subadditivity of `integralBivariateHouseNorm`. (`w068304`) -/
theorem integral_house_norm_add_le (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    integralBivariateHouseNorm (p + q) ≤
      integralBivariateHouseNorm p + integralBivariateHouseNorm q := by
  classical
  rw [integral_house_norm_eq_sum_of_subset (p + q) MvPolynomial.support_add,
    integral_house_norm_eq_sum_of_subset p Finset.subset_union_left,
    integral_house_norm_eq_sum_of_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ by simpa using house_coe_add_le (p.coeff m) (q.coeff m)

/-- Negation invariance of `integralBivariateHouseNorm`. (`w068128`) -/
theorem integral_house_norm_neg (p : MvPolynomial (Fin 2) (𝓞 F)) :
    integralBivariateHouseNorm (-p) = integralBivariateHouseNorm p := by
  simp only [integralBivariateHouseNorm, MvPolynomial.support_neg, MvPolynomial.coeff_neg,
    house_coe_neg]

/-- Subadditivity of `integralBivariateHouseNorm` for finite sums. (`w183030`) -/
theorem integral_house_norm_sum_le {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    integralBivariateHouseNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, integralBivariateHouseNorm (f i) :=
  Finset.le_sum_of_subadditive _ integral_house_norm_zero.le integral_house_norm_add_le s f

/-- Submultiplicativity of `integralBivariateHouseNorm`. (`w498437`) -/
theorem integral_house_norm_mul_le (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    integralBivariateHouseNorm (p * q) ≤
      integralBivariateHouseNorm p * integralBivariateHouseNorm q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (integral_house_norm_sum_le _ _).trans ?_
  rw [integralBivariateHouseNorm, integralBivariateHouseNorm, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (integral_house_norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [integral_house_norm_monomial]
  exact house_coe_mul_le _ _

/-- Submultiplicativity of `integralBivariateHouseNorm` for finite products. (`w719595`) -/
theorem integral_house_norm_prod_le {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    integralBivariateHouseNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, integralBivariateHouseNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integral_house_norm_one_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (integral_house_norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (integral_house_norm_nonneg _))

/-- Scaling by a `ℤ`-unit preserves `integralBivariateHouseNorm`. (`w099944`) -/
theorem integral_house_norm_unit_smul_le (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) :
    integralBivariateHouseNorm (u • p) ≤ integralBivariateHouseNorm p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, integral_house_norm_neg]

omit [NumberField F] in
/-- A bivariate polynomial of total degree `≤ D` has at most `(D + 1) ^ 2` terms in its support. (`w776966`) -/
theorem bivariate_support_card_le (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  calc p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) fun m _ m' _ h ↦ ?_
        · have h1 := (MvPolynomial.le_totalDegree hm).trans hp
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at h1
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · ext i
          fin_cases i
          exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

/-- Upper bound on `integralBivariateHouseNorm` from degree and log-house coefficient bounds. (`w416802`) -/
theorem integral_house_norm_le_of_log_bound (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ}
    (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    integralBivariateHouseNorm p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  calc integralBivariateHouseNorm p ≤ p.support.card • Real.exp L :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ le_exp_of_log_max_le (hL m)
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast bivariate_support_card_le p hp

/-- Sum of coefficient houses for a bivariate polynomial over `F`. (`w154556`) -/
def houseLength (p : MvPolynomial (Fin 2) F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

/-- Nonnegativity of `houseLength`. (`w179942`) -/
theorem houseLength_nonneg (p : MvPolynomial (Fin 2) F) : 0 ≤ houseLength p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

/-- Express `houseLength p` as a sum over any superset of `p.support`. (`w708981`) -/
theorem houseLength_eq_sum_of_support_subset (p : MvPolynomial (Fin 2) F)
    {s : Finset (Fin 2 →₀ ℕ)} (hs : p.support ⊆ s) :
    houseLength p = ∑ e ∈ s, house (p.coeff e) := by
  refine Finset.sum_subset hs fun e _ he ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 he, house_zero]

/-- Each coefficient house is bounded by `houseLength`. (`w312155`) -/
theorem house_coeff_le_houseLength (p : MvPolynomial (Fin 2) F) (e : Fin 2 →₀ ℕ) :
    house (p.coeff e) ≤ houseLength p := by
  rw [houseLength_eq_sum_of_support_subset p (Finset.subset_insert e p.support)]
  exact Finset.single_le_sum (f := fun e ↦ house (p.coeff e)) (fun _ _ ↦ house_nonneg _)
    (Finset.mem_insert_self e _)

/-- `houseLength` of a monomial equals the house of its coefficient. (`w056548`) -/
theorem houseLength_monomial (e : Fin 2 →₀ ℕ) (c : F) :
    houseLength (MvPolynomial.monomial e c) = house c := by
  rw [houseLength_eq_sum_of_support_subset _ MvPolynomial.support_monomial_subset,
    Finset.sum_singleton]
  simp

/-- Subadditivity of `houseLength`. (`w230402`) -/
theorem houseLength_add_le (p q : MvPolynomial (Fin 2) F) :
    houseLength (p + q) ≤ houseLength p + houseLength q := by
  classical
  rw [houseLength_eq_sum_of_support_subset (p + q) MvPolynomial.support_add,
    houseLength_eq_sum_of_support_subset p Finset.subset_union_left,
    houseLength_eq_sum_of_support_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by simpa using house_add_le (p.coeff e) (q.coeff e)

/-- `houseLength 0 = 0`. (`w309398`) -/
theorem houseLength_zero : houseLength (0 : MvPolynomial (Fin 2) F) = 0 := by
  simp [houseLength]

/-- Subadditivity of `houseLength` for finite sums. (`w628417`) -/
theorem houseLength_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    houseLength (∑ i ∈ s, f i) ≤ ∑ i ∈ s, houseLength (f i) :=
  Finset.le_sum_of_subadditive _ houseLength_zero.le houseLength_add_le s f

/-- Submultiplicativity of `houseLength`. (`w477822`) -/
theorem houseLength_mul_le (p q : MvPolynomial (Fin 2) F) :
    houseLength (p * q) ≤ houseLength p * houseLength q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (houseLength_sum_le _ _).trans ?_
  rw [houseLength, houseLength, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (houseLength_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [houseLength_monomial]
  exact house_mul_le _ _

/-- `houseLength 1 ≤ 1`. (`w744816`) -/
theorem houseLength_one_le : houseLength (1 : MvPolynomial (Fin 2) F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, houseLength_monomial, house_one]

/-- Power bound for `houseLength`. (`w351759`) -/
theorem houseLength_pow_le (p : MvPolynomial (Fin 2) F) (k : ℕ) :
    houseLength (p ^ k) ≤ houseLength p ^ k := by
  induction k with
  | zero => simpa using houseLength_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (houseLength_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (houseLength_nonneg _))

/-- `houseLength (C c * X i) = house c`. (`w714961`) -/
theorem bivariate_house_norm_C_mul_X (c : F) (i : Fin 2) :
    houseLength (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, houseLength_monomial]

/-- `houseLength (X i) = 1`. (`w713587`) -/
theorem bivariate_house_norm_X (i : Fin 2) :
    houseLength (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 1 := by
  rw [MvPolynomial.X, houseLength_monomial, house_one]

/-- `houseLength (X₀ - j * X₁) ≤ 1 + j`. (`w907781`) -/
theorem house_norm_X_sub_nat_mul_X_le (j : ℕ) :
    houseLength (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (houseLength_add_le _ _).trans ?_
  rw [bivariate_house_norm_X, bivariate_house_norm_C_mul_X, house_neg, house_natCast]

/-- Determinant house bound for matrices over `𝓞 F`. (`w344355`) -/
theorem house_det_le {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have hMapDet : ((M.det : 𝓞 F) : F) = (M.map (algebraMap (𝓞 F) F)).det := RingHom.map_det _ M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, hMapDet, ← place_apply]
  have := Matrix.det_le (abv := place φ) fun i j ↦ (norm_embedding_le_house _ φ).trans (h i j)
  rwa [nsmul_eq_mul] at this

/-- Every `x : 𝓞 F` divides its integer norm `Algebra.norm ℤ x` in `𝓞 F`. (`w911032`) -/
theorem dvd_algebraNorm (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton, ← Int.cast_natCast,
    Int.natCast_natAbs] at h
  rcases abs_choice (Algebra.norm ℤ x) with e | e <;> rw [e] at h
  · exact h
  · simpa using h.neg_right

end

end MordellPlaneCurvesReading.Arith
