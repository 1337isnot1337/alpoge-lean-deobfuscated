import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.StructurePolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weighted Homogeneity, Binary Form Division, and Second Witt Coordinate Formulas

Reading edition of project 11 weighted-homogeneous and Witt-vector arithmetic leaves:
- `P.M29764` (lines 1–40): weighted homogeneity under subtraction, negation, sums, integer
  weight casts, and partial derivatives.
- `P.M36846` (lines 1–43): homogeneous ideal-membership expansion with bounded-degree
  coefficients (`exists_weighted_homogeneous_coeffs`).
- `P.M98036` (lines 1–133): homogeneous binary form decomposition
  `F = A * Δ ^ T + B * X₀ ^ (n + 1)` (`exists_homogeneous_pow_decomposition`).
- `P.M10991` (lines 1–163): second Witt coordinate carry polynomial (`wittAddCarry`),
  addition/multiplication identities, bivariate chain rule, and partial derivatives of
  `wittAddCarry`.

Original identifier mappings are noted on each declaration so downstream `P.M10611` modules
can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open MvPolynomial

/-! ### Weighted Homogeneity Calculus (`P.M29764`) -/

-- Project 11 · P.M29764 · lines 5–40
section WeightedCalculus

variable {R σ : Type} [CommRing R]

/-- Weighted homogeneity with `ℤ`-cast weights is equivalent to `ℕ`-weighted homogeneity. (`w877881`) -/
theorem isWeightedHomogeneous_intCast_weights_iff (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw (d : σ →₀ ℕ) : Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

/-- Difference of two weighted homogeneous polynomials of the same weight `m`. (`w069832`) -/
theorem isWeightedHomogeneous_sub {M : Type} [AddCommMonoid M] {w : σ → M}
    {φ ψ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m)
    (hψ : ψ.IsWeightedHomogeneous w m) : (φ - ψ).IsWeightedHomogeneous w m :=
  hφ.sub hψ

/-- Negation of a weighted homogeneous polynomial. (`w309998`) -/
theorem isWeightedHomogeneous_neg {M : Type} [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) :
    (-φ).IsWeightedHomogeneous w m :=
  hφ.neg

/-- Finite sum of weighted homogeneous polynomials of the same weight `m`. (`w706588`) -/
theorem isWeightedHomogeneous_sum {M : Type} [AddCommMonoid M] {w : σ → M} {ι : Type}
    (s : Finset ι) (φ : ι → MvPolynomial σ R) {m : M}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m :=
  MvPolynomial.IsWeightedHomogeneous.sum s φ m h

/-- Partial derivative shifts `ℤ`-weighted degree by `-w i`. (`w814287`) -/
theorem isWeightedHomogeneous_pderiv {w : σ → ℤ} {φ : MvPolynomial σ R} {n : ℤ}
    (h : φ.IsWeightedHomogeneous w n) (i : σ) :
    (MvPolynomial.pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hw := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at hw
  omega

end WeightedCalculus

/-! ### Weighted Homogeneous Ideal Expansion (`P.M36846`) -/

-- Project 11 · P.M36846 · lines 7–41
section WeightedIdealExpansion

-- w011755
private theorem weightedHomogeneousComponent_mul_homogeneous {K σ : Type} [Field K]
    {w : σ → ℕ} {g : MvPolynomial σ K} {m : ℕ} (hg : g.IsWeightedHomogeneous w m) (e : ℕ)
    (d : MvPolynomial σ K) :
    weightedHomogeneousComponent w e (d * g) =
      (if m ≤ e then weightedHomogeneousComponent w (e - m) d else 0) * g := by
  induction d using MvPolynomial.induction_on' with
  | add d d' hd hd' => rw [add_mul, map_add, hd, hd']; split_ifs <;> simp [add_mul]
  | monomial a b =>
    have hMonomial : (monomial a b : MvPolynomial σ K).IsWeightedHomogeneous w (Finsupp.weight w a) :=
      isWeightedHomogeneous_monomial w a b rfl
    by_cases he : e = Finsupp.weight w a + m
    · rw [he, (hMonomial.mul hg).weightedHomogeneousComponent_same,
        ite_eq_left (Nat.le_add_left m _), Nat.add_sub_cancel,
        hMonomial.weightedHomogeneousComponent_same]
    · rw [(hMonomial.mul hg).weightedHomogeneousComponent_ne e he]
      split_ifs with hm
      · rw [hMonomial.weightedHomogeneousComponent_ne (e - m) (by omega), zero_mul]
      · rw [zero_mul]

/-- Expand a weighted homogeneous ideal member using weighted homogeneous coefficients of
complementary degree (vanishing when `e < eg i`). (`w644376`) -/
theorem exists_weighted_homogeneous_coeffs {K σ ι : Type} [Field K] [Fintype ι] (w : σ → ℕ)
    (g : ι → MvPolynomial σ K) (eg : ι → ℕ) {P : MvPolynomial σ K} {e : ℕ}
    (hg : ∀ i, (g i).IsWeightedHomogeneous w (eg i)) (hP : P.IsWeightedHomogeneous w e)
    (hmem : P ∈ Ideal.span (Set.range g)) :
    ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧
      ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0) := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨fun i => if eg i ≤ e then weightedHomogeneousComponent w (e - eg i) (d i) else 0, ?_,
    fun i => ⟨?_, fun h => ite_eq_right (by omega)⟩⟩
  · rw [← hP.weightedHomogeneousComponent_same, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      weightedHomogeneousComponent_mul_homogeneous (hg i) e (d i)
  · dsimp only
    split_ifs
    · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · exact isWeightedHomogeneous_zero _ _ _

end WeightedIdealExpansion

/-! ### Homogeneous Binary Form Division (`P.M98036`) -/

-- Project 11 · P.M98036 · lines 7–131
section BinaryDivision

variable {K : Type} [Field K]

/-- On `Fin 2 →₀ ℕ`, unit weight is `d 0 + d 1`. (`w754740`) -/
theorem weight_one_fin_two (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

/-- If `d 0 = 0` and `d 0 + d 1 = k`, then `d = Finsupp.single 1 k`. (`w724280`) -/
theorem eq_single_one_of_zero {d : Fin 2 →₀ ℕ} {k : ℕ} (h0 : d 0 = 0)
    (hk : d 0 + d 1 = k) : d = Finsupp.single 1 k := by
  ext i
  fin_cases i <;> simp_all

/-- Scalar multiple of a homogeneous binary form remains homogeneous. (`w812212`) -/
theorem isHomogeneous_C_mul {φ : MvPolynomial (Fin 2) K} {m : ℕ} (hφ : φ.IsHomogeneous m)
    (c : K) :
    (C c * φ).IsHomogeneous m :=
  hφ.C_mul c

/-- Evaluation at `(0, 1)` of a degree-`k` homogeneous form extracts the `X₁ ^ k` coefficient. (`w943619`) -/
theorem eval_zero_one_of_isHomogeneous {P : MvPolynomial (Fin 2) K} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    eval ![0, 1] P = P.coeff (Finsupp.single 1 k) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 1 k)]
  · simp [Finsupp.single_apply]
  · intro b hb hbCond
    have hw := hP (mem_support_iff.1 hb)
    rw [weight_one_fin_two] at hw
    have h0 : b 0 ≠ 0 := fun h0 => hbCond (eq_single_one_of_zero h0 hw)
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.1 h]

-- w596056
private theorem exists_X0_mul_of_support {R : MvPolynomial (Fin 2) K}
    (h : ∀ d ∈ R.support, 1 ≤ d 0) :
    ∃ Q, R = X 0 * Q := by
  refine ⟨∑ d ∈ R.support, monomial (d - Finsupp.single 0 1) (R.coeff d), ?_⟩
  rw [Finset.mul_sum]
  refine R.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
  rw [X, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (h d hd))]

-- w275573
private theorem isHomogeneous_of_X0_mul {Q : MvPolynomial (Fin 2) K} {k : ℕ}
    (h : (X 0 * Q).IsHomogeneous k) : Q.IsHomogeneous (k - 1) := by
  intro d hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [weight_one_fin_two] at hw ⊢
  simp at hw
  omega

-- w503797
private theorem eq_zero_of_X0_mul_isHomogeneous_zero {Q : MvPolynomial (Fin 2) K}
    (h : (X 0 * Q).IsHomogeneous 0) : Q = 0 := by
  ext d
  by_contra hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by simpa [coeff_X_mul] using hd
  have hw := h hc
  rw [weight_one_fin_two] at hw
  simp at hw

-- w148160
private theorem exists_homogeneous_decomp_X0 {P : MvPolynomial (Fin 2) K} {k : ℕ}
    (hP : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous (k - 1) ∧ (k = 0 → Q = 0) ∧
      P = C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k + X 0 * Q := by
  have hR := hP.sub ((isHomogeneous_X_pow (1 : Fin 2) k).C_mul (P.coeff (Finsupp.single 1 k)))
  obtain ⟨Q, hQ⟩ := exists_X0_mul_of_support fun d hd => by
    by_contra h0
    have hw := hR (mem_support_iff.1 hd)
    rw [weight_one_fin_two] at hw
    obtain rfl := eq_single_one_of_zero (by omega) hw
    exact (mem_support_iff.1 hd) (by simp [coeff_X_pow])
  rw [hQ] at hR
  refine ⟨Q, isHomogeneous_of_X0_mul hR, ?_, by rw [← hQ]; ring⟩
  rintro rfl
  exact eq_zero_of_X0_mul_isHomogeneous_zero hR

/-- Decompose a degree-`L` homogeneous binary form `F` (`L ≥ T * δ + n`) into homogeneous
multiples `A * Δ ^ T + B * X₀ ^ (n + 1)` whenever `Δ` is homogeneous of degree `δ` with
`Δ(0, 1) ≠ 0`. (`w396353`) -/
theorem exists_homogeneous_pow_decomposition {K : Type} [Field K] {Δ : MvPolynomial (Fin 2) K}
    {δ T n L : ℕ} (hΔ : Δ.IsHomogeneous δ) (hΔ01 : eval ![0, 1] Δ ≠ 0) (hL : T * δ + n ≤ L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous L) :
    ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * X 0 ^ (n + 1) ∧
      A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1)) := by
  let S : Submodule K (MvPolynomial (Fin 2) K) :=
    (homogeneousSubmodule (Fin 2) K (L - T * δ)).map (LinearMap.mulRight K (Δ ^ T)) ⊔
      (homogeneousSubmodule (Fin 2) K (L - (n + 1))).map (LinearMap.mulRight K (X 0 ^ (n + 1)))
  suffices hS : F ∈ S by
    obtain ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hAB⟩ := Submodule.mem_sup.1 hS
    exact ⟨A, B, hAB.symm, hA, hB⟩
  have hPowHomog : (Δ ^ T).IsHomogeneous (T * δ) := by simpa [mul_comm] using hΔ.pow T
  obtain ⟨G, hG, hGProp, hD⟩ := exists_homogeneous_decomp_X0 hPowHomog
  rw [← eval_zero_one_of_isHomogeneous hPowHomog, map_pow] at hD
  have hc : eval ![0, 1] Δ ^ T ≠ 0 := pow_ne_zero _ hΔ01
  have key (j : ℕ) : ∀ i k, n + 1 ≤ i + j → i + k = L → ∀ H : MvPolynomial (Fin 2) K,
      H.IsHomogeneous k → X 0 ^ i * H ∈ S := by
    induction j with
    | zero =>
      intro i k hi hk H hH
      refine Submodule.mem_sup_right ⟨X 0 ^ (i - (n + 1)) * H, ?_, ?_⟩
      · have := (isHomogeneous_X_pow (0 : Fin 2) (i - (n + 1))).mul hH
        rwa [show i - (n + 1) + k = L - (n + 1) by omega] at this
      · rw [LinearMap.mulRight_apply, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
    | succ j ih =>
      intro i k hi hk H hH
      by_cases hiLe : n + 1 ≤ i
      · exact ih i k (by omega) hk H hH
      obtain ⟨H', hH', hH'0, hHSpec⟩ := exists_homogeneous_decomp_X0 hH
      have hRestMem : X 0 ^ (i + 1) * H' ∈ S := by
        rcases k with _ | k
        · simp [hH'0 rfl]
        · exact ih (i + 1) k (by omega) (by omega) H' (by simpa using hH')
      obtain ⟨m, rfl⟩ : ∃ m, k = m + T * δ := ⟨k - T * δ, by omega⟩
      have hDeltaTermMem : X 0 ^ i * X 1 ^ m * Δ ^ T ∈ S := by
        refine Submodule.mem_sup_left ⟨X 0 ^ i * X 1 ^ m, ?_, rfl⟩
        have := (isHomogeneous_X_pow (0 : Fin 2) i).mul (isHomogeneous_X_pow (R := K) 1 m)
        rwa [show i + m = L - T * δ by omega] at this
      have hGTermMem : X 0 ^ (i + 1) * (X 1 ^ m * G) ∈ S := by
        by_cases hProdZero : T * δ = 0
        · simp [hGProp hProdZero]
        · have := (isHomogeneous_X_pow (1 : Fin 2) m).mul hG
          exact ih (i + 1) _ (by omega) (by omega) _ this
      have hMonomialEq : X 0 ^ i * X 1 ^ (m + T * δ) = (eval ![0, 1] Δ ^ T)⁻¹ •
          (X 0 ^ i * X 1 ^ m * Δ ^ T - X 0 ^ (i + 1) * (X 1 ^ m * G)) := by
        rw [eq_inv_smul_iff₀ hc, smul_eq_C_mul, hD]
        ring
      have hsplit : X 0 ^ i * H = H.coeff (Finsupp.single 1 (m + T * δ)) •
          (X 0 ^ i * X 1 ^ (m + T * δ)) + X 0 ^ (i + 1) * H' := by
        conv_lhs => rw [hHSpec]
        rw [smul_eq_C_mul]
        ring
      rw [hsplit, hMonomialEq]
      exact S.add_mem (S.smul_mem _ (S.smul_mem _ (S.sub_mem hDeltaTermMem hGTermMem))) hRestMem
  simpa using key (n + 1) 0 L (by omega) (by omega) F hF

end BinaryDivision

/-! ### Second Witt Coordinate Formulas (`P.M10991`) -/

section SecondWitt

-- Project 11 · P.M10991 · lines 7–82
section Carry

variable (p : ℕ) [hp : Fact p.Prime]

/-- Carry polynomial `((X₀^p + X₁^p - (X₀ + X₁)^p) / p)` for the second Witt coordinate of addition. (`w183744`) -/
def wittAddCarry : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

/-- A prime `p` is nonzero in `MvPolynomial σ ℤ`. (`w610471`) -/
theorem natCast_ne_zero (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (mod_cast hp.out.ne_zero)

/-- Formula for `p * WittVector.wittAdd p 1`. (`w674487`) -/
theorem prime_mul_wittAdd_one :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) + (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p + (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X, map_natCast]
    at h
  rw [show wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) from
    WittVector.wittAdd_zero (p := p)] at h
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  linear_combination h

/-- Defining relation `p * wittAddCarry p = X₀^p + X₁^p - (X₀ + X₁)^p`. (`w412942`) -/
theorem p_mul_witt_add_carry :
    (p : MvPolynomial (Fin 2) ℤ) * wittAddCarry p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  simpa [wittAddCarry] using congrArg
    (aeval fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (prime_mul_wittAdd_one p)

/-- Explicit split of `WittVector.wittAdd p 1` into linear terms and `wittAddCarry p`. (`w506997`) -/
theorem wittAdd_one_eq :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (wittAddCarry p) := by
  apply mul_left_cancel₀ (natCast_ne_zero p _)
  have h := congrArg (rename fun i : Fin 2 => (i, (0 : ℕ))) (p_mul_witt_add_carry p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h
  rw [prime_mul_wittAdd_one]
  linear_combination -h

/-- Formula for `p * WittVector.wittMul p 1`. (`w051029`) -/
theorem p_mul_witt_mul_one :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X, map_natCast]
    at h
  rw [show wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) from
    WittVector.wittMul_zero (p := p)] at h
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  linear_combination h

/-- Explicit polynomial for `WittVector.wittMul p 1`. (`w498966`) -/
theorem witt_mul_one_eq :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (natCast_ne_zero p _) (p_mul_witt_mul_one p)

/-- Second coordinate of `x + y` in `WittVector p R`. (`w059716`) -/
theorem witt_add_coeff_one {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (wittAddCarry p) := by
  rw [WittVector.add_coeff, wittAdd_one_eq]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

/-- Second coordinate of `x * y` in `WittVector p R` over a ring of characteristic `p`. (`v560718`) -/
theorem witt_mul_coeff_one_of_char_p {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, witt_mul_one_eq]
  simp [WittVector.peval, Function.uncurry]

end Carry

-- Project 11 · P.M10991 · lines 84–129
section Chain

/-- Chain rule for partial derivatives of bivariate integer polynomials evaluated at `v`. (`w621623`) -/
theorem pderiv_bivariate_comp_chain_rule {σ R : Type} [CommRing R] (c : MvPolynomial (Fin 2) ℤ)
    (v : Fin 2 → MvPolynomial σ R) (j : σ) :
    pderiv j (eval₂Hom (Int.castRingHom _) v c) =
      eval₂Hom (Int.castRingHom _) v (pderiv 0 c) * pderiv j (v 0) +
        eval₂Hom (Int.castRingHom _) v (pderiv 1 c) * pderiv j (v 1) := by
  induction c using MvPolynomial.induction_on with
  | C n =>
    rw [show eval₂Hom (Int.castRingHom (MvPolynomial σ R)) v (C n) = C (n : R) by simp, pderiv_C]
    simp
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  | mul_X f i hf =>
    simp only [map_mul, coe_eval₂Hom, eval₂_X, Derivation.leibniz, smul_eq_mul] at hf ⊢
    rw [hf]
    fin_cases i <;> simp [pderiv_X] <;> ring

/-- Ring homomorphisms commute with `eval₂Hom (Int.castRingHom _) ![g, h]`. (`w629054`) -/
theorem ringHom_apply_bivariate_eval {A B : Type} [CommRing A] [CommRing B] (k : A →+* B)
    (c : MvPolynomial (Fin 2) ℤ) (g h : A) :
    k (eval₂Hom (Int.castRingHom A) ![g, h] c) = eval₂Hom (Int.castRingHom B) ![k g, k h] c := by
  induction c using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
  | mul_X f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i <;> simp

/-- Composition of a degree-`n` homogeneous bivariate form with two weight-`e` polynomials has
weight `n * e`. (`w099225`) -/
theorem is_weighted_homogeneous_eval_binary {σ R : Type} [CommRing R] {w : σ → ℕ}
    {c : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hc : c.IsHomogeneous n) {g h : MvPolynomial σ R}
    {e : ℕ} (hg : g.IsWeightedHomogeneous w e) (hh : h.IsWeightedHomogeneous w e) :
    (eval₂Hom (Int.castRingHom _) ![g, h] c).IsWeightedHomogeneous w (n * e) := by
  rw [c.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hDegreeSum : d 0 + d 1 = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hc (mem_support_iff.mp hd)
  rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Fin.prod_univ_two, eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
  have key :=
    (isWeightedHomogeneous_C w ((c.coeff d : ℤ) : R)).mul ((hg.pow (d 0)).mul (hh.pow (d 1)))
  rwa [show 0 + (d 0 • e + d 1 • e) = n * e by
    rw [← hDegreeSum]; simp only [smul_eq_mul]; ring] at key

end Chain

-- Project 11 · P.M10991 · lines 131–160
section PrimeSection

variable (p : ℕ) [hp : Fact p.Prime]

/-- `wittAddCarry p` is homogeneous of degree `p`. (`w306942`) -/
theorem witt_add_carry_is_homogeneous : (wittAddCarry p).IsHomogeneous p := by
  have h1 := (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) p).add (isHomogeneous_X_pow (R := ℤ) 1 p)
  have h2 : (((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
    simpa using ((isHomogeneous_X ℤ (0 : Fin 2)).add (isHomogeneous_X ℤ (1 : Fin 2))).pow p
  have hR := (h1.sub h2 : (_ - _ : MvPolynomial (Fin 2) ℤ).IsHomogeneous p)
  intro d hd
  apply hR
  rw [← p_mul_witt_add_carry, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, coeff_C_mul]
  exact mul_ne_zero (mod_cast hp.out.ne_zero) hd

/-- Partial derivative `∂₀ (wittAddCarry p) = X₀^(p-1) - (X₀ + X₁)^(p-1)`. (`w631374`) -/
theorem pderiv_zero_wittCarry :
    pderiv 0 (wittAddCarry p) = (X 0 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (natCast_ne_zero p _)
  have h := congrArg (pderiv (0 : Fin 2)) (p_mul_witt_add_carry p)
  simp [Derivation.leibniz_pow, pderiv_X, nsmul_eq_mul] at h
  linear_combination h

/-- Partial derivative `∂₁ (wittAddCarry p) = X₁^(p-1) - (X₀ + X₁)^(p-1)`. (`w045935`) -/
theorem pderiv_one_witt_add_carry :
    pderiv 1 (wittAddCarry p) = (X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (natCast_ne_zero p _)
  have h := congrArg (pderiv (1 : Fin 2)) (p_mul_witt_add_carry p)
  simp [Derivation.leibniz_pow, pderiv_X, nsmul_eq_mul] at h
  linear_combination h

end PrimeSection

end SecondWitt

end MordellPlaneCurvesReading.Arith
