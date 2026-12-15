import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Arith.DepthTwoCalculus
import MordellPlaneCurves.Arith.ModelNormalization
import MordellPlaneCurves.Arith.NumberFieldBasis
import MordellPlaneCurves.Arith.NumberFieldHeights
import MordellPlaneCurves.Arith.PolynomialHeights
import MordellPlaneCurves.Arith.WittEmbeddingBridge
import MordellPlaneCurves.Arith.WronskianBounds

/-!
# Good-Prime Selection and Integral Model Preservation

Reading edition of project 11 `P.M10611` good-prime selection modules:
- `P.M21476` (lines 1–215): coefficient house bounds for bivariate polynomials over `𝓞 F`
  (`BivariateHouseBound` / `w699150`) and log-house bounds on `wronskianMatrix` and
  `syzygyMatrix` (`wronskianEntryHouseBound` / `w392837`, `logHouse_wronskian_and_syzygy_le` /
  `w455717`).
- `P.M27105` (lines 1–239): left-multiplication matrix house norms and explicit log-house bound
  on `commRingResultantNorm` (`resultantLogHouseConst` / `w579948`,
  `logHouse_commRingResultantNorm_le` / `w196766`).
- `P.M38393` (lines 1–262): good-prime selection preserving `IsCommRingBivariateForm`,
  nonvanishing resultants at `(0, 1)` and `(z 0, z 2)`, nonvanishing `z 0`, `m0`, and the
  five-variable relations (`modelGoodPrimeHeightConst` / `w712640`,
  `exists_good_prime_model_reduction` / `w791861`).
- `P.M42691` (lines 1–309): Sylvester-matrix good-prime selection preserving the common-divisor
  degree bound `h.totalDegree + 2 * N < a * N * (N - 1)` (`resultantTotalDegSum` / `w722248`,
  `gcdDegGoodPrimeConst` / `w713290`, `exists_good_prime_gcd_deg_lt` / `w743438`).
- `P.M17409` (lines 1–139): Wronskian/syzygy good-prime selection preserving irreducibility over
  `PrimeFieldClosure p` (`irredGoodPrimeConst` / `w450743`, `exists_good_prime_irreducible` /
  `w733023`) and combined good-prime selection for `FieldModelData` (`fieldModelGoodPrimeConst` /
  `w639034`, `exists_good_prime_fieldModelData` / `w658254`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules (`P.M21353`, `P.M81657`, `P.M87940`) can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial Module
open RationalAbcReading
open RationalAbcReading.Certificates (PrimeFieldClosure)

/-! ### Wronskian and Syzygy Matrix Entry House Bounds (`P.M21476`) -/

section WronskianMatrixHouseBounds

-- Project 11 · P.M21476 · lines 12–123
section

variable {F : Type} [Field F] [NumberField F]

/-- Uniform upper bound `B` on the houses of all coefficients `bivariateCoeff P e` of
`P : (𝓞 F)[X][X]`. (`w699150`) -/
def BivariateHouseBound (P : (𝓞 F)[X][X]) (B : ℝ) : Prop :=
  ∀ e : ℕ × ℕ, house ((bivariateCoeff P e : 𝓞 F) : F) ≤ B

-- v479103
private theorem BivariateHouseBound.nonneg {P : (𝓞 F)[X][X]} {B : ℝ}
    (h : BivariateHouseBound P B) : 0 ≤ B :=
  (house_coe_nonneg _).trans (h (0, 0))

-- w035782
private theorem house_coe_mul_natCast_le {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (house_coe_mul_le _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, house_natCast, mul_comm]
  gcongr

-- w294713
private theorem house_antidiagonal_sum_le {i A : ℕ} {B : ℝ} (_hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (house_sum_le_card_mul _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

/-- Monotonicity of `BivariateHouseBound` in the bound `B`. (`w699150.mono`) -/
theorem BivariateHouseBound.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : BivariateHouseBound P B)
    (hB : B ≤ B') :
    BivariateHouseBound P B' :=
  fun e => (h e).trans hB

/-- Additivity of `BivariateHouseBound`. (`w699150.add`) -/
theorem BivariateHouseBound.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : BivariateHouseBound P B)
    (hQ : BivariateHouseBound Q C) :
    BivariateHouseBound (P + Q) (B + C) := fun e => by
  rw [bivariateCoeff_add]
  exact (house_coe_add_le _ _).trans (add_le_add (hP e) (hQ e))

/-- Negation invariance of `BivariateHouseBound`. (`w699150.v480196`) -/
theorem BivariateHouseBound.neg {P : (𝓞 F)[X][X]} {B : ℝ} (hP : BivariateHouseBound P B) :
    BivariateHouseBound (-P) B := fun e => by
  rw [bivariateCoeff_neg, house_coe_neg]
  exact hP e

/-- Subtraction bound for `BivariateHouseBound`. (`w699150.v121055`) -/
theorem BivariateHouseBound.sub {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : BivariateHouseBound P B)
    (hQ : BivariateHouseBound Q C) :
    BivariateHouseBound (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

/-- Product bound for `BivariateHouseBound` under `HasBivariateDegree A T P`. (`w699150.mul`) -/
theorem BivariateHouseBound.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ}
    (hdeg : HasBivariateDegree A T P) (hP : BivariateHouseBound P B)
    (hQ : BivariateHouseBound Q C) :
    BivariateHouseBound (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.nonneg hQ.nonneg
  simp only [bivariateCoeff, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine house_antidiagonal_sum_le (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (hdeg.1.trans_lt hx)]) fun x _ => ?_
  refine house_antidiagonal_sum_le hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((hdeg.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (house_coe_mul_le _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_coe_nonneg _) hP.nonneg)

/-- Outer derivative bound for `BivariateHouseBound`. (`w699150.v367928`) -/
theorem BivariateHouseBound.derivative {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ}
    (hdeg : HasBivariateDegree A T P) (hP : BivariateHouseBound P B) :
    BivariateHouseBound (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [bivariateCoeff, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (house_coe_mul_natCast_le _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.nonneg)
  · simp [coeff_eq_zero_of_natDegree_lt (hdeg.1.trans_lt hi), house_zero,
      mul_nonneg (Nat.cast_nonneg A) hP.nonneg]

/-- Coefficientwise derivative bound for `BivariateHouseBound`. (`w699150.w059040`) -/
theorem BivariateHouseBound.coeffDerivative {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ}
    (hdeg : HasBivariateDegree A T P) (hP : BivariateHouseBound P B) :
    BivariateHouseBound (coeffDerivative P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [bivariateCoeff, coeff_coeff_derivative, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (house_coe_mul_natCast_le _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.nonneg)
  · simp [coeff_eq_zero_of_natDegree_lt ((hdeg.2 i).trans_lt hj), house_zero,
      mul_nonneg (Nat.cast_nonneg T) hP.nonneg]

-- w097814
private theorem bivariateHouseBound_bivariateMonomial (e : ℕ × ℕ) :
    BivariateHouseBound (bivariateMonomial e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [bivariateCoeff_bivariateMonomial]
  split_ifs <;> simp [house_one, house_zero]

-- w605672
private theorem bivariateHouseBound_dehomogenizeCommRingForm {a N : ℕ}
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hG : IsCommRingBivariateForm a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    BivariateHouseBound (dehomogenizeCommRingForm G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [bivariateCoeff_dehomogenizeCommRingForm, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (mem_support_coeff_of_isCommRingBivariateForm hG hm.1).2
    have h' := (mem_support_coeff_of_isCommRingBivariateForm hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (house_sum_le_card_mul _ _ fun m _ => le_exp_of_log_max_le (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

-- Project 11 · P.M21476 · lines 125–214
-- w090781
private theorem wronskianEntryAlgebraicBound {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

-- w388429
private theorem syzygyEntryAlgebraicBound {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

/-- Polynomial multiplier `64 * (N + 1) ^ 6 * (a * N + 1) ^ 4` bounding the entries of
`wronskianMatrix` and `syzygyMatrix` of `dehomogenizeCommRingForm G`. (`w392837`) -/
def wronskianEntryHouseBound (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

/-- Uniform log-house bound on all entries of `wronskianMatrix a N (dehomogenizeCommRingForm G)`
and `syzygyMatrix a N (dehomogenizeCommRingForm G)`. (`w455717`) -/
theorem logHouse_wronskian_and_syzygy_le :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
      (Λ : ℝ), 0 ≤ Λ → IsCommRingBivariateForm a N G →
      (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house
          ((wronskianMatrix a N (dehomogenizeCommRingForm G) i j : 𝓞 F) : F))) ≤
        2 * Λ + Real.log (wronskianEntryHouseBound a N)) ∧
      (∀ i j, Real.log (max 1 (house
          ((syzygyMatrix a N (dehomogenizeCommRingForm G) i j : 𝓞 F) : F))) ≤
        2 * Λ + Real.log (wronskianEntryHouseBound a N)) := by
  intro a N F _ _ G Λ hΛ hG hGΛ
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (wronskianEntryHouseBound a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [wronskianEntryHouseBound, n, m]
  have hlog : ∀ x : 𝓞 F, house (x : F) ≤ wronskianEntryHouseBound a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (wronskianEntryHouseBound a N) :=
    fun x hx => by
      have hK1 : (1 : ℝ) ≤ wronskianEntryHouseBound a N := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (by simp [wronskianEntryHouseBound])
      refine logHouse_le_of_le_exp (by positivity [Real.log_nonneg hK1]) ?_
      rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm,
        show (2 : ℝ) * Λ = (2 : ℕ) * Λ by norm_num, Real.exp_nat_mul]
  have hdeg := hasBivariateDegree_dehomogenizeCommRingForm hG
  have hB := bivariateHouseBound_dehomogenizeCommRingForm hG hGΛ
  have hg := hB.derivative hdeg
  have ht := hB.coeffDerivative hdeg
  have hdeg_d := hdeg.derivative
  have hdeg_cd := hdeg.coeffDerivative
  have hk : ∀ k, HasBivariateDegree N (a * N)
      (bivariateMonomial (gridIndex (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (hasBivariateDegree_bivariateMonomial _).mono
      ((gridIndex_le k).1.trans (Nat.sub_le _ _)) (gridIndex_le k).2
  have hu := fun k => bivariateHouseBound_bivariateMonomial (F := F) (gridIndex (N - 1) (a * N) k)
  have hpack : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      BivariateHouseBound P ((n + 1) * (m + 1) * (c * E)) →
      BivariateHouseBound P (wronskianEntryHouseBound a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ syzygyEntryAlgebraicBound hn hm hc hE)
  refine ⟨fun o c => hlog _ ?_, fun o c => hlog _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [wronskianMatrix, Fin.addCases_left, iteratedWronskian, mixedWronskian]
      have h1 := (hg.mul hdeg_d ((hu c).coeffDerivative (hk c))).sub
        (ht.mul hdeg_cd ((hu c).derivative (hk c)))
      have h2 := (hg.mul hdeg_d (hg.coeffDerivative hdeg_d)).sub
        (ht.mul hdeg_cd (hg.derivative hdeg_d))
      refine ((hg.mul hdeg_d h1).sub ((hu c).mul (hk c) h2)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (wronskianEntryAlgebraicBound hn hm E)
    | right c =>
      simp only [wronskianMatrix, Fin.addCases_right]
      exact hpack (c := 1) (by linarith)
        ((hB.mul hdeg (bivariateHouseBound_bivariateMonomial _)).neg.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [syzygyMatrix, Fin.addCases_left]
      exact hpack (c := 1) (by linarith) (((hu c).mul (hk c) hB).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [syzygyMatrix, Fin.addCases_right]
      exact hpack (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end WronskianMatrixHouseBounds

/-! ### Resultant Log-House Bounds (`P.M27105`) -/

section ResultantLogHouseBounds

-- Project 11 · P.M27105 · lines 10–179
/-- Explicit constant `2 * (N + 1) ^ 2 * (a * N + N + 1)` bounding the log-house multiplier of
`commRingResultantNorm`. (`w579948`) -/
def resultantLogHouseConst (a N _d : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * (a * N + N + 1)

section MatrixAndModBounds

variable {F : Type} [Field F] [NumberField F]

-- w100814
private theorem integral_house_norm_pow_matrix_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i j, integralBivariateHouseNorm (M i j) ≤ B) (k : ℕ) (i j : n) :
    integralBivariateHouseNorm ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact integral_house_norm_one_le
    · simp [integral_house_norm_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc integralBivariateHouseNorm (∑ l, (M ^ k) i l * M l j)
        ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B :=
          (integral_house_norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ =>
            (integral_house_norm_mul_le _ _).trans <|
              mul_le_mul (ih i l) (hB l j) (integral_house_norm_nonneg _) (by positivity)
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

-- w760366
private theorem integral_house_norm_det_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ}
    (hB : ∀ i j, integralBivariateHouseNorm (M i j) ≤ B) :
    integralBivariateHouseNorm M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc integralBivariateHouseNorm (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n :=
        (integral_house_norm_sum_le _ _).trans <| Finset.sum_le_sum fun σ _ =>
          (integral_house_norm_unit_smul_le _ _).trans <| (integral_house_norm_prod_le _ _).trans <| by
            rw [← Finset.card_univ, ← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun i _ => integral_house_norm_nonneg _) fun i _ => hB _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

-- w951135
private theorem integral_house_norm_coeff_X_pow_modByMonic_le
    (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (hG : G.Monic) {k i : ℕ} (hk : k ≤ G.natDegree)
    (hi : i < G.natDegree) :
    integralBivariateHouseNorm ((X ^ k %ₘ G).coeff i) ≤
      1 + ∑ l ∈ Finset.range (G.natDegree + 1), integralBivariateHouseNorm (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), integralBivariateHouseNorm (G.coeff l) :=
    Finset.sum_nonneg fun l _ => integral_house_norm_nonneg _
  have hX : integralBivariateHouseNorm ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [coeff_X_pow]
    split_ifs
    · exact integral_house_norm_one_le
    · simp [integral_house_norm_zero]
  rcases hk.lt_or_eq with hk | hk
  · rw [(modByMonic_eq_self_iff hG).2 (by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have hdeg : (X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).degree = G.degree := by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero, hk]
    have hlt : (X ^ k - G).degree < G.degree := hdeg ▸
      degree_sub_lt_left hdeg (monic_X_pow k).ne_zero
        (by rw [(monic_X_pow k).leadingCoeff, hG.leadingCoeff])
    rw [(div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, hlt⟩).2, coeff_sub, sub_eq_add_neg]
    refine (integral_house_norm_add_le _ _).trans ?_
    rw [integral_house_norm_neg]
    have := Finset.single_le_sum (f := fun l => integralBivariateHouseNorm (G.coeff l))
      (fun l _ => integral_house_norm_nonneg _) (Finset.mem_range.2 (by omega : i < G.natDegree + 1))
    linarith

-- w054395
private theorem integral_house_norm_leftMulMatrix_root_le (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    integralBivariateHouseNorm
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), integralBivariateHouseNorm (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
  have hrepr : (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G (X ^ ((j : ℕ) + 1))) i =
      (X ^ ((j : ℕ) + 1) %ₘ G).coeff i :=
    (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  rw [hrepr]
  exact integral_house_norm_coeff_X_pow_modByMonic_le G hG hj i.isLt

end MatrixAndModBounds

-- w992421
private theorem sum_geom_leftMul_le (N : ℕ) {s B : ℝ} (hs : 1 ≤ s) (_hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * s) :
    ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s) ^ (N + 1) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have h1 : 1 ≤ (N + 1) * (N + 2) * s := by nlinarith
  have hNB : N * B ≤ (N + 1) * (N + 2) * s := by nlinarith
  calc ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k
      ≤ ∑ _k ∈ Finset.range (N + 1), s * ((N + 1) * (N + 2) * s) ^ N :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hNB k).trans
            (pow_le_pow_right₀ h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) (by linarith)
    _ = (N + 1) * s * ((N + 1) * (N + 2) * s) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s) * ((N + 1) * (N + 2) * s) ^ N :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := (pow_succ' _ _).symm

-- w573274
private theorem log_max_one_le_resultantLogHouseConst {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ resultantLogHouseConst a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with hQ
  set e : ℕ := N * (N + 1) with he
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hQpos : (0 : ℝ) < Q := by rw [hQ]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have hlog : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (hlog N) (Nat.cast_nonneg N)
  have hlogQ : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := hlog N
    have h4 := hlog (N + 1)
    have h5 := hlog (a * N)
    rw [hQ]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hN2 : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left hlogQ he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hecast : (e : ℝ) = N * (N + 1) := by rw [he]; push_cast; ring
  have hsplit : (resultantLogHouseConst a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [hecast]
    unfold resultantLogHouseConst
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have he_le : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have hpos : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [hsplit]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 he_le) hL]

-- Project 11 · P.M27105 · lines 180–239
/-- Explicit log-house bound on all coefficients of `commRingResultantNorm G H`. (`w196766`) -/
theorem logHouse_commRingResultantNorm_le :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L →
      IsCommRingBivariateForm a N G → H.natDegree ≤ N →
      (∀ i, (H.coeff i).totalDegree ≤ a * N) →
      (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      ∀ m, Real.log (max 1 (house (((commRingResultantNorm G H).coeff m : 𝓞 F) : F))) ≤
        resultantLogHouseConst a N d * (1 + L) := by
  intro a N d F _ _ _ G H L hL hG hHN hHdeg hGL hHL m
  have hGdeg : G.natDegree = N := hG.natDegree_eq
  set s : ℝ := ((a * N + 1) ^ 2 : ℕ) * Real.exp L with hs_def
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) (Real.one_le_exp hL)
  have hGn k : integralBivariateHouseNorm (G.coeff k) ≤ s :=
    integral_house_norm_le_of_log_bound _ (totalDegree_coeff_le_of_isCommRingBivariateForm hG k)
      (hGL k)
  have hHn k : integralBivariateHouseNorm (H.coeff k) ≤ s :=
    integral_house_norm_le_of_log_bound _ (hHdeg k) (hHL k)
  set B : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), integralBivariateHouseNorm (G.coeff k)
  have hB0 : 0 ≤ B :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => integral_house_norm_nonneg _)
  have hB : B ≤ 1 + (N + 1) * s := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) fun k _ => hGn k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  let P := AdjoinRoot.powerBasis' hG.monic
  have hcard : Fintype.card (Fin P.dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hGdeg]
  have hM i j : integralBivariateHouseNorm
      (Algebra.leftMulMatrix P.basis (AdjoinRoot.root G) i j) ≤ B := by
    simpa only [hGdeg] using integral_house_norm_leftMulMatrix_root_le G hG.monic i j
  have hP i j : integralBivariateHouseNorm
      (Algebra.leftMulMatrix P.basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le hHN),
      Matrix.sum_apply]
    refine (integral_house_norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (integral_house_norm_mul_le _ _).trans
      (mul_le_mul (hHn k) ?_ (integral_house_norm_nonneg _) (by positivity))
    simpa only [hcard] using integral_house_norm_pow_matrix_le _ hB0 hM k i j
  have hR : integralBivariateHouseNorm (commRingResultantNorm G H) ≤
      N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N := by
    simpa only [hcard, commRingResultantNorm, ← Algebra.norm_eq_matrix_det] using
      integral_house_norm_det_le _ hP
  refine log_max_one_le_resultantLogHouseConst a N d hL ?_
  calc house (((commRingResultantNorm G H).coeff m : 𝓞 F) : F)
      ≤ N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N :=
        (house_coeff_le_integral_house_norm _ m).trans hR
    _ ≤ N.factorial * (((N + 1) * (N + 2) * s) ^ (N + 1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (sum_geom_leftMul_le N hs hB0 hB) N) (by positivity)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * s =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          rw [hs_def]
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        norm_cast

end ResultantLogHouseBounds

/-! ### Good-Prime Selection for Model Nonvanishing and Relations (`P.M38393`) -/

section GoodPrimeModelReduction

-- Project 11 · P.M38393 · lines 11–104
/-- Height multiplier for `exists_good_prime_model_reduction`. (`w712640`) -/
def modelGoodPrimeHeightConst (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section Helpers

variable {F : Type} [Field F] [NumberField F]

-- w929793
private theorem homogeneous_support_card_le {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have hdeg : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := hdeg m hm
          omega
        · have h1 := hdeg m hm
          have h2 := hdeg m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

-- w165927
private theorem wittConstCoeff_ne_zero_of_not_dvd_norm {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    wittConstCoeff (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := dvd_algebraNorm u
  have h1 := congrArg (wittConstCoeff.comp σ) hv
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p _).1 h1)

-- w997821
private theorem isCommRingBivariateForm_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G)
    (φ : R →+* S) :
    IsCommRingBivariateForm a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

-- w433610
private theorem fiveVarRelation_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    fiveVarRelation (G.map (MvPolynomial.map φ)) (φ m0) q =
      MvPolynomial.map φ (fiveVarRelation G m0 q) := by
  fin_cases q
  · simp only [fiveVarRelation, evalFiveVarForm, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [fiveVarRelation]

-- w196678
private theorem logHouse_eval_homogeneous_le {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D)
    (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have hL0 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hterm : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have hdeg : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have hgi : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => le_exp_of_log_max_le (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← hdeg, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (le_exp_of_log_max_le (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hgi 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (hgi 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (house_sum_le_card_mul _ _ hterm).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_support_card_le hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp hL0)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end Helpers

-- Project 11 · P.M38393 · lines 106–262
/-- Given a nonzero integer `E₃` and bounded integral curve data, produces a nonzero multiple `E`
of `E₃` of bounded log-height such that reduction at any prime `p ∤ E` preserves form,
nonvanishing resultants at `(0, 1)` and `(z 0, z 2)`, nonvanishing `z 0` and `m0`, and the
five-variable relations. (`w791861`) -/
theorem exists_good_prime_model_reduction :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ),
      0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 → IsCommRingBivariateForm a N G₀ →
      (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L →
      Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1]
        (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
        (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (fiveVarRelation G₀ m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧
        integerLogHeight E ≤
          integerLogHeight E₃ +
            (modelGoodPrimeHeightConst resultantLogHouseConst) a N d * (1 + Λ) +
            2 * d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
          IsCommRingBivariateForm a N (G₀.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1]
            (resultantNorm (reduceIntegralFormModP σ G₀)
              (derivative (reduceIntegralFormModP σ G₀))) ≠ 0 ∧
          MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))]
            (resultantNorm (reduceIntegralFormModP σ G₀)
              (derivative (reduceIntegralFormModP σ G₀))) ≠ 0 ∧
          wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (fiveVarRelation (G₀.map (MvPolynomial.map σ)) (σ m0) q) = 0 := by
  intro a N d F _ _ hd G₀ m0 z E₃ Λ L hΛ hL hE3 hG hGΛ hm0Λ hz0L hz2L hm0 hz0 h01 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := commRingResultantNorm G₀ (derivative G₀)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hRmap : resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (map_commRingResultantNorm _ _ _ G₀ _ hG.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (hRmap ▸ resultantNorm_derivative_isHomogeneous (isBivariateForm_integralFormToField hG))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative G₀).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [coeff_derivative_bivariate, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hNi : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (G₀.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((G₀.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [logHouse_mul_le (((i : 𝓞 F) + 1 : 𝓞 F) : F)
        (((G₀.coeff (i + 1)).coeff m : 𝓞 F) : F),
        logHouse_natCast_add_one_le (F := F) i, hGΛ (i + 1) m]
    · have h0 : G₀.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hG.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        logHouse_zero]
      positivity
  have hHdeg : ∀ i, ((derivative G₀).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative G₀).coeff i = 0
    · simp [h0]
    · rw [(coeff_derivative_isHomogeneous hG i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      resultantLogHouseConst a N d * (1 + (Λ + N)) :=
    logHouse_commRingResultantNorm_le a N d F hd G₀ (derivative G₀) (Λ + N) (by positivity) hG
      ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega)) hHdeg
      (fun i m => (hGΛ i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have heval_map : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [hRmap, MvPolynomial.map_eval]
  have hr1 : r1 ≠ 0 := fun h => h01 <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp,
      heval_map]
    exact (map_eq_zero_iff _ hinj).2 h
  have hr2 : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, heval_map]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨hE3, hz0, hm0, hr1, hr2⟩
  · have hnorm : ∀ u : 𝓞 F,
        integerLogHeight (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ integerLogHeight_algebraNorm_le u
    have hlog1 := logHouse_eval_homogeneous_le hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [house_zero, house_one]
    have hlog2 := logHouse_eval_homogeneous_le hRh hB ![z 0, z 2] fun i => by
      fin_cases i <;> assumption
    have hDlog : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have hDaN2 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ resultantLogHouseConst a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : integerLogHeight E ≤ integerLogHeight E₃ +
        (integerLogHeight (Algebra.norm ℤ (z 0)) + (integerLogHeight (Algebra.norm ℤ m0) +
        (integerLogHeight (Algebra.norm ℤ r1) + integerLogHeight (Algebra.norm ℤ r2)))) := by
      linarith [integerLogHeight_mul_le E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))),
        integerLogHeight_mul_le (Algebra.norm ℤ (z 0))
          (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        integerLogHeight_mul_le (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        integerLogHeight_mul_le (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have hCcast : ((modelGoodPrimeHeightConst resultantLogHouseConst a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (resultantLogHouseConst a N d * (N + 1))) := by
      simp only [modelGoodPrimeHeightConst, hD]
      push_cast
      ring
    rw [hCcast]
    have g1 := mul_le_mul_of_nonneg_left hz0L hd0
    have g2 := mul_le_mul_of_nonneg_left hm0Λ hd0
    have g3 := mul_le_mul_of_nonneg_left hlog1 hd0
    have g4 := mul_le_mul_of_nonneg_left hlog2 hd0
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDaN2 hL) hd0
    have s2 : (d : ℝ) * (resultantLogHouseConst a N d * (1 + (Λ + N))) ≤
        d * (resultantLogHouseConst a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) hd0
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left hDlog hd0
    have u1 : 0 ≤ (d : ℝ) * L := by positivity
    have u2 : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have u3 : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ hpE
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → wittConstCoeff (σ u) ≠ 0 :=
      fun u hu => wittConstCoeff_ne_zero_of_not_dvd_norm σ u fun h => hpE (h.trans hu)
    have hRmod : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (wittConstCoeff.comp σ ∘ g)
        (resultantNorm (reduceIntegralFormModP σ G₀) (derivative (reduceIntegralFormModP σ G₀))) =
        wittConstCoeff.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [reduceIntegralFormModP_eq_map, Polynomial.derivative_map]
      change MvPolynomial.eval _ (commRingResultantNorm _ _) = _
      rw [← map_commRingResultantNorm _ _ _ G₀ _ hG.monic, MvPolynomial.map_eval]
    have hdvd1 : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have hdvd2 : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨isCommRingBivariateForm_map hG σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : PrimeFieldClosure p), 1] = wittConstCoeff.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, hRmod]
      exact hnd r1 hdvd1
    · rw [show ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))] =
          wittConstCoeff.comp σ ∘ ![z 0, z 2] by
        ext i; fin_cases i <;> rfl, hRmod]
      exact hnd r2 hdvd2
    · have h := MvPolynomial.map_eval σ z (fiveVarRelation G₀ m0 q)
      rw [hrel q, map_zero] at h
      rw [fiveVarRelation_map]
      exact h.symm

end GoodPrimeModelReduction

/-! ### Good-Prime Selection for Common-Divisor Resultant Bounds (`P.M42691`) -/

section GoodPrimeGcdBounds

-- Project 11 · P.M42691 · lines 13–117
/-- Sum of total degrees of `resultantNorm G (diffForm ...)` and `resultantNorm G (derivative G)`.
(`w722248`) -/
def resultantTotalDegSum (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

/-- Height constant for `exists_good_prime_gcd_deg_lt`. (`w713290`) -/
def gcdDegGoodPrimeConst (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * resultantTotalDegSum a N + 2) *
    (cr a N d * (a * N + N + a + 6) + 2 * resultantTotalDegSum a N + 3)

section DiffFormHeightHelpers

variable {F : Type} [Field F] [NumberField F]

-- w645323
private theorem logHouse_coeff_derivative_le {a N : ℕ} {G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : IsCommRingBivariateForm a N G₀) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hGΛ : ∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative G₀).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [coeff_derivative_bivariate, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := logHouse_natCast_le (F := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [logHouse_mul_le ((i : F) + 1) (((G₀.coeff (i + 1)).coeff m : 𝓞 F) : F),
      hGΛ (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show G₀.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), house_zero]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

-- w210230
private theorem logHouse_coeff_commRingDiffForm_le {a N : ℕ}
    {G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsCommRingBivariateForm a N G₀) (_ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (hlam : lam.IsHomogeneous (a - 1))
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hGΛ : ∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((commRingDiffForm G₀ α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hbase : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house
        (((MvPolynomial.C γ * MvPolynomial.pderiv k (G₀.coeff i)).coeff m : 𝓞 F) : F))) ≤
        2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (G₀.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, logHouse_zero]
      exact hbase
    have hdeg := exponent_sum_le_of_isCommRingBivariateForm hG i (MvPolynomial.mem_support_iff.2 hc)
    have hmk : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at hdeg ⊢ <;> omega
    have hcast := logHouse_natCast_le (F := F) (m k + 1)
    push_cast at hcast ⊢
    linarith [logHouse_mul_le (γ : F)
        ((((G₀.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      logHouse_mul_le (((G₀.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      hGΛ i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (G₀.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := homogeneous_support_card_le (hlam.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := logHouse_sum_le lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (G₀.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hv
    · rw [mul_comm (G₀.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := logHouse_natCast_le (F := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [logHouse_mul_le ((lam.coeff v : 𝓞 F) : F)
            (((i : F) + 1) * (((G₀.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          logHouse_mul_le ((i : F) + 1) (((G₀.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, hGΛ (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show G₀.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), house_zero]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [logHouse_zero]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [coeff_commRingDiffForm]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := logHouse_add_le (by positivity) (logHouse_add_le hbase h0 h1) hL
  linarith

end DiffFormHeightHelpers

-- w010386
private theorem map_commRingResultantNorm_field {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (commRingResultantNorm G H) =
      resultantNorm (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  map_commRingResultantNorm (𝓞 F) K f G H hG

-- Project 11 · P.M42691 · lines 118–309
/-- Good-prime selection preserving the common-divisor resultant degree bound
`h.totalDegree + 2 * N < a * N * (N - 1)` in characteristic `p`. (`w743438`) -/
theorem exists_good_prime_gcd_deg_lt :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F)
      (lam₀ : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
      IsCommRingBivariateForm a N G₀ →
      ModelData a N (integralFormToField G₀) (α₁ : F) (β₁ : F)
        (lam₀.map (algebraMap (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1]
        (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((lam₀.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧
        integerLogHeight E ≤ (gcdDegGoodPrimeConst resultantLogHouseConst) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
          wittPrimeCutoff a N d < p →
          ∀ h : BivariatePoly (PrimeFieldClosure p),
            h ∣ resultantNorm (reduceIntegralFormModP σ G₀)
              (derivative (reduceIntegralFormModP σ G₀)) →
            h ∣ resultantNorm (reduceIntegralFormModP σ G₀)
              (diffForm (reduceIntegralFormModP σ G₀) (wittConstCoeff (σ α₁))
                (wittConstCoeff (σ β₁)) (lam₀.map (wittConstCoeff.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd G₀ α₁ β₁ lam₀ Λ hΛ hG hD h01 hGΛ hαΛ hβΛ hlamΛ
  classical
  set cr := resultantLogHouseConst a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hDdeg⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := commRingResultantNorm G₀ (derivative G₀)
  set Φ := commRingResultantNorm G₀ (commRingDiffForm G₀ α₁ β₁ lam₀)
  have hΔmap : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      resultantNorm (G₀.map (MvPolynomial.map f)) (derivative (G₀.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [map_commRingResultantNorm_field f hG.monic, Polynomial.derivative_map]
  have hΦmap : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      resultantNorm (G₀.map (MvPolynomial.map f))
        (diffForm (G₀.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f lam₀)) := by
    intro K _ f
    rw [map_commRingResultantNorm_field f hG.monic, map_commRingDiffForm]
    rfl
  have hΔF := hΔmap F (algebraMap (𝓞 F) F)
  have hΦF := hΦmap F (algebraMap (𝓞 F) F)
  have hΔFh : (resultantNorm (integralFormToField G₀)
      (derivative (integralFormToField G₀))).IsHomogeneous D :=
    hDdeg ▸ resultantNorm_derivative_isHomogeneous hD.form
  have hΦFh : (resultantNorm (integralFormToField G₀)
      (diffForm (integralFormToField G₀) (α₁ : F) (β₁ : F)
        (lam₀.map (algebraMap (𝓞 F) F)))).IsHomogeneous e :=
    he ▸ resultantNorm_diffForm_isHomogeneous hD.form hD.a1 hD.lamHom (α₁ : F) (β₁ : F)
  have hΔh : Δ.IsHomogeneous D := is_homogeneous_of_map_injective hinj (hΔF ▸ hΔFh)
  have hΦh : Φ.IsHomogeneous e := is_homogeneous_of_map_injective hinj (hΦF ▸ hΦFh)
  have hlam : lam₀.IsHomogeneous (a - 1) := is_homogeneous_of_map_injective hinj hD.lamHom
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have hL0 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have hGΛL : ∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [hGΛ i m]
  have hΔB := logHouse_commRingResultantNorm_le a N d F hd G₀ (derivative G₀) L hL0 hG
    ((Polynomial.natDegree_derivative_le G₀).trans (by rw [hG.natDegree_eq]; omega))
    (fun i => (coeff_derivative_isHomogeneous hG i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    hGΛL (fun i m => by linarith [logHouse_coeff_derivative_le hG hΛ hGΛ i m])
  have hΦB := logHouse_commRingResultantNorm_le a N d F hd G₀ (commRingDiffForm G₀ α₁ β₁ lam₀) L
    hL0 hG
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_commRingDiffForm_eq_zero hG hi.le)
    (fun i => (commRingDiffForm_isHomogeneous hG hD.a1 hlam α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    hGΛL (fun i m => logHouse_coeff_commRingDiffForm_le hG hD.a1 hlam hΛ hGΛ hαΛ hβΛ hlamΛ i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have hl0 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((dehomogenize P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := exists_coeff_eq_dehomogenize_coeff hP k
    exact hm ▸ hb m
  set A := sylvesterMatrix e D (dehomogenize Δ) (dehomogenize Φ)
  have hAB : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hΔh hΔB _
      · rw [logHouse_zero]
        exact hl0
    | right j =>
      simp only [A, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hΦh hΦB _
      · rw [logHouse_zero]
        exact hl0
  obtain ⟨E₁, hE1ne, hE1le, hrank1⟩ :=
    exists_rank_preserving_norm d F hd (e + D) (e + D) A l hl0 hAB
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (dehomogenize Δ).coeff D
  obtain ⟨E₂, hE2ne, hE2le, hrank2⟩ :=
    exists_rank_preserving_norm d F hd 1 1 A₀ l hl0 (fun _ _ => hentry _ _ hΔh hΔB D)
  refine ⟨E₁ * E₂, mul_ne_zero hE1ne hE2ne, ?_, ?_⟩
  · have hS : resultantTotalDegSum a N = e + D := by rw [resultantTotalDegSum, he, hDdeg]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have hlC : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have heD0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlog1 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have hlog2 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : integerLogHeight E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hE1le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : integerLogHeight E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hE2le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hGcast : ((gcdDegGoodPrimeConst resultantLogHouseConst a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [gcdDegGoodPrimeConst, hS, C, cr]
      push_cast
      ring
    calc integerLogHeight (E₁ * E₂) ≤ integerLogHeight E₁ + integerLogHeight E₂ :=
          integerLogHeight_mul_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((gcdDegGoodPrimeConst resultantLogHouseConst a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hGcast]
        push_cast
        ring
  · intro p _ σ hpE _ h hdiv1 hdiv2
    set φp : 𝓞 F →+* PrimeFieldClosure p := wittConstCoeff.comp σ
    have hpne : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : PrimeFieldClosure p) ≠ 0 := fun E hE h0 =>
      hpE (((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).1 h0).trans hE)
    have hΔp : MvPolynomial.map φp Δ =
        resultantNorm (reduceIntegralFormModP σ G₀) (derivative (reduceIntegralFormModP σ G₀)) := by
      rw [reduceIntegralFormModP_eq_map]
      exact hΔmap (PrimeFieldClosure p) φp
    have hΦp : MvPolynomial.map φp Φ =
        resultantNorm (reduceIntegralFormModP σ G₀)
          (diffForm (reduceIntegralFormModP σ G₀) (wittConstCoeff (σ α₁))
            (wittConstCoeff (σ β₁)) (lam₀.map (wittConstCoeff.comp σ))) := by
      rw [reduceIntegralFormModP_eq_map]
      exact hΦmap (PrimeFieldClosure p) φp
    rw [← hΔp] at hdiv1
    rw [← hΦp] at hdiv2
    have hΔph := hΔh.map φp
    have hΦph := hΦh.map φp
    have hcF : (dehomogenize (resultantNorm (integralFormToField G₀)
        (derivative (integralFormToField G₀)))).coeff D ≠ 0 := by
      rwa [← eval_zero_one_eq_coeff_dehomogenize hΔFh]
    have h01p : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [eval_zero_one_eq_coeff_dehomogenize hΔph, ← map_dehomogenize, Polynomial.coeff_map]
      intro h0
      have hr := hrank2 (PrimeFieldClosure p) φp (hpne E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, map_dehomogenize, hΔF] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hΔpne : dehomogenize (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply h01p
      rw [eval_zero_one_eq_coeff_dehomogenize hΔph, h0, Polynomial.coeff_zero]
    have hdeg_le := total_degree_le_nat_degree_dehomogenize hΔph h01p hdiv1
    have hD1 := natDegree_common_divisor_add_rank_le (e := e)
      ((nat_degree_dehomogenize_le_total_degree _).trans hΔph.totalDegree_le) hΔpne
      ((nat_degree_dehomogenize_le_total_degree _).trans hΦph.totalDegree_le)
      (map_dvd dehomogenize hdiv1) (map_dvd dehomogenize hdiv2)
    have hAp : A.map φp = sylvesterMatrix e D (dehomogenize (MvPolynomial.map φp Δ))
        (dehomogenize (MvPolynomial.map φp Φ)) := by
      rw [sylvesterMatrix_map, map_dehomogenize, map_dehomogenize]
    have hAF : A.map (algebraMap (𝓞 F) F) = sylvesterMatrix e D
        (dehomogenize (resultantNorm (integralFormToField G₀)
          (derivative (integralFormToField G₀))))
        (dehomogenize (resultantNorm (integralFormToField G₀)
          (diffForm (integralFormToField G₀) (α₁ : F) (β₁ : F)
            (lam₀.map (algebraMap (𝓞 F) F))))) := by
      rw [sylvesterMatrix_map, map_dehomogenize, map_dehomogenize, hΔF, hΦF]
    have hΔFne : dehomogenize (resultantNorm (integralFormToField G₀)
        (derivative (integralFormToField G₀))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have hF1 := le_natDegree_gcd_add_sylvester_rank (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((nat_degree_dehomogenize_le_total_degree _).trans hΔFh.totalDegree_le) hcF) hΔFne
      ((nat_degree_dehomogenize_le_total_degree _).trans hΦFh.totalDegree_le)
    have hC := nat_degree_gcd_dehomogenize_add_lt hΔFh hΦFh hD.R hΔFne
    have hrank := hrank1 (PrimeFieldClosure p) φp (hpne E₁ (dvd_mul_right _ _))
    rw [hAp, hAF] at hrank
    omega

end GoodPrimeGcdBounds

/-! ### Good-Prime Selection for Irreducibility and `FieldModelData` (`P.M17409`) -/

section GoodPrimeIrreducibility

-- Project 11 · P.M17409 · lines 13–102
/-- Height constant for `exists_good_prime_irreducible`. (`w450743`) -/
def irredGoodPrimeConst (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + wronskianMatrixCols a N) *
      (wronskianEntryHouseBound a N + (3 * N + 1) * (3 * a * N + 1) +
        wronskianMatrixCols a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + syzygyMatrixCols a N) *
      (wronskianEntryHouseBound a N + (2 * N + 1) * (2 * a * N + 1) +
        syzygyMatrixCols a N + 3)

-- w937131
private theorem le_wittPrimeCutoff {a N d : ℕ} (ha : 1 ≤ a) : N ≤ wittPrimeCutoff a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold wittPrimeCutoff wittTotalWeightBound
  nlinarith

-- w692637
private theorem mul_log_matrix_bound_le (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

/-- Good-prime selection preserving irreducibility of `reduceIntegralFormModP σ G₀` over
`PrimeFieldClosure p`. (`w733023`) -/
theorem exists_good_prime_irreducible :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F)
      (lam₀ : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
      IsCommRingBivariateForm a N G₀ →
      ModelData a N (integralFormToField G₀) (α₁ : F) (β₁ : F)
        (lam₀.map (algebraMap (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1]
        (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ integerLogHeight E ≤ irredGoodPrimeConst a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
          wittPrimeCutoff a N d < p → Irreducible (reduceIntegralFormModP σ G₀) := by
  intro a N d F _ _ hd G₀ α₁ β₁ lam₀ Λ hΛ hG hD _ hGΛ
  have hN1 : 1 ≤ N := by have := hD.N2; omega
  have hC : 1 ≤ wronskianEntryHouseBound a N :=
    Nat.succ_le_of_lt (by unfold wronskianEntryHouseBound; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (wronskianEntryHouseBound a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ wronskianEntryHouseBound a N)
    linarith
  obtain ⟨hWΛ, hSΛ⟩ := logHouse_wronskian_and_syzygy_le a N F G₀ Λ hΛ hG hGΛ
  obtain ⟨EW, hEWne, hEWle, hWrank⟩ := exists_rank_preserving_norm d F hd _ _
    (wronskianMatrix a N (dehomogenizeCommRingForm G₀)) _ hl hWΛ
  obtain ⟨ES, hESne, hESle, hSrank⟩ := exists_rank_preserving_norm d F hd _ _
    (syzygyMatrix a N (dehomogenizeCommRingForm G₀)) _ hl hSΛ
  have hGF : IsBivariateForm a N (integralFormToField G₀) :=
    isBivariateForm_map_of_isCommRingBivariateForm hG (algebraMap (𝓞 F) F)
  have hdehomF : (dehomogenizeCommRingForm G₀).map (mapRingHom (algebraMap (𝓞 F) F)) =
      dehomogenizeForm (integralFormToField G₀) :=
    (dehomogenizeCommRingForm_map _ G₀).symm
  obtain ⟨hGFmon, hGFdeg, hbF, -⟩ := dehomogenizeForm_spec hGF
  have hirr := irreducible_dehomogenizeForm (isBivariateForm_map (algebraMap F (AlgebraicClosure F)) hGF)
    hD.irred
  rw [show dehomogenizeForm _ = _ from dehomogenizeCommRingForm_map _ _] at hirr
  obtain ⟨hWuniq, hSuniq⟩ := wronskian_and_syzygy_charZero_uniqueness F N _ hGFmon hGFdeg hN1 hirr
  obtain ⟨hWr, -, hSr, -⟩ := wronskian_and_syzygy_rank_dichotomy a N (𝓞 F)
    (dehomogenizeCommRingForm G₀) F (algebraMap (𝓞 F) F) hN1 (by rw [hdehomF]; exact hbF)
  rw [hdehomF] at hWr hSr
  have hWleF := hWr fun u w hu _ hR => hWuniq u w hu.1 hR
  have hSleF := hSr fun x y hx hy hxy => hSuniq x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨EW * ES, mul_ne_zero hEWne hESne, ?_, fun p _ σ hpE hkp => ?_⟩
  · calc integerLogHeight (EW * ES) ≤ integerLogHeight EW + integerLogHeight ES :=
          integerLogHeight_mul_le _ _
      _ ≤ _ := add_le_add (hEWle.trans (mul_log_matrix_bound_le _ _ _ _ Λ hΛ))
          (hESle.trans (mul_log_matrix_bound_le _ _ _ _ Λ hΛ))
      _ = (irredGoodPrimeConst a N d : ℝ) * (1 + Λ) := by
          unfold irredGoodPrimeConst; push_cast; ring
  have hne : ∀ E : ℤ, E ∣ EW * ES → (E : PrimeFieldClosure p) ≠ 0 := fun E hE h =>
    hpE (((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).mp h).trans hE)
  have rW := hWrank (PrimeFieldClosure p) (wittConstCoeff.comp σ) (hne EW (dvd_mul_right EW ES))
  have rS := hSrank (PrimeFieldClosure p) (wittConstCoeff.comp σ) (hne ES (dvd_mul_left ES EW))
  have hGp : IsBivariateForm a N (reduceIntegralFormModP σ G₀) := by
    rw [reduceIntegralFormModP_eq_map]
    exact isBivariateForm_map_of_isCommRingBivariateForm hG _
  have hdehomp : (dehomogenizeCommRingForm G₀).map (mapRingHom (wittConstCoeff.comp σ)) =
      dehomogenizeForm (reduceIntegralFormModP σ G₀) := by
    rw [reduceIntegralFormModP_eq_map]
    exact (dehomogenizeCommRingForm_map _ G₀).symm
  obtain ⟨-, hnp, hbP, hwp⟩ := dehomogenizeForm_spec hGp
  obtain ⟨-, hWrP, -, hSrP⟩ := wronskian_and_syzygy_rank_dichotomy a N (𝓞 F)
    (dehomogenizeCommRingForm G₀) (PrimeFieldClosure p) (wittConstCoeff.comp σ) hN1
    (by rw [hdehomp]; exact hbP)
  rw [hdehomp] at hWrP hSrP
  have hNp : N < p := (le_wittPrimeCutoff hD.a1).trans_lt hkp
  by_contra hni
  rw [hGp.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hni fun h1 => by
    have := hGp.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨hderiv, hdisj⟩ := wronskian_or_syzygy_of_reducible (PrimeFieldClosure p) p a N _
    (dehomogenizeForm f) (dehomogenizeForm g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold dehomogenizeForm; rw [hf.natDegree_map]; omega)
    (by unfold dehomogenizeForm; rw [hg.natDegree_map]; omega)
    hnp hNp hwp
  rcases hdisj with ⟨u, w, hu, hw, hR, hnt⟩ | ⟨x, y, hx, hy, hxy, hnt⟩
  · have := hWrP hderiv u w hu hw hR hnt; omega
  · have := hSrP x y hx hy hxy hnt; omega

-- Project 11 · P.M17409 · lines 104–139
/-- Sum of two height-constant functions `(cg, ci)`. (`w639034`) -/
def fieldModelGoodPrimeConst (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

/-- Combined good-prime selection producing a nonzero integer `E` such that every prime
`p > wittPrimeCutoff a N d` not dividing `E` yields `FieldModelData` for
`reduceIntegralFormModP σ G₀`. (`w658254`) -/
theorem exists_good_prime_fieldModelData :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F)
      (lam₀ : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
      IsCommRingBivariateForm a N G₀ →
      ModelData a N (integralFormToField G₀) (α₁ : F) (β₁ : F)
        (lam₀.map (algebraMap (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1]
        (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((lam₀.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧
        integerLogHeight E ≤
          (fieldModelGoodPrimeConst (gcdDegGoodPrimeConst resultantLogHouseConst)
            irredGoodPrimeConst) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
          wittPrimeCutoff a N d < p →
          FieldModelData a N (reduceIntegralFormModP σ G₀) (wittConstCoeff (σ α₁))
            (wittConstCoeff (σ β₁)) (lam₀.map (wittConstCoeff.comp σ)) := by
  intro a N d F _ _ hd G₀ α₁ β₁ lam₀ Λ hΛ hG hD h01 hGΛ hαΛ hβΛ hlamΛ
  obtain ⟨Eg, hEgne, hEgle, hEg⟩ :=
    exists_good_prime_gcd_deg_lt a N d F hd G₀ α₁ β₁ lam₀ Λ hΛ hG hD h01 hGΛ hαΛ hβΛ hlamΛ
  obtain ⟨Ei, hEine, hEile, hEi⟩ :=
    exists_good_prime_irreducible a N d F hd G₀ α₁ β₁ lam₀ Λ hΛ hG hD h01 hGΛ
  refine ⟨Eg * Ei, mul_ne_zero hEgne hEine, ?_, fun p _ σ hpE hkp => ?_⟩
  · calc integerLogHeight (Eg * Ei) ≤ integerLogHeight Eg + integerLogHeight Ei :=
          integerLogHeight_mul_le _ _
      _ ≤ _ := add_le_add hEgle hEile
      _ = _ := by simp only [fieldModelGoodPrimeConst, Nat.cast_add]; ring
  have hlam : lam₀.IsHomogeneous (a - 1) :=
    is_homogeneous_of_map_injective (IsFractionRing.injective (𝓞 F) F) hD.lamHom
  refine ⟨hD.a1, hD.N2, ?_, hlam.map _,
    hEi p σ (fun h => hpE (dvd_mul_of_dvd_right h Eg)) hkp,
    hEg p σ (fun h => hpE (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [reduceIntegralFormModP_eq_map]
  exact isBivariateForm_map_of_isCommRingBivariateForm hG _

end GoodPrimeIrreducibility

end MordellPlaneCurvesReading.Arith
