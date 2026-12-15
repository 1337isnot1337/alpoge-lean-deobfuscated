import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Arith.DepthTwoCalculus
import MordellPlaneCurves.Arith.ModelSpecs
import MordellPlaneCurves.Arith.WeightedBivariate
import MordellPlaneCurves.Arith.WeightedHomogeneous
import MordellPlaneCurves.Arith.WeightedRemainder

/-!
# Characteristic-p Model Approximation and Depth-Two Embeddings

Reading edition of project 11 `P.M10611` Layer 3/4 characteristic-`p` auxiliary witness modules:
- `P.M55147` (lines 1–405): derivation and Euler identities on `(BivariatePoly K)[X]` and
  `K[X][X]`, homogeneous degree bounds for `derivative` and `diffForm`, and construction of
  `CharPModelSpec` from `DepthTwoLiftInput` (`exists_charPModelSpec_of_depthTwoLiftInput` /
  `w145450`). Note: `P.M55147`'s `w938222` is already provided by `WeightedBivariate.coeff_coeffDeriv`.
- `P.M36808` (lines 1–206): three-variable and five-variable depth-two Witt embeddings, support
  weight bounds for `embedDepthTwoToFiveVar` (`embedDepthTwoToFiveVar_mem_weightAtMost` /
  `w125977`, `embedDepthTwoToFiveVar_mem_weightAtMost_both` / `w827940`), and restriction of
  five-slot Witt relations (`eval_restrictFiveVarWittCoeffs_threeVarDepthTwoFormCoeff` / `w476158`).
- `P.M99363` (lines 1–246): `depthTwoDeriv` formulas on `liftThreeVarToDepthTwo` and
  level-one Witt coefficients, together with weighted homogeneity and nonvanishing evaluation
  consequences (`depthTwo_wittCoeffOne_and_eval_props` / `w623083`).

Original `w*` identifiers are noted on every declaration so downstream `P.M10611` modules can
import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

/-! ### Characteristic-`p` Model Construction from `DepthTwoLiftInput` (`P.M55147`) -/

section CharPModelConstruction

variable {K : Type} [Field K]

-- Project 11 · P.M55147 · lines 18–68

-- w053389
private theorem coeffDeriv_add (u v : K[X][X]) : coeffDeriv (u + v) = coeffDeriv u + coeffDeriv v := by
  ext1 i
  simp [coeff_coeffDeriv]

-- w960430
private theorem coeffDeriv_mul_X (u : K[X][X]) : coeffDeriv (u * X) = coeffDeriv u * X := by
  ext1 i
  rcases i with _ | i <;> simp [coeff_coeffDeriv]

-- w709904
private theorem coeffDeriv_mul_C (u : K[X][X]) (c : K[X]) :
    coeffDeriv (u * C c) = coeffDeriv u * C c + u * C (derivative c) := by
  ext1 i
  simp [coeff_coeffDeriv, coeff_mul_C, Polynomial.derivative_mul]

-- w302315
private theorem derivative_dehomogenizeBivariate (F : BivariatePoly K) :
    derivative (dehomogenizeBivariate F) = dehomogenizeBivariate (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeBivariate]
  | add P Q hP hQ =>
    simp only [dehomogenizeBivariate, map_add] at *
    rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenizeBivariate, map_mul, Polynomial.derivative_mul, Derivation.leibniz,
      smul_eq_mul, map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

-- w245285
private theorem derivative_dehomogenizeThreeVar (P : MvPolynomial (Fin 3) K) :
    derivative (dehomogenizeThreeVar P) = dehomogenizeThreeVar (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeThreeVar]
  | add P Q hP hQ =>
    simp only [dehomogenizeThreeVar, map_add] at *
    rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenizeThreeVar, map_mul, Polynomial.derivative_mul, Derivation.leibniz,
      smul_eq_mul, map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring
    · simp [MvPolynomial.pderiv_X]
      ring

-- w215389
private theorem coeffDeriv_dehomogenizeThreeVar (P : MvPolynomial (Fin 3) K) :
    coeffDeriv (dehomogenizeThreeVar P) = dehomogenizeThreeVar (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeThreeVar, Polynomial.algebraMap_apply, coeffDeriv_C]
  | add P Q hP hQ =>
    simp only [dehomogenizeThreeVar, map_add, coeffDeriv_add] at *
    rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenizeThreeVar, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, coeffDeriv_mul_X, hP]
      ring
    · simp [MvPolynomial.pderiv_X, coeffDeriv_mul_C, hP]
      ring

-- Project 11 · P.M55147 · lines 70–75
/-- Coefficient `n` of `pderivPoly i G` for `G : (BivariatePoly K)[X]`. (`w110176`) -/
theorem coeff_pderivPoly_bivariate (i : Fin 2) (G : (BivariatePoly K)[X]) (n : ℕ) :
    (pderivPoly i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [pderivPoly, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

-- Project 11 · P.M55147 · lines 77–250

-- w708261
private theorem derivative_dehomogenizeForm (G : (BivariatePoly K)[X]) :
    derivative (dehomogenizeForm G) = dehomogenizeForm (derivative G) := by
  simp only [dehomogenizeForm, derivative_map]

-- w012693
private theorem dehomogenizeForm_pderivPoly_one_eq (G : (BivariatePoly K)[X]) :
    dehomogenizeForm (pderivPoly 1 G) = coeffDeriv (dehomogenizeForm G) := by
  ext1 n
  rw [coeff_dehomogenizeForm, coeff_coeffDeriv, coeff_dehomogenizeForm, coeff_pderivPoly_bivariate,
    derivative_dehomogenizeBivariate]

-- w841639
private theorem coeff_X_mul_derivative {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

-- w571069
private theorem bivariateForm_euler_eq {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) :
    C (MvPolynomial.X 0) * pderivPoly 0 G + C (MvPolynomial.X 1) * pderivPoly 1 G +
      C (a : BivariatePoly K) * (X * derivative G) = C ((a * N : ℕ) : BivariatePoly K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeff_pderivPoly_bivariate, coeff_X_mul_derivative]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : BivariatePoly K) + (a : BivariatePoly K) * n =
        ((a * N : ℕ) : BivariatePoly K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp

-- w504006
private theorem dehomogenizeForm_euler_eq {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) :
    dehomogenizeForm (pderivPoly 0 G) + C X * coeffDeriv (dehomogenizeForm G) +
      C (a : K[X]) * (X * derivative (dehomogenizeForm G)) =
      C ((a * N : ℕ) : K[X]) * dehomogenizeForm G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (bivariateForm_euler_eq hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← dehomogenizeForm_pderivPoly_one_eq]
  simpa [dehomogenizeForm] using e

-- w160218 (private copy here; public version in `P.M36808` below as `homogenizeToThreeVars_map`)
private theorem homogenizeToThreeVars_map_aux {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (homogenizeToThreeVars G) =
      homogenizeToThreeVars (G.map (MvPolynomial.map f)) := by
  simp only [homogenizeToThreeVars, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

-- w437263
private theorem dehomogenizeThreeVar_homogenizeToThreeVars (G : (BivariatePoly K)[X]) :
    dehomogenizeThreeVar (homogenizeToThreeVars G) = dehomogenizeForm G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [dehomogenizeForm, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

-- w443658
private theorem weightedDegLe_iff_coeff_coeff_ne_zero {a : ℕ} {n : ℤ} {u : K[X][X]} :
    WeightedDegLe a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

-- w538500
private theorem weightedDegLe_C_mul {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : WeightedDegLe a n u)
    (c : K[X]) : WeightedDegLe a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using WeightedDegLe.zero (K := K) (a := a) _
  · exact (WeightedDegLe.C_mul_iff hc).mpr hu

-- w335483
private theorem weightedDegLe_sum {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, WeightedDegLe a n (f i)) : WeightedDegLe a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (WeightedDegLe a n) (fun _ _ => WeightedDegLe.add)
    (WeightedDegLe.zero n) hf

-- w372360
private theorem weightedDegLe_pow_aux {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : WeightedDegLe a n u)
    (k : ℕ) : WeightedDegLe a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using WeightedDegLe.C_X_pow_mul_X_pow (K := K) (a := a) 0 0
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul hu using 1
    push_cast
    ring

-- w179830
private theorem weightedDegLe_dehomogenizeForm {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) : WeightedDegLe a (a * N) (dehomogenizeForm G) := by
  intro i hi
  rw [coeff_dehomogenizeForm] at hi ⊢
  by_cases hle : i ≤ N
  · have h1 := natDegree_dehomogenizeBivariate_le (hG.hom i hle)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hle]
    have h3 : ((dehomogenizeBivariate (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [dehomogenizeBivariate])).elim

-- w206485
private theorem dehomogenizeThreeVar_eq_sum (P : MvPolynomial (Fin 3) K) :
    dehomogenizeThreeVar P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [dehomogenizeThreeVar, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]
  ring

-- w753553
private theorem weightedDegLe_dehomogenizeThreeVar {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (threeVarWeights a) e) :
    WeightedDegLe a e (dehomogenizeThreeVar P) := by
  rw [weightedDegLe_iff_coeff_coeff_ne_zero]
  intro i j hij
  rw [dehomogenizeThreeVar_eq_sum, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, threeVarWeights]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

-- w159106
private def normDiscMultiplier (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

-- w629724
private theorem dvd_C_norm_sub_multiplier_mul_derivative (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      normDiscMultiplier G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have hdeg : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at hχ
  have hb : AdjoinRoot.mk G (normDiscMultiplier G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [normDiscMultiplier, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * hχ

-- w709883
private theorem weightedDegLe_normDiscMultiplier {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (hdeg : G.natDegree = N) (hN : 1 ≤ N) (hw : WeightedDegLe a (a * N) G) :
    WeightedDegLe a (a * (N - 1) * (N - 1)) (normDiscMultiplier G hG) := by
  have hw' : WeightedDegLe a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : WeightedDegLe a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.derivative_le using 1
    push_cast [Nat.cast_sub hN]
    ring
  refine weightedDegLe_sum _ _ fun k hk => ?_
  rw [Finset.mem_range, hdeg] at hk
  refine WeightedDegLe.mono ?_ (weightedDegLe_C_mul (weightedDegLe_pow_aux hd k) _)
  have h1 := natDegree_charpoly_leftMulMatrix_coeff_le hG hdeg hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]
    congr 1
    omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

-- w195070
private theorem isHomogeneous_natCast_add_one (n : ℕ) :
    ((n : BivariatePoly K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

-- Project 11 · P.M55147 · lines 252–404

/-- Coefficient `i` of `derivative G` is homogeneous of degree `a * (N - 1) - a * i` when
`IsBivariateForm a N G`. (`w736480`) -/
theorem coeff_derivative_isHomogeneous_of_isBivariateForm {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (isHomogeneous_natCast_add_one (K := K) i) using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Coefficient `i` of `derivative G` vanishes when `a * (N - 1) < a * i`. (`w916418`) -/
theorem coeff_derivative_eq_zero_of_mul_lt {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) {i : ℕ} (hi : a * (N - 1) < a * i) :
    (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

/-- Explicit coefficient formula for `diffForm G α β lam`. (`w497032`) -/
theorem coeff_diffForm (G : (BivariatePoly K)[X]) (α β : K) (lam : BivariatePoly K) (i : ℕ) :
    (diffForm G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) +
      lam * (G.coeff (i + 1) * ((i : BivariatePoly K) + 1)) := by
  simp [diffForm, coeff_pderivPoly_bivariate, coeff_derivative]

-- w664476
private theorem coeff_diffForm_eq_zero_of_le {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) (α β : K) (lam : BivariatePoly K) {i : ℕ} (hi : N ≤ i) :
    (diffForm G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [coeff_diffForm, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

-- w809803
private theorem coeff_diffForm_isHomogeneous {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) (ha : 1 ≤ a) (α β : K) {lam : BivariatePoly K}
    (hlam : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((diffForm G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have hle : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 hle
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have t3 := hlam.mul ((hG.hom (i + 1) hi).mul (isHomogeneous_natCast_add_one (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at t3
    rw [coeff_diffForm]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at t3
    exact (t1.add t2).add t3
  · rw [coeff_diffForm_eq_zero_of_le hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Coefficient `i` of `diffForm G α β lam` vanishes when `a * N - 1 < a * i`. (`w834486`) -/
theorem coeff_diffForm_eq_zero_of_mul_lt {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) (ha : 1 ≤ a) (α β : K) (lam : BivariatePoly K) {i : ℕ}
    (hi : a * N - 1 < a * i) : (diffForm G α β lam).coeff i = 0 := by
  refine coeff_diffForm_eq_zero_of_le hG α β lam (not_lt.mp fun h => ?_)
  have hle : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at hle
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

-- w159067
private theorem dehomogenizeForm_diffForm (G : (BivariatePoly K)[X]) (α β : K)
    (lam : BivariatePoly K) :
    dehomogenizeForm (diffForm G α β lam) =
      C (C α) * dehomogenizeForm (pderivPoly 0 G) + C (C β) * coeffDeriv (dehomogenizeForm G) +
        C (dehomogenizeBivariate lam) * derivative (dehomogenizeForm G) := by
  rw [← dehomogenizeForm_pderivPoly_one_eq, derivative_dehomogenizeForm]
  simp [diffForm, dehomogenizeForm, dehomogenizeBivariate, Polynomial.map_add, Polynomial.map_mul]

/-- Construct a `CharPModelSpec` witness from `DepthTwoLiftInput`. (`w145450`) -/
theorem exists_charPModelSpec_of_depthTwoLiftInput {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [IsAlgClosed K] [CharP K p] {a N : ℕ}
    {G₀ : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : DepthTwoLiftInput p K a N G₀ C0) :
    ∃ b : K[X][X], CharPModelSpec p a N (dehomogenizeForm (G₀.map (MvPolynomial.map wittConstCoeff)))
      b (dehomogenizeThreeVar C0)
      (dehomogenizeBivariate (resultantNorm (G₀.map (MvPolynomial.map wittConstCoeff))
        (derivative (G₀.map (MvPolynomial.map wittConstCoeff))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.modelData
  set G := G₀.map (MvPolynomial.map (wittConstCoeff (p := p) (K := K))) with hG_def
  have hF := hd.form
  have hm := dehomogenizeForm_monic hF
  have hdeg := natDegree_dehomogenizeForm hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := resultantNorm_isHomogeneous hF (coeff_derivative_isHomogeneous_of_isBivariateForm hF)
    fun i hi => coeff_derivative_eq_zero_of_mul_lt hF hi
  have hΦ := resultantNorm_isHomogeneous hF
    (coeff_diffForm_isHomogeneous hF ha α β hd.lamHom)
    fun i hi => coeff_diffForm_eq_zero_of_mul_lt hF ha α β lam hi
  have hnorm : dehomogenizeBivariate (resultantNorm G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (dehomogenizeForm G) (derivative (dehomogenizeForm G))) := by
    rw [derivative_dehomogenizeForm]
    exact map_norm_adjoinRoot (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have hΔdeg : (dehomogenizeBivariate (resultantNorm G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [natDegree_dehomogenizeBivariate_eq hD hL.nonzeroAt01]
    ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨normDiscMultiplier _ hm, ha, hN2, hm, hdeg, weightedDegLe_dehomogenizeForm hF,
    irreducible_dehomogenizeForm hF hd.irreducible, hnorm, hΔdeg,
    weightedDegLe_normDiscMultiplier hm hdeg (by omega) (weightedDegLe_dehomogenizeForm hF),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]
    exact dvd_C_norm_sub_multiplier_mul_derivative _ hm
  · convert weightedDegLe_dehomogenizeThreeVar hL.c0Hom using 1
    push_cast
    ring
  · have h1 : dehomogenizeThreeVar (MvPolynomial.pderiv 1 (homogenizeToThreeVars G)) =
        derivative (dehomogenizeForm G) := by
      rw [← derivative_dehomogenizeThreeVar, dehomogenizeThreeVar_homogenizeToThreeVars]
    have h2 := dehomogenizeThreeVar_homogenizeToThreeVars G
    have h3 : dehomogenizeThreeVar (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [dehomogenizeThreeVar]
    rw [derivative_dehomogenizeThreeVar, hL.pderivC0 1, homogenizeToThreeVars_map_aux, ← hG_def]
    simp only [dehomogenizeThreeVar] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : dehomogenizeThreeVar (MvPolynomial.pderiv 2 (homogenizeToThreeVars G)) =
        coeffDeriv (dehomogenizeForm G) := by
      rw [← coeffDeriv_dehomogenizeThreeVar, dehomogenizeThreeVar_homogenizeToThreeVars]
    have h2 := dehomogenizeThreeVar_homogenizeToThreeVars G
    have h3 : dehomogenizeThreeVar (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [dehomogenizeThreeVar]
    rw [coeffDeriv_dehomogenizeThreeVar, hL.pderivC0 2, homogenizeToThreeVars_map_aux, ← hG_def]
    simp only [dehomogenizeThreeVar] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, cXPowPred]
  · refine ⟨C (dehomogenizeBivariate lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ hΦ_dvd => ?_⟩
    have key : AdjoinRoot.mk (dehomogenizeForm G)
        ((C (dehomogenizeBivariate lam) - C (C ((a : K) * α)) * X) *
            derivative (dehomogenizeForm G) +
          C (C β - C α * X) * coeffDeriv (dehomogenizeForm G)) =
        AdjoinRoot.mk (dehomogenizeForm G) (dehomogenizeForm (diffForm G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := dehomogenizeForm_euler_eq hF
      rw [dehomogenizeForm_diffForm]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : dehomogenizeBivariate (resultantNorm G (diffForm G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (dehomogenizeForm G)
          (dehomogenizeForm (diffForm G α β lam))) :=
      map_norm_adjoinRoot (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at hΦ_dvd
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at hΔdeg
      omega
    have := hd.gcdDegLt (homogenizeBivariateToDegree h.natDegree h)
      (homogenizeBivariateToDegree_dvd_of_dvd_dehomogenize hD hΔ)
      (homogenizeBivariateToDegree_dvd_of_dvd_dehomogenize hΦ hΦ_dvd)
    rwa [totalDegree_homogenizeBivariateToDegree h0] at this

end CharPModelConstruction

/-! ### Three-Variable and Five-Variable Depth-Two Witt Embeddings (`P.M36808`) -/

section DepthTwoFiveVarEmbedding

-- Project 11 · P.M36808 · lines 7–56

/-- Weight of `u.mapDomain f` under `w` equals the weight of `u` under `w ∘ f`. (`w509001`) -/
theorem weight_mapDomain {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

/-- Renaming a homogeneous bivariate form along `![0, 2]` gives a `threeVarWeights a`-homogeneous
polynomial. (`w965745`) -/
theorem isWeightedHomogeneous_rename_zero_two_threeVar {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R} (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (threeVarWeights a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : threeVarWeights a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_mapDomain, ← hq hu, hw]

/-- `homogenizeToThreeVars G` is weighted homogeneous of weight `a * N` when
`IsCommRingBivariateForm a N G`. (`w023940`) -/
theorem isWeightedHomogeneous_homogenizeToThreeVars_of_commRingForm {R : Type} [CommRing R]
    {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) :
    (homogenizeToThreeVars G).IsWeightedHomogeneous (threeVarWeights a) (a * N) := by
  rw [homogenizeToThreeVars, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (isWeightedHomogeneous_rename_zero_two_threeVar a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (threeVarWeights a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

/-- `homogenizeToThreeVars` commutes with coefficient ring homomorphisms. (`w160218`) -/
theorem homogenizeToThreeVars_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (homogenizeToThreeVars G) =
      homogenizeToThreeVars (G.map (MvPolynomial.map f)) := by
  rw [homogenizeToThreeVars, homogenizeToThreeVars, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

-- w649443
private theorem rename_threeToFiveIdx_homogenizeToThreeVars {R : Type} [CommRing R]
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename threeToFiveIdx (homogenizeToThreeVars G) = evalFiveVarForm G := by
  change (MvPolynomial.rename threeToFiveIdx).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : threeToFiveIdx ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [threeToFiveIdx]

-- Project 11 · P.M36808 · lines 58–155
section FiveVarRelations

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- w718348
private theorem wittVector_map_embedDepthTwo_comp_C :
    (WittVector.map (embedDepthTwoToFiveVar K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* DepthTwoPoly K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* WittCoordinatePolynomial K depthTwo) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, embedDepthTwoToFiveVar]

-- w557090
private theorem wittVector_truncate_eval_congr {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

/-- Mapping `depthTwoWittVars p K j` along `embedDepthTwoToFiveVar K` yields
`wittVariables p depthTwo K (threeToFiveIdx j)`. (`w767277`) -/
theorem map_depthTwoWittVars (j : Fin 3) :
    WittVector.map (embedDepthTwoToFiveVar K).toRingHom (depthTwoWittVars p K j) =
      wittVariables p depthTwo K (threeToFiveIdx j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [depthTwoWittVars, wittVariables, embedDepthTwoToFiveVar, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [depthTwoWittVars, wittVariables, embedDepthTwoToFiveVar, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [depthTwoWittVars, wittVariables]

/-- `embedDepthTwoToFiveVar K (threeVarDepthTwoFormCoeff p K G i)` equals the `i`-th Witt
coordinate of `fiveVarWittRelations p K G m0 0`. (`w571661`) -/
theorem embedDepthTwoToFiveVar_threeVarDepthTwoFormCoeff
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    embedDepthTwoToFiveVar K (threeVarDepthTwoFormCoeff p K G i) =
      (fiveVarWittRelations p K G m0 0).coeff i := by
  have hu : WittVector.map (embedDepthTwoToFiveVar K).toRingHom ∘ depthTwoWittVars p K =
      wittVariables p depthTwo K ∘ threeToFiveIdx :=
    funext map_depthTwoWittVars
  have h : embedDepthTwoToFiveVar K (threeVarDepthTwoFormCoeff p K G i) =
      (WittVector.map (embedDepthTwoToFiveVar K).toRingHom
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (depthTwoWittVars p K)
          (homogenizeToThreeVars G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, wittVector_map_embedDepthTwo_comp_C, hu,
    fiveVarWittRelations, ← MvPolynomial.eval₂_rename, rename_threeToFiveIdx_homogenizeToThreeVars]
  rfl

/-- Explicit level-0 formula for `fiveVarWittRelations p K G m0 1`. (`w134656`) -/
theorem coeff_zero_fiveVarWittRelations_one (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (fiveVarWittRelations p K G m0 1).coeff 0 = MvPolynomial.C (wittConstCoeff m0) -
      (MvPolynomial.X (fiveVarDepthTwoIdx 3 0) * MvPolynomial.X (fiveVarDepthTwoIdx 0 0) +
        MvPolynomial.X (fiveVarDepthTwoIdx 4 0) * MvPolynomial.X (fiveVarDepthTwoIdx 2 0)) := by
  have hc : ∀ x : WittVector p (WittCoordinatePolynomial K depthTwo),
      x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : fiveVarRelation G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [fiveVarWittRelations, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
/-- Evaluating `embedDepthTwoToFiveVar K P` via `evalWitt K depthTwo ζ` equals evaluating `P` at
`restrictFiveVarWittCoeffs ζ`. (`w088649`) -/
theorem evalWitt_embedDepthTwoToFiveVar (ζ : Fin 5 → WittVector p K) (P : DepthTwoPoly K) :
    evalWitt K depthTwo ζ (embedDepthTwoToFiveVar K P) =
      MvPolynomial.eval (restrictFiveVarWittCoeffs ζ) P := by
  rw [evalWitt, embedDepthTwoToFiveVar, MvPolynomial.aeval_rename]
  rfl

/-- Vanishing of `fiveVarRelation G m0 0` at `ζ` implies vanishing of
`threeVarDepthTwoFormCoeff p K G i` at `restrictFiveVarWittCoeffs ζ` for `i < 2`. (`w476158`) -/
theorem eval_restrictFiveVarWittCoeffs_threeVarDepthTwoFormCoeff
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (fiveVarRelation G m0 0) = 0)
    (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (restrictFiveVarWittCoeffs ζ) (threeVarDepthTwoFormCoeff p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (restrictFiveVarWittCoeffs ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* DepthTwoPoly K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (restrictFiveVarWittCoeffs ζ) (threeVarDepthTwoFormCoeff p K G i) =
      (MvPolynomial.eval
        (fun j => WittVector.map (MvPolynomial.eval (restrictFiveVarWittCoeffs ζ))
          (depthTwoWittVars p K j)) (homogenizeToThreeVars G)).coeff i := by
    rw [threeVarDepthTwoFormCoeff, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ threeToFiveIdx) (homogenizeToThreeVars G) = 0 := by
    rw [← MvPolynomial.eval_rename, rename_threeToFiveIdx_homogenizeToThreeVars]
    exact hζ
  have htrunc := wittVector_truncate_eval_congr 2 (homogenizeToThreeVars G)
    (fun j => WittVector.map (MvPolynomial.eval (restrictFiveVarWittCoeffs ζ))
      (depthTwoWittVars p K j))
    (ζ ∘ threeToFiveIdx) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [depthTwoWittVars, restrictFiveVarWittCoeffs]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, htrunc, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end FiveVarRelations

-- Project 11 · P.M36808 · lines 157–204

-- w372184
private theorem fiveVarWeight_mul_coordWeight (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    fiveVarWeight a (threeToFiveIdx v.1) *
        coordWeight p (fiveVarDepthTwoIdx (threeToFiveIdx v.1) v.2) =
      (depthTwoWeights a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [fiveVarWeight, threeVarWeights, depthTwoWeights, threeToFiveIdx, fiveVarDepthTwoIdx,
      coordWeight] <;>
    field_simp

-- w391887
private theorem one_mul_coordWeight_le (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a)
    (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (threeToFiveIdx v.1) *
        coordWeight p (fiveVarDepthTwoIdx (threeToFiveIdx v.1) v.2) ≤
      (depthTwoWeights a p v : ℝ) / p := by
  rw [← fiveVarWeight_mul_coordWeight a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold coordWeight; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [fiveVarWeight, threeToFiveIdx, ha']

/-- Embedding a `depthTwoWeights a p`-homogeneous polynomial of degree `e` via
`embedDepthTwoToFiveVar K` lands in `weightAtMost p depthTwo K ω (e / p)` whenever `ω` satisfies
the slot-weight comparison. (`w125977`) -/
theorem embedDepthTwoToFiveVar_mem_weightAtMost {a p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (threeToFiveIdx v.1) *
        coordWeight p (fiveVarDepthTwoIdx (threeToFiveIdx v.1) v.2) ≤
          (depthTwoWeights a p v : ℝ) / p)
    {e : ℕ} {P : DepthTwoPoly K} (hP : P.IsWeightedHomogeneous (depthTwoWeights a p) e) :
    embedDepthTwoToFiveVar K P ∈ weightAtMost p depthTwo K ω ((e : ℝ) / p) := by
  rw [weightAtMost, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, indexWeight, weight_mapDomain, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

/-- Both `fiveVarWeight a` and constant `1` weight bounds hold for `embedDepthTwoToFiveVar K P`
at `(e : ℝ) / p`. (`w827940`) -/
theorem embedDepthTwoToFiveVar_mem_weightAtMost_both {a p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (ha : 1 ≤ a) {e : ℕ} {P : DepthTwoPoly K}
    (hP : P.IsWeightedHomogeneous (depthTwoWeights a p) e) :
    embedDepthTwoToFiveVar K P ∈ weightAtMost p depthTwo K (fiveVarWeight a) ((e : ℝ) / p) ∧
      embedDepthTwoToFiveVar K P ∈ weightAtMost p depthTwo K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨embedDepthTwoToFiveVar_mem_weightAtMost _ (fun v =>
    (fiveVarWeight_mul_coordWeight a p hp v).le) hP,
    embedDepthTwoToFiveVar_mem_weightAtMost _ (one_mul_coordWeight_le a p hp ha) hP⟩

/-- `liftForm p depthTwo K (MvPolynomial.X 0)` equals
`embedDepthTwoToFiveVar K (MvPolynomial.X (0, 0)) ^ p`. (`w514689`) -/
theorem liftForm_X_zero_eq_embedDepthTwoToFiveVar_pow {p : ℕ} [Fact p.Prime] {K : Type}
    [Field K] :
    liftForm p depthTwo K (MvPolynomial.X 0) =
      embedDepthTwoToFiveVar K (MvPolynomial.X (0, 0)) ^ p := by
  rw [liftForm, MvPolynomial.aeval_X, embedDepthTwoToFiveVar, MvPolynomial.rename_X]
  simp [wittVariables]
  rfl

end DepthTwoFiveVarEmbedding

/-! ### Depth-Two Derivative Identities and Model Evaluation (`P.M99363`) -/

section DepthTwoDerivativesAndEval

section Level

variable {K : Type} [Field K]

-- Project 11 · P.M99363 · lines 13–61

-- w278586
private theorem isWeightedHomogeneous_rename_of_comp {σ τ R M : Type} [CommRing R] [AddCommMonoid M]
    {w : τ → M} {f : σ → τ} {φ : MvPolynomial σ R} {m : M}
    (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra hne
  refine hd (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_)
  by_contra hu0
  exact hne (by rw [← hu, weight_mapDomain]; exact h hu0)

-- w728117
private theorem isWeightedHomogeneous_liftThreeVarToDepthTwo_int {a p : ℕ}
    {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (threeVarWeights a j : ℤ)) e) :
    (liftThreeVarToDepthTwo K h).IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ)) e := by
  have hw : (fun v => (depthTwoWeights a p v : ℤ)) ∘ (fun j : Fin 3 => (j, (0 : Fin 2))) =
      fun j => (threeVarWeights a j : ℤ) := by
    funext j
    simp [depthTwoWeights]
  exact isWeightedHomogeneous_rename_of_comp (hw ▸ hh)

-- w853543
private theorem pderiv_zero_liftThreeVarToDepthTwo (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (liftThreeVarToDepthTwo K h) =
      liftThreeVarToDepthTwo K (MvPolynomial.pderiv i h) := by
  unfold liftThreeVarToDepthTwo
  exact MvPolynomial.pderiv_rename (f := fun j : Fin 3 => (j, (0 : Fin 2)))
    (fun _ _ e => congrArg Prod.fst e) i h

-- w621584
private theorem pderiv_one_liftThreeVarToDepthTwo (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (liftThreeVarToDepthTwo K h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [liftThreeVarToDepthTwo]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf => simp [liftThreeVarToDepthTwo, Derivation.leibniz, hf, MvPolynomial.pderiv_X] at hf ⊢

-- w789493
private theorem depthTwoDeriv_liftThreeVarToDepthTwo (p : ℕ) (h : MvPolynomial (Fin 3) K) :
    depthTwoDeriv p K (liftThreeVarToDepthTwo K h) =
      liftThreeVarToDepthTwo K (MvPolynomial.pderiv 1 h) := by
  rw [depthTwoDeriv_apply, pderiv_zero_liftThreeVarToDepthTwo, pderiv_one_liftThreeVarToDepthTwo,
    mul_zero, sub_zero]

-- w069792
private theorem depthTwoDeriv_wittCoeffOne_eq (p : ℕ) [CharP K p]
    (f C0 : MvPolynomial (Fin 3) K)
    (hpderiv : ∀ j, MvPolynomial.pderiv j C0 =
      MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
        f ^ (p - 1) * MvPolynomial.pderiv j f) :
    depthTwoDeriv p K
        (∑ j, liftThreeVarToDepthTwo K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) +
          liftThreeVarToDepthTwo K C0) =
      -(liftThreeVarToDepthTwo K f ^ (p - 1) *
        depthTwoDeriv p K (liftThreeVarToDepthTwo K f)) := by
  have hp_zero (u : DepthTwoPoly K) (v) : MvPolynomial.pderiv v (u ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [depthTwoDeriv_liftThreeVarToDepthTwo, depthTwoDeriv_apply]
  simp only [map_add, Derivation.leibniz, pderiv_zero_liftThreeVarToDepthTwo,
    pderiv_one_liftThreeVarToDepthTwo, hpderiv, map_pow, MvPolynomial.pderiv_X,
    Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, hp_zero]
  simp [liftThreeVarToDepthTwo]
  ring

end Level

section Point

variable {K : Type} [Field K]

-- Project 11 · P.M99363 · lines 68–144

/-- Coefficient `i` of `derivative G` vanishes when `a * (N - 1) < a * i`. (`w527456`) -/
theorem coeff_derivative_eq_zero_of_weighted_lt {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) (i : ℕ) (hi : a * (N - 1) < a * i) :
    (derivative G).coeff i = 0 :=
  coeff_derivative_eq_zero_of_mul_lt hG hi

-- w041970
private theorem eval_homogeneous_scale {φ : BivariatePoly K} {n : ℕ} (hφ : φ.IsHomogeneous n)
    {x0 : K} (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n :=
    (weight_one_fin_two d).symm.trans <| hφ <| MvPolynomial.mem_support_iff.1 hd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

-- w903071
private theorem eval₂_weighted_scale {H : (BivariatePoly K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w)
    {x0 : K} (hx : x0 ≠ 0) (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (mem_support_iff.1 hi)
  rw [eval_homogeneous_scale hh hx, ← Nat.sub_add_cancel hle, pow_add, mul_pow, ← pow_mul,
    Nat.add_sub_cancel]
  ring

-- w597088
private theorem evalRingHom_comp_dehomogenize (t0 : K) :
    (evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] :=
  MvPolynomial.ringHom_ext (fun c => by simp) fun i => by fin_cases i <;> simp

/-- Evaluating `dehomogenizeBivariate Δ` at `t0` equals `MvPolynomial.eval ![1, t0] Δ`.
(`w937672`) -/
theorem eval_dehomogenizeBivariate_eq (Δ : BivariatePoly K) (t0 : K) :
    (dehomogenizeBivariate Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (evalRingHom_comp_dehomogenize t0) Δ

-- w407081
private theorem evalBivariate_dehomogenizeForm_eq (H : (BivariatePoly K)[X]) (t0 s0 : K) :
    evalBivariate (dehomogenizeForm H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [evalBivariate, dehomogenizeForm, eval_map, ← coe_evalRingHom, hom_eval₂,
    evalRingHom_comp_dehomogenize, coe_evalRingHom, eval_C]

-- w361204
private theorem eval_liftThreeVarToDepthTwo_homogenizeToThreeVars_eq (ξ : Fin 3 × Fin 2 → K)
    (H : (BivariatePoly K)[X]) :
    MvPolynomial.eval ξ (liftThreeVarToDepthTwo K (homogenizeToThreeVars H)) =
      H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [liftThreeVarToDepthTwo, MvPolynomial.eval_rename, homogenizeToThreeVars, hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval_rename]
    rw [show (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2] = ![ξ (0, 0), ξ (2, 0)]
      from funext fun i => by fin_cases i <;> rfl]
  · simp

-- w107225
private theorem pderiv_one_rename_zero_two (c : BivariatePoly K) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

-- w859592
private theorem pderiv_one_homogenizeToThreeVars_eq (H : (BivariatePoly K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (homogenizeToThreeVars H) =
      homogenizeToThreeVars (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [homogenizeToThreeVars, eval₂_add, map_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [homogenizeToThreeVars, homogenizeToThreeVars, eval₂_monomial, derivative_monomial,
      eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_one_rename_zero_two, smul_zero,
      add_zero, Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring

end Point

-- Project 11 · P.M99363 · lines 148–244
/-- Combined `depthTwoDeriv`, weighted homogeneity, and nonvanishing evaluation identities for
`DepthTwoLiftInput`. (`w623083`) -/
theorem depthTwo_wittCoeffOne_and_eval_props {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {a N : ℕ} {G₀ : (MvPolynomial (Fin 2) (WittVector p K))[X]}
    {C0 : MvPolynomial (Fin 3) K} {b : K[X][X]}
    (hL : DepthTwoLiftInput p K a N G₀ C0)
    (hw : (homogenizeToThreeVars G₀).IsWeightedHomogeneous (threeVarWeights a) (a * N))
    (hA : CharPModelSpec p a N (dehomogenizeForm (G₀.map (MvPolynomial.map wittConstCoeff))) b
      (dehomogenizeThreeVar C0)
      (dehomogenizeBivariate (resultantNorm (G₀.map (MvPolynomial.map wittConstCoeff))
        (derivative (G₀.map (MvPolynomial.map wittConstCoeff))))))
    (hΔ : (resultantNorm (G₀.map (MvPolynomial.map wittConstCoeff))
      (derivative (G₀.map (MvPolynomial.map wittConstCoeff)))).IsHomogeneous (a * N * (N - 1)))
    (ξ : Fin 3 × Fin 2 → K) :
    depthTwoDeriv p K (threeVarDepthTwoFormCoeff p K G₀ 1) =
      -(liftThreeVarToDepthTwo K (homogenizeToThreeVars (G₀.map (MvPolynomial.map wittConstCoeff))) ^
          (p - 1) *
        depthTwoDeriv p K
          (liftThreeVarToDepthTwo K
            (homogenizeToThreeVars (G₀.map (MvPolynomial.map wittConstCoeff))))) ∧
    (depthTwoDeriv p K
        (liftThreeVarToDepthTwo K
          (homogenizeToThreeVars (G₀.map (MvPolynomial.map wittConstCoeff))))).IsWeightedHomogeneous
      (depthTwoWeights a p) (a * (N - 1)) ∧
    (liftThreeVarToDepthTwo K
        (homogenizeToThreeVars (G₀.map (MvPolynomial.map wittConstCoeff)))).IsWeightedHomogeneous
      (depthTwoWeights a p) (a * N) ∧
    (threeVarDepthTwoFormCoeff p K G₀ 1).IsWeightedHomogeneous (depthTwoWeights a p)
      (p * (a * N)) ∧
    (MvPolynomial.eval ξ
        (liftThreeVarToDepthTwo K
          (homogenizeToThreeVars (G₀.map (MvPolynomial.map wittConstCoeff)))) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (resultantNorm (G₀.map (MvPolynomial.map wittConstCoeff))
          (derivative (G₀.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 →
      evalBivariate (dehomogenizeForm (G₀.map (MvPolynomial.map wittConstCoeff)))
          (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (dehomogenizeBivariate (resultantNorm (G₀.map (MvPolynomial.map wittConstCoeff))
        (derivative (G₀.map (MvPolynomial.map wittConstCoeff))))).eval
          (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ
        (depthTwoDeriv p K
          (liftThreeVarToDepthTwo K
            (homogenizeToThreeVars (G₀.map (MvPolynomial.map wittConstCoeff))))) ≠ 0) := by
  set G := G₀.map (MvPolynomial.map (wittConstCoeff (p := p) (K := K)))
  obtain ⟨_, _, _, hD⟩ := hL.modelData
  have hN : 1 ≤ N := by have := hD.two_le; omega
  have hG := hD.form
  have hmap := homogenizeToThreeVars_map (wittConstCoeff (p := p) (K := K)) G₀
  have hf : (MvPolynomial.map wittConstCoeff (homogenizeToThreeVars G₀)).IsWeightedHomogeneous
      (fun j => (threeVarWeights a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (isWeightedHomogeneous_intCast_weights_iff _ _ _).2 fun d hd => hw ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have hw1 : threeVarDepthTwoFormCoeff p K G₀ 1 = ∑ j, liftThreeVarToDepthTwo K (MvPolynomial.pderiv j
      (MvPolynomial.map wittConstCoeff (homogenizeToThreeVars G₀)) ^ p) * MvPolynomial.X (j, 1) +
      liftThreeVarToDepthTwo K C0 := hL.wittCoeffOne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmap, hw1]
    exact depthTwoDeriv_wittCoeffOne_eq p _ C0 hL.pderivC0
  · rw [← hmap, depthTwoDeriv_liftThreeVarToDepthTwo,
      ← isWeightedHomogeneous_intCast_weights_iff]
    convert isWeightedHomogeneous_liftThreeVarToDepthTwo_int (p := p)
      (isWeightedHomogeneous_pderiv hf 1) using 1
    simp [threeVarWeights, Nat.cast_sub hN]
    ring
  · rw [← hmap, ← isWeightedHomogeneous_intCast_weights_iff]
    exact isWeightedHomogeneous_liftThreeVarToDepthTwo_int hf
  · rw [hw1, ← isWeightedHomogeneous_intCast_weights_iff]
    refine (isWeightedHomogeneous_sum _ _ fun j _ => ?_).add
      (isWeightedHomogeneous_liftThreeVarToDepthTwo_int
        ((isWeightedHomogeneous_intCast_weights_iff _ _ _).2 hL.c0Hom))
    convert (isWeightedHomogeneous_liftThreeVarToDepthTwo_int (p := p)
      ((isWeightedHomogeneous_pderiv hf j).pow p)).mul
      (MvPolynomial.isWeightedHomogeneous_X K (fun v => (depthTwoWeights a p v : ℤ)) (j, 1))
      using 1
    simp [depthTwoWeights]
    ring
  · intro h0 hx hΔ_eval
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have hG_hom : ∀ i, G.coeff i ≠ 0 →
        (G.coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have hle : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      exact ⟨Nat.mul_sub a N i ▸ hG.hom i hle, Nat.mul_le_mul_left a hle⟩
    have hdG_hom : ∀ i, (derivative G).coeff i ≠ 0 →
        ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧ a * i ≤ a * (N - 1) :=
      fun i hi => ⟨coeff_derivative_isHomogeneous_of_isBivariateForm hG i,
        not_lt.1 fun h => hi (coeff_derivative_eq_zero_of_weighted_lt hG i h)⟩
    have hat : evalBivariate (dehomogenizeForm G) (ξ (2, 0) / ξ (0, 0))
        (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [eval_liftThreeVarToDepthTwo_homogenizeToThreeVars_eq, hy,
        eval₂_weighted_scale hG_hom hx] at h0
      rw [evalBivariate_dehomogenizeForm_eq]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (dehomogenizeBivariate (resultantNorm G (derivative G))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [eval_dehomogenizeBivariate_eq]
      rw [eval_homogeneous_scale hΔ hx] at hΔ_eval
      exact right_ne_zero_of_mul hΔ_eval
    refine ⟨hat, hd, ?_⟩
    rw [depthTwoDeriv_liftThreeVarToDepthTwo, pderiv_one_homogenizeToThreeVars_eq,
      eval_liftThreeVarToDepthTwo_homogenizeToThreeVars_eq, hy, eval₂_weighted_scale hdG_hom hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← evalBivariate_dehomogenizeForm_eq, dehomogenizeForm, ← derivative_map,
      ← dehomogenizeForm]
    obtain ⟨q, hq⟩ := hA.dvd_disc_sub
    have hE := congrArg (fun u : K[X][X] => evalBivariate u (ξ (2, 0) / ξ (0, 0))
      (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [evalBivariate, eval_sub, eval_mul, eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end DepthTwoDerivativesAndEval

end MordellPlaneCurvesReading.Arith
