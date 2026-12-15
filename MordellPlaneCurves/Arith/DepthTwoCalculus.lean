import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Arith.WeightedHomogeneous
import MordellPlaneCurves.Arith.WittDepthTwo

/-!
# Depth-Two Witt Polynomial Calculus and Bivariate Dehomogenization

Reading edition of project 11 `P.M10611` Layer 3 arithmetic keystones:
- `P.M27491` (lines 1–167): homogenizing univariate polynomials (`homogenizeBivariateToDegree` /
  `w570433`), divisibility and degree bounds for `dehomogenizeBivariate`, and irreducibility of
  `dehomogenizeForm` (`irreducible_dehomogenizeForm` / `w537833`).
- `P.M31156` (lines 1–28): embedding three-slot depth-two Witt polynomials into the five-slot
  depth-two coordinate ring (`embedDepthTwoToFiveVar` / `w236479`, `fiveVarWittRelations` /
  `w072503`, `threeVarDepthTwoFormCoeff` / `w922048`).
- `P.M44175` (lines 1–134): explicit level-zero/level-one Witt coefficient expansion for weighted
  homogeneous three-variable polynomials (`exists_depthTwo_wittCoeffOne_decomp` / `w904364`).
- `P.M80791` (lines 1–167): linearity and ideal-membership properties of the truncated
  characteristic-`p` Taylor lift operator `taylorLift` (`w499391`, `w499844`, `w962530`,
  `w182243`, `w613378`).
- `P.M96017` (lines 1–76): `depthTwoDeriv` explicit formula (`depthTwoDeriv_apply` / `w147091`)
  and weighted homogeneity preservation for `taylorLift` (`isWeightedHomogeneous_taylorLift` /
  `w453537`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open RationalAbcReading.WeightedCount.Support

/-! ### Bivariate Homogenization and Form Dehomogenization (`P.M27491`) -/

-- Project 11 · P.M27491 · lines 9–166
section BivariateDehomogenization

open Polynomial

variable {K : Type} [Field K]

/-- Homogenize a univariate polynomial `c : K[X]` to degree `d` in `BivariatePoly K`.
(`w570433`) -/
def homogenizeBivariateToDegree (d : ℕ) (c : K[X]) : BivariatePoly K :=
  ∑ j ∈ Finset.range (d + 1),
    MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

-- w702048
private theorem finsupp_weight_one_fin_two (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

-- w629575
private theorem exponent_sum_eq_of_isHomogeneous {F : BivariatePoly K} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← finsupp_weight_one_fin_two]
  exact hF (MvPolynomial.mem_support_iff.mp hm)

-- w401983
private theorem dehomogenizeBivariate_monomial (m : Fin 2 →₀ ℕ) (c : K) :
    dehomogenizeBivariate (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [dehomogenizeBivariate, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

-- w027942
private theorem dehomogenizeBivariate_eq_sum (F : BivariatePoly K) :
    dehomogenizeBivariate F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [dehomogenizeBivariate, map_sum]
  exact Finset.sum_congr rfl fun m _ => dehomogenizeBivariate_monomial m _

-- w052350
private theorem dehomogenizeBivariate_mul (F F' : BivariatePoly K) :
    dehomogenizeBivariate (F * F') = dehomogenizeBivariate F * dehomogenizeBivariate F' :=
  map_mul (MvPolynomial.aeval _) F F'

/-- `homogenizeBivariateToDegree d c` is homogeneous of degree `d`. (`w237173`) -/
theorem homogenizeBivariateToDegree_isHomogeneous (d : ℕ) (c : K[X]) :
    (homogenizeBivariateToDegree d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (finsupp_weight_one_fin_two _).trans (by simp at hj ⊢; omega)

/-- Dehomogenizing `homogenizeBivariateToDegree d c` recovers `c` when `c.natDegree ≤ d`.
(`w394322`) -/
theorem dehomogenizeBivariate_homogenizeBivariateToDegree {d : ℕ} {c : K[X]}
    (hc : c.natDegree ≤ d) :
    dehomogenizeBivariate (homogenizeBivariateToDegree d c) = c := by
  rw [homogenizeBivariateToDegree, dehomogenizeBivariate, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (dehomogenizeBivariate_monomial _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

/-- Dehomogenization does not exceed the homogeneous degree `d`. (`w648388`) -/
theorem natDegree_dehomogenizeBivariate_le {F : BivariatePoly K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    (dehomogenizeBivariate F).natDegree ≤ d := by
  rw [dehomogenizeBivariate_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := exponent_sum_eq_of_isHomogeneous hF hm
  omega

-- w045993
private theorem coeff_dehomogenizeBivariate_of_isHomogeneous {F : BivariatePoly K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    (dehomogenizeBivariate F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [dehomogenizeBivariate_eq_sum, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := exponent_sum_eq_of_isHomogeneous hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

/-- A degree-`d` homogeneous form nonvanishing at `(0, 1)` has dehomogenized degree `d`.
(`w248833`) -/
theorem natDegree_dehomogenizeBivariate_eq {F : BivariatePoly K} {d : ℕ}
    (hF : F.IsHomogeneous d) (h01 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (dehomogenizeBivariate F).natDegree = d :=
  (natDegree_dehomogenizeBivariate_le hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [coeff_dehomogenizeBivariate_of_isHomogeneous hF]))

-- w688538
private def bivariateFractionX0 : FractionRing (BivariatePoly K) :=
  algebraMap (BivariatePoly K) (FractionRing (BivariatePoly K)) (MvPolynomial.X 0)

-- w675239
private def dehomogenizeFractionHom : K[X] →+* FractionRing (BivariatePoly K) :=
  eval₂RingHom ((algebraMap (BivariatePoly K) (FractionRing (BivariatePoly K))).comp MvPolynomial.C)
    (algebraMap (BivariatePoly K) (FractionRing (BivariatePoly K)) (MvPolynomial.X 1) /
      bivariateFractionX0)

-- w265733
private theorem algebraMap_bivariate_eq_dehomogenizeFractionHom {F : BivariatePoly K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (BivariatePoly K) (FractionRing (BivariatePoly K)) F =
      bivariateFractionX0 ^ d * dehomogenizeFractionHom (dehomogenizeBivariate F) := by
  have hx : (bivariateFractionX0 : FractionRing (BivariatePoly K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [dehomogenizeBivariate_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← exponent_sum_eq_of_isHomogeneous hF hm, pow_add]
  simp only [dehomogenizeFractionHom, bivariateFractionX0, coe_eval₂RingHom, eval₂_mul, eval₂_C,
    eval₂_X_pow, RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

-- w251805
private theorem eq_of_dehomogenizeBivariate_eq {F F' : BivariatePoly K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : dehomogenizeBivariate F = dehomogenizeBivariate F') : F = F' :=
  IsFractionRing.injective (BivariatePoly K) (FractionRing (BivariatePoly K)) (by
    rw [algebraMap_bivariate_eq_dehomogenizeFractionHom hF,
      algebraMap_bivariate_eq_dehomogenizeFractionHom hF', h])

/-- A divisor `h` of `dehomogenizeBivariate D` homogenizes to a divisor of `D`. (`w380312`) -/
theorem homogenizeBivariateToDegree_dvd_of_dvd_dehomogenize {D : BivariatePoly K} {δ : ℕ}
    (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ dehomogenizeBivariate D) :
    homogenizeBivariateToDegree h.natDegree h ∣ D := by
  by_cases h0 : dehomogenizeBivariate D = 0
  · rw [eq_of_dehomogenizeBivariate_eq hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, dehomogenizeBivariate, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have hk0 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have hh0 : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have hdeg : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul hh0 hk0, ← hk]; exact natDegree_dehomogenizeBivariate_le hD
  refine ⟨homogenizeBivariateToDegree (δ - h.natDegree) k,
    eq_of_dehomogenizeBivariate_eq hD ?_ ?_⟩
  · have := (homogenizeBivariateToDegree_isHomogeneous h.natDegree h).mul
      (homogenizeBivariateToDegree_isHomogeneous (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [dehomogenizeBivariate_mul, dehomogenizeBivariate_homogenizeBivariateToDegree le_rfl,
      dehomogenizeBivariate_homogenizeBivariateToDegree (by omega), hk]

/-- Total degree of `homogenizeBivariateToDegree h.natDegree h` equals `h.natDegree` when `h ≠ 0`.
(`w410689`) -/
theorem totalDegree_homogenizeBivariateToDegree {h : K[X]} (h0 : h ≠ 0) :
    (homogenizeBivariateToDegree h.natDegree h).totalDegree = h.natDegree :=
  (homogenizeBivariateToDegree_isHomogeneous _ _).totalDegree fun e => h0 (by
    rw [← dehomogenizeBivariate_homogenizeBivariateToDegree (c := h) le_rfl, e,
      dehomogenizeBivariate, map_zero])

/-- Coefficient `i` of `dehomogenizeForm G` is `dehomogenizeBivariate (G.coeff i)`. (`w344811`) -/
theorem coeff_dehomogenizeForm (G : (BivariatePoly K)[X]) (i : ℕ) :
    (dehomogenizeForm G).coeff i = dehomogenizeBivariate (G.coeff i) := by
  simp [dehomogenizeForm, dehomogenizeBivariate]

/-- `dehomogenizeForm G` is monic whenever `G` satisfies `IsBivariateForm a N G`. (`w085834`) -/
theorem dehomogenizeForm_monic {a N : ℕ} {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) :
    (dehomogenizeForm G).Monic :=
  hG.monic.map _

/-- `natDegree` of `dehomogenizeForm G` is `N` whenever `G` satisfies `IsBivariateForm a N G`.
(`w974083`) -/
theorem natDegree_dehomogenizeForm {a N : ℕ} {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) :
    (dehomogenizeForm G).natDegree = N := by
  rw [dehomogenizeForm, hG.monic.natDegree_map, hG.deg]

-- w772574
private theorem dehomogenizeForm_map_scaleRoots {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) :
    ((dehomogenizeForm G).map dehomogenizeFractionHom).scaleRoots (bivariateFractionX0 ^ a) =
      G.map (algebraMap (BivariatePoly K) (FractionRing (BivariatePoly K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeff_dehomogenizeForm,
    (dehomogenizeForm_monic hG).natDegree_map, natDegree_dehomogenizeForm hG]
  by_cases hi : i ≤ N
  · rw [algebraMap_bivariate_eq_dehomogenizeFractionHom (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [dehomogenizeBivariate]

/-- Dehomogenizing an irreducible `IsBivariateForm a N G` preserves irreducibility. (`w537833`) -/
theorem irreducible_dehomogenizeForm {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) (hi : Irreducible G) :
    Irreducible (dehomogenizeForm G) := by
  have hirrFrac : Irreducible
      (G.map (algebraMap (BivariatePoly K) (FractionRing (BivariatePoly K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (dehomogenizeForm_monic hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← natDegree_dehomogenizeForm hG, h1, natDegree_one]),
      fun f g hf hg hfg => ?_⟩
  have hprod :
      G.map (algebraMap (BivariatePoly K) (FractionRing (BivariatePoly K))) =
        (f.map dehomogenizeFractionHom).scaleRoots (bivariateFractionX0 ^ a) *
          (g.map dehomogenizeFractionHom).scaleRoots (bivariateFractionX0 ^ a) := by
    rw [← dehomogenizeForm_map_scaleRoots hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (hirrFrac.isUnit_or_isUnit hprod).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map dehomogenizeFractionHom,
      ← natDegree_scaleRoots _ (bivariateFractionX0 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map dehomogenizeFractionHom,
      ← natDegree_scaleRoots _ (bivariateFractionX0 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end BivariateDehomogenization

/-! ### Three-to-Five Depth-Two Embeddings (`P.M31156`) -/

-- Project 11 · P.M31156 · lines 7–26
section ThreeToFiveEmbedding

open Polynomial

/-- Coordinate inclusion `Fin 3 → Fin 5` selecting slots `0, 1, 2`. (`w223656`) -/
def threeToFiveIdx : Fin 3 → Fin 5 := ![0, 1, 2]

/-- Index into `WittCoordIdx depthTwo` for slot `l : Fin 5` and level `j : Fin 2`. (`w076321`) -/
def fiveVarDepthTwoIdx (l : Fin 5) (j : Fin 2) : WittCoordIdx depthTwo := ⟨(l, (j : ℕ)), j.isLt⟩

/-- Embed `DepthTwoPoly K` into the five-slot depth-two Witt coordinate ring. (`w236479`) -/
def embedDepthTwoToFiveVar (K : Type) [CommRing K] :
    DepthTwoPoly K →ₐ[K] WittCoordinatePolynomial K depthTwo :=
  MvPolynomial.rename fun v => fiveVarDepthTwoIdx (threeToFiveIdx v.1) v.2

/-- Restrict a five-slot Witt vector tuple `ζ : Fin 5 → WittVector p K` to `(Fin 3 × Fin 2) → K`.
(`w489540`) -/
def restrictFiveVarWittCoeffs {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) :
    Fin 3 × Fin 2 → K :=
  fun v => (ζ (threeToFiveIdx v.1)).coeff v.2

/-- Evaluate the five-variable relation `fiveVarRelation G m0 q` at `wittVariables` in
`WittVector p (WittCoordinatePolynomial K depthTwo)`. (`w072503`) -/
def fiveVarWittRelations (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (WittCoordinatePolynomial K depthTwo) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p depthTwo K)
    (fiveVarRelation G m0 q)

/-- Coefficient `i` of `homogenizeToThreeVars G` evaluated at `depthTwoWittVars p K`.
(`w922048`) -/
def threeVarDepthTwoFormCoeff (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : DepthTwoPoly K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (depthTwoWittVars p K)
    (homogenizeToThreeVars G)).coeff i

end ThreeToFiveEmbedding

/-! ### Depth-Two Witt Coefficient-One Expansion (`P.M44175`) -/

-- Project 11 · P.M44175 · lines 10–132
section DepthTwoWittExpansion

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

-- w546287
private theorem liftThreeVarToDepthTwo_bivariate_eval (c : MvPolynomial (Fin 2) ℤ)
    (g h : MvPolynomial (Fin 3) K) :
    liftThreeVarToDepthTwo K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _)
        ![liftThreeVarToDepthTwo K g, liftThreeVarToDepthTwo K h] c :=
  ringHom_apply_bivariate_eval (liftThreeVarToDepthTwo K).toRingHom c g h

-- w065428
private def DepthTwoLiftCoeffInvariant (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map wittConstCoeff f).IsWeightedHomogeneous (threeVarWeights a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (threeVarWeights a) (p * e) ∧
    (eval₂ (WittVector.map C) (depthTwoWittVars p K) f).coeff 0 =
      liftThreeVarToDepthTwo K (map wittConstCoeff f) ∧
    (eval₂ (WittVector.map C) (depthTwoWittVars p K) f).coeff 1 =
      ∑ j, liftThreeVarToDepthTwo K (pderiv j (map wittConstCoeff f) ^ p) * X (j, 1) +
        liftThreeVarToDepthTwo K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map wittConstCoeff f) ^ p * X j ^ (p - 1) -
      map wittConstCoeff f ^ (p - 1) * pderiv j (map wittConstCoeff f)

-- w595607
private theorem depthTwoLiftCoeffInvariant_zero (e : ℕ) :
    DepthTwoLiftCoeffInvariant p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

-- w525750
private theorem depthTwoLiftCoeffInvariant_C (c : WittVector p K) :
    DepthTwoLiftCoeffInvariant p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_,
    by simp [liftThreeVarToDepthTwo, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, liftThreeVarToDepthTwo, rename_C]
  rfl

-- w006103
private theorem depthTwoLiftCoeffInvariant_X (i : Fin 3) :
    DepthTwoLiftCoeffInvariant p K a (threeVarWeights a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp [depthTwoWittVars, liftThreeVarToDepthTwo], ?_,
    fun j => ?_⟩
  · fin_cases i <;>
      simp [depthTwoWittVars, liftThreeVarToDepthTwo, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem depthTwoLiftCoeffInvariant_add {e : ℕ}
    {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : DepthTwoLiftCoeffInvariant p K a e g) (hh : DepthTwoLiftCoeffInvariant p K a e h) :
    DepthTwoLiftCoeffInvariant p K a e (g + h) := by
  obtain ⟨hg0, C1, hC1, hg1, hg2, hg3⟩ := hg
  obtain ⟨hh0, C2, hC2, hh1, hh2, hh3⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add hh0,
    C1 + C2 + eval₂Hom (Int.castRingHom _) ![map wittConstCoeff g, map wittConstCoeff h]
      (wittAddCarry p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (hC1.add hC2).add
      (is_weighted_homogeneous_eval_binary (witt_add_carry_is_homogeneous p) hg0 hh0)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, hh1, map_add, map_add]
  · rw [eval₂_add, witt_add_coeff_one, hg1, hh1, hg2, hh2, map_add (map wittConstCoeff),
      ← liftThreeVarToDepthTwo_bivariate_eval]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map wittConstCoeff), map_add, map_add, hg3, hh3, pderiv_bivariate_comp_chain_rule,
      pderiv_zero_wittCarry, pderiv_one_witt_add_carry]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem depthTwoLiftCoeffInvariant_mul {e₁ e₂ : ℕ}
    {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : DepthTwoLiftCoeffInvariant p K a e₁ g) (hh : DepthTwoLiftCoeffInvariant p K a e₂ h) :
    DepthTwoLiftCoeffInvariant p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hC1, hg1, hg2, hg3⟩ := hg
  obtain ⟨hh0, C2, hC2, hh1, hh2, hh3⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul hh0,
    map wittConstCoeff g ^ p * C2 + map wittConstCoeff h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have ht1 := (hg0.pow p).mul hC2
    have ht2 := (hh0.pow p).mul hC1
    rw [smul_eq_mul, ← mul_add] at ht1
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at ht2
    exact ht1.add ht2
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hh1, map_mul, map_mul]
  · rw [eval₂_mul, witt_mul_coeff_one_of_char_p, hg1, hh1, hg2, hh2]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have hpow (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map wittConstCoeff)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, hh3, mul_zero, add_zero,
      add_pow_char]
    simp only [hpow]
    ring

private theorem depthTwoLiftCoeffInvariant_pow {e : ℕ}
    {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : DepthTwoLiftCoeffInvariant p K a e g) (n : ℕ) :
    DepthTwoLiftCoeffInvariant p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using depthTwoLiftCoeffInvariant_C (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact depthTwoLiftCoeffInvariant_mul ih hg

-- w343874
private theorem depthTwoLiftCoeffInvariant_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    DepthTwoLiftCoeffInvariant p K a (Finsupp.weight (threeVarWeights a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (threeVarWeights a) m =
      0 + (m 0 * threeVarWeights a 0 + m 1 * threeVarWeights a 1 + m 2 * threeVarWeights a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact depthTwoLiftCoeffInvariant_mul (depthTwoLiftCoeffInvariant_C c)
    (depthTwoLiftCoeffInvariant_mul
      (depthTwoLiftCoeffInvariant_mul (depthTwoLiftCoeffInvariant_pow (depthTwoLiftCoeffInvariant_X 0) _)
        (depthTwoLiftCoeffInvariant_pow (depthTwoLiftCoeffInvariant_X 1) _))
      (depthTwoLiftCoeffInvariant_pow (depthTwoLiftCoeffInvariant_X 2) _))

-- Project 11 · P.M44175 · lines 113–132
/-- Existence of the weighted homogeneous level-one carry correction `C0` for any weighted
homogeneous three-variable polynomial over `WittVector p K`. (`w904364`) -/
theorem exists_depthTwo_wittCoeffOne_decomp {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (threeVarWeights a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (threeVarWeights a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (depthTwoWittVars p K) f).coeff 0 =
        liftThreeVarToDepthTwo K (MvPolynomial.map wittConstCoeff f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (depthTwoWittVars p K) f).coeff 1 =
        ∑ j, liftThreeVarToDepthTwo K (MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f) ^ p) *
          MvPolynomial.X (j, 1) + liftThreeVarToDepthTwo K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map wittConstCoeff f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f) := by
  have key : DepthTwoLiftCoeffInvariant p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => depthTwoLiftCoeffInvariant_add)
      (depthTwoLiftCoeffInvariant_zero e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using depthTwoLiftCoeffInvariant_monomial (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end DepthTwoWittExpansion

/-! ### Taylor Lift Linearity and Ideal Membership (`P.M80791`) -/

-- Project 11 · P.M80791 · lines 7–165
section TaylorLiftAlgebra

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (D : Derivation K B B)

-- w668365
private theorem deriv_mul_eq (a b : B) : D (a * b) = a * D b + b * D a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

-- w305498
private theorem iteratedBracket_succ_succ (g u : B) (j : ℕ) :
    iteratedBracket D g u (j + 2) = g * D (iteratedBracket D g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (D g * iteratedBracket D g u (j + 1)) := rfl

-- w175391
private theorem iteratedBracket_const_mul {c : B} (hc : D c = 0) (g u : B) :
    ∀ j, iteratedBracket D g (c * u) j = c * iteratedBracket D g u j
  | 0 => rfl
  | 1 => by simp [iteratedBracket, hc]
  | j + 2 => by
    rw [iteratedBracket_succ_succ, iteratedBracket_succ_succ, iteratedBracket_const_mul hc g u (j + 1),
      deriv_mul_eq, hc]
    ring

-- w664670
private theorem iteratedBracket_add (g u v : B) :
    ∀ j, iteratedBracket D g (u + v) j = iteratedBracket D g u j + iteratedBracket D g v j
  | 0 => rfl
  | 1 => map_add D u v
  | j + 2 => by
    rw [iteratedBracket_succ_succ, iteratedBracket_succ_succ, iteratedBracket_succ_succ,
      iteratedBracket_add g u v (j + 1), map_add]
    ring

/-- Scalar linearity of `taylorLift` with respect to `D`-constants. (`w499391`) -/
theorem taylorLift_const_mul (p : ℕ) (g h : B) {c : B} (hc : D c = 0) (u : B) :
    taylorLift p D g h (c * u) = c * taylorLift p D g h u := by
  simp only [taylorLift, iteratedBracket_const_mul D hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- Additivity of `taylorLift` in its fourth argument `u`. (`w499844`) -/
theorem taylorLift_add (p : ℕ) (g h u v : B) :
    taylorLift p D g h (u + v) = taylorLift p D g h u + taylorLift p D g h v := by
  simp only [taylorLift, iteratedBracket_add, mul_add, Finset.sum_add_distrib]
  ring

/-- `taylorLift p D g h u ≡ g ^ (2 * p) * u (mod h)`. (`w962530`) -/
theorem taylorLift_sub_mem_span (p : ℕ) (g h u : B) :
    taylorLift p D g h u - g ^ (2 * p) * u ∈ Ideal.span {h} := by
  rw [taylorLift, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

-- w520386
private theorem deriv_mem_span_pow_sub_one {h x : B} (n : ℕ) (hx : x ∈ Ideal.span {h ^ n}) :
    D x ∈ Ideal.span {h ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [deriv_mul_eq, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * D h, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow h (Nat.sub_le n 1))

-- w760262
private theorem iteratedBracket_mul_one (g h E : B) (hw0 : D h = g) :
    iteratedBracket D g (h * E) 1 = h * iteratedBracket D g E 1 + g * E := by
  simp only [iteratedBracket, deriv_mul_eq, hw0]
  ring

-- w196000
private theorem iteratedBracket_mul_succ_succ (g h E : B) (hw0 : D h = g) :
    ∀ j, iteratedBracket D g (h * E) (j + 2) =
      h * iteratedBracket D g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * iteratedBracket D g E (j + 1)
  | 0 => by
    rw [iteratedBracket_succ_succ, iteratedBracket_succ_succ, iteratedBracket_mul_one D g h E hw0]
    simp only [iteratedBracket, map_add, deriv_mul_eq, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := iteratedBracket_succ_succ D g E j
    rw [iteratedBracket_succ_succ, iteratedBracket_succ_succ D g E (j + 1),
      iteratedBracket_mul_succ_succ g h E hw0 j]
    simp only [map_add, deriv_mul_eq, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

-- w753868
private theorem iteratedBracket_mul_sub_mem_span (p : ℕ) (g h v E : B)
    (hw1 : D v = -(h ^ (p - 1) * g)) :
    ∀ j, iteratedBracket D g (v * E) j - v * iteratedBracket D g E j ∈
      Ideal.span {h ^ (p - j)}
  | 0 => by simp [iteratedBracket]
  | 1 => by
    rw [iteratedBracket, iteratedBracket, deriv_mul_eq, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := iteratedBracket_mul_sub_mem_span p g h v E hw1 (j + 1)
    have hD := deriv_mem_span_pow_sub_one D _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {h ^ (p - (j + 1))} ≤ Ideal.span {h ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow h (by omega))
    have hw : D v ∈ Ideal.span {h ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow h (by omega))))
    have heq : iteratedBracket D g (v * E) (j + 2) - v * iteratedBracket D g E (j + 2) =
        g * D (iteratedBracket D g (v * E) (j + 1) - v * iteratedBracket D g E (j + 1)) +
          g * iteratedBracket D g E (j + 1) * D v - ((2 * j + 1 : ℕ) : B) * D g *
          (iteratedBracket D g (v * E) (j + 1) - v * iteratedBracket D g E (j + 1)) := by
      rw [iteratedBracket_succ_succ, iteratedBracket_succ_succ, map_sub, deriv_mul_eq D v]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

-- w275736
private theorem taylorLift_partial_sum (p : ℕ) [CharP K p] (g h E : B) (hw0 : D h = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (h * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-h) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          iteratedBracket D g (h * E) j =
      (-h) ^ (n + 1) * h * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * iteratedBracket D g E (n + 1)
  | 0, _ => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      iteratedBracket_mul_one D g h E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      taylorLift_partial_sum p g h E hw0 n (by omega),
      iteratedBracket_mul_succ_succ D g h E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

/-- If `D h = g`, then `taylorLift p D g h (h * E)` lies in `(h ^ p)`. (`w182243`) -/
theorem taylorLift_mul_mem_span_pow (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g h E : B)
    (hw0 : D h = g) :
    taylorLift p D g h (h * E) ∈ Ideal.span {h ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [taylorLift, taylorLift_partial_sum D (q + 2) g h E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * iteratedBracket D g E (q + 1), by ring⟩

/-- If `D v = -(h ^ (p - 1) * g)`, then `taylorLift p D g h (v * E)` lies in `(h ^ p, v)`.
(`w613378`) -/
theorem taylorLift_mul_mem_span_pair (p : ℕ) (g h v E : B) (hw1 : D v = -(h ^ (p - 1) * g)) :
    taylorLift p D g h (v * E) ∈ Ideal.span {h ^ p, v} := by
  have h1 : v ∈ Ideal.span ({h ^ p, v} : Set B) := Ideal.subset_span (by simp)
  have h0 : h ^ p ∈ Ideal.span ({h ^ p, v} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (iteratedBracket_mul_sub_mem_span D p g h v E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have hsplit : h ^ p = h ^ j * h ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [hsplit, neg_pow]
  ring

end TaylorLiftAlgebra

/-! ### Weighted Homogeneity of `depthTwoDeriv` and `taylorLift` (`P.M96017`) -/

-- Project 11 · P.M96017 · lines 9–74
section DepthTwoWeightedHomogeneity

variable {K : Type} [Field K]

/-- Explicit formula for `depthTwoDeriv p K u`. (`w147091`) -/
theorem depthTwoDeriv_apply (p : ℕ) (u : DepthTwoPoly K) :
    depthTwoDeriv p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) *
        MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) u := by
  simp [depthTwoDeriv]

-- w224195
private theorem isWeightedHomogeneous_depthTwoDeriv {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {u : DepthTwoPoly K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ)) n) :
    (depthTwoDeriv p K u).IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ)) (n - a) := by
  have e0 : (depthTwoWeights a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [depthTwoWeights, threeVarWeights]
  have e1 : (depthTwoWeights a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [depthTwoWeights, threeVarWeights]
  have h0 := isWeightedHomogeneous_pderiv hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (isWeightedHomogeneous_pderiv hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [depthTwoDeriv_apply]
  refine isWeightedHomogeneous_sub h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

-- w282451
private theorem isWeightedHomogeneous_iteratedBracket {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : DepthTwoPoly K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ)) e) (j : ℕ) :
    (iteratedBracket (depthTwoDeriv p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (depthTwoWeights a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [iteratedBracket] using isWeightedHomogeneous_depthTwoDeriv hp a hu
  | succ j ih =>
    have h1 := hg.mul (isWeightedHomogeneous_depthTwoDeriv hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((isWeightedHomogeneous_depthTwoDeriv hp a hg).mul ih)
    rw [map_natCast] at h2
    refine isWeightedHomogeneous_sub ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

/-- `taylorLift p (depthTwoDeriv p K) g h u` is weighted homogeneous of weight `e + 2 * p * eg`.
(`w453537`) -/
theorem isWeightedHomogeneous_taylorLift {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g h u : DepthTwoPoly K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ)) eg)
    (hh : h.IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ)) e) :
    (taylorLift p (depthTwoDeriv p K) g h u).IsWeightedHomogeneous
      (fun v => (depthTwoWeights a p v : ℤ)) (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (isWeightedHomogeneous_sum _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((isWeightedHomogeneous_neg hh).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (isWeightedHomogeneous_iteratedBracket hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end DepthTwoWeightedHomogeneity

end MordellPlaneCurvesReading.Arith
