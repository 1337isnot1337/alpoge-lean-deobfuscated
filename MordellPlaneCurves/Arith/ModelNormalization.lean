import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Arith.ModelSpecs
import MordellPlaneCurves.Arith.PolynomialHeights
import MordellPlaneCurves.Arith.WeightedBivariate
import MordellPlaneCurves.Arith.WittDepthTwo
import MordellPlaneCurves.Arith.WronskianBounds

/-!
# Model Normalization, Commutative-Ring Resultants, and Wronskian Dichotomy

Reading edition of project 11 `P.M10611` Layer 3 arithmetic keystones:
- `P.M20233` (lines 1–392): number-field model height baseline (`modelHeightParam` / `w255201`),
  integral/char-`p` model maps (`integralFormToField` / `w569867`, `reduceIntegralFormModP` /
  `w200149`), commutative-ring resultant norms and differential forms (`commRingResultantNorm` /
  `w357832`, `commRingPderivPoly` / `w618566`, `commRingDiffForm` / `w800221`), homogeneity and
  base-change lemmas for `IsCommRingBivariateForm` and `IsBivariateForm`, dehomogenization
  degree bounds (`dehomogenizeForm_spec` / `w374725`), and five-variable form bounds
  (`eval_evalFiveVarForm` / `w766086`, `totalDegree_evalFiveVarForm_le` / `w652689`).
- `P.M16247` (lines 1–145): characteristic-`0` uniqueness for the Wronskian differential equation
  and syzygy system (`wronskian_and_syzygy_charZero_uniqueness` / `w083983`), and the
  characteristic-`p` Wronskian-or-syzygy witness for reducible forms
  (`wronskian_or_syzygy_of_reducible` / `w837267`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial Module
open RationalAbcReading.Certificates (PrimeFieldClosure)

/-! ### Model Height Baseline and Commutative-Ring Forms (`P.M20233`) -/

-- Project 11 · P.M20233 · lines 15–45
section ModelBaselineAndNorm

/-- Baseline height parameter `1 + bivariatePolyHeight G + ht α + ht β + mvPolyHeight lam +
log |discr F|`. (`w255201`) -/
def modelHeightParam {F : Type} [Field F] [NumberField F] (G : (BivariatePoly F)[X])
    (α β : F) (lam : BivariatePoly F) : ℝ :=
  1 + bivariatePolyHeight G + absoluteLogHeight α + absoluteLogHeight β + mvPolyHeight lam +
    Real.log |(discr F : ℝ)|

/-- Base-change an integral bivariate curve form from `𝓞 F` to `F`. (`w569867`) -/
abbrev integralFormToField {F : Type} [Field F] [NumberField F]
    (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (BivariatePoly F)[X] :=
  G₀.map (MvPolynomial.map (algebraMap (𝓞 F) F))

/-- Reduce an integral bivariate curve form along `σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)`
followed by `wittConstCoeff`. (`w200149`) -/
abbrev reduceIntegralFormModP {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p))
    (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (BivariatePoly (PrimeFieldClosure p))[X] :=
  (G₀.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff)

/-- `reduceIntegralFormModP σ G` equals `G.map (MvPolynomial.map (wittConstCoeff.comp σ))`.
(`w050614`) -/
theorem reduceIntegralFormModP_eq_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p))
    (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduceIntegralFormModP σ G = G.map (MvPolynomial.map (wittConstCoeff.comp σ)) := by
  rw [reduceIntegralFormModP, Polynomial.map_map]
  congr 1
  ext <;> simp

/-- Resultant norm `Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)` over any
commutative ring `R`. (`w357832`) -/
def commRingResultantNorm {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

/-- `commRingResultantNorm` commutes with coefficient ring homomorphisms when `G` is monic.
(`w262859`) -/
theorem map_commRingResultantNorm :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (commRingResultantNorm G H) =
        commRingResultantNorm (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => map_norm_adjoinRoot (MvPolynomial.map φ) hG H

end ModelBaselineAndNorm

-- Project 11 · P.M20233 · lines 46–69
section HeightNonnegativity

variable {F : Type} [Field F] [NumberField F]

/-- Nonnegativity of `absoluteLogHeight` on a number field `F`. (`w552000`) -/
theorem absoluteLogHeight_nonneg' (x : F) : 0 ≤ absoluteLogHeight x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

/-- `absoluteLogHeight (0 : F) = 0`. (`w158926`) -/
theorem absoluteLogHeight_zero : absoluteLogHeight (0 : F) = 0 := by
  simp [absoluteLogHeight]

/-- Nonnegativity of `mvPolyHeight`. (`w893037`) -/
theorem mvPolyHeight_nonneg {σ : Type} (P : MvPolynomial σ F) : 0 ≤ mvPolyHeight P :=
  Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg' _

/-- Nonnegativity of `bivariatePolyHeight`. (`w203215`) -/
theorem bivariatePolyHeight_nonneg (G : (BivariatePoly F)[X]) : 0 ≤ bivariatePolyHeight G :=
  Finset.sum_nonneg fun _ _ => mvPolyHeight_nonneg _

/-- Nonnegativity of `polyHeight`. (`w115692`) -/
theorem polyHeight_nonneg (f : F[X]) : 0 ≤ polyHeight f :=
  Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg' _

end HeightNonnegativity

/-- Nonnegativity of `Real.log |(discr K : ℝ)|` for any number field `K`. (`w441119`) -/
theorem log_abs_discr_nonneg' (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

-- Project 11 · P.M20233 · lines 70–147
section CommRingDiffForms

variable {R : Type} [CommRing R]

/-- Coefficientwise partial derivative with respect to `i : Fin 2` over a commutative ring `R`.
(`w618566`) -/
def commRingPderivPoly (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) :
    (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

/-- Differential operator `α ∂₀ G + β ∂₁ G + λ ∂_Z G` over a commutative ring `R`.
(`w800221`) -/
def commRingDiffForm (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * commRingPderivPoly 0 G +
    C (MvPolynomial.C β) * commRingPderivPoly 1 G +
    C lam * derivative G

-- w621807
private theorem coeff_commRingPderivPoly (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (commRingPderivPoly i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [commRingPderivPoly, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

-- w493635
private theorem coeff_eq_zero_of_isCommRingBivariateForm {a N i : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) (hi : N < i) :
    G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

-- w377905
private theorem natCast_add_one_mvPoly (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

/-- Coefficient `j` of `commRingDiffForm G α β lam`. (`w791187`) -/
theorem coeff_commRingDiffForm (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (commRingDiffForm G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [commRingDiffForm, coeff_add, coeff_C_mul, coeff_commRingPderivPoly, coeff_derivative]

/-- `commRingDiffForm` commutes with coefficient ring homomorphisms. (`w201987`) -/
theorem map_commRingDiffForm {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (commRingDiffForm G α β lam).map (MvPolynomial.map f) =
      commRingDiffForm (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, coeff_commRingDiffForm, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

/-- Coefficients of `commRingDiffForm G α β lam` vanish at indices `i ≥ N`. (`w303007`) -/
theorem coeff_commRingDiffForm_eq_zero {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : IsCommRingBivariateForm a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ}
    (hi : N ≤ i) :
    (commRingDiffForm G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_isCommRingBivariateForm hG h, map_zero]
  simp [coeff_commRingDiffForm, hp, coeff_eq_zero_of_isCommRingBivariateForm hG (Nat.lt_succ_of_le hi)]

/-- Homogeneity of coefficients of `commRingDiffForm G α β lam`. (`w906552`) -/
theorem commRingDiffForm_isHomogeneous {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : IsCommRingBivariateForm a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (hlam : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((commRingDiffForm G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have hGi := hG.hom i hi.le
    have hd := hlam.mul ((hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1)))
    rw [coeff_commRingDiffForm, natCast_add_one_mvPoly]
    rw [h1] at hGi
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (pderiv_is_homogeneous hGi k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [coeff_commRingDiffForm_eq_zero hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end CommRingDiffForms

-- Project 11 · P.M20233 · lines 149–299
section FormTransferAndHomogeneity

/-- Base-changing `IsCommRingBivariateForm` to a field yields `IsBivariateForm`. (`w337613`) -/
theorem isBivariateForm_map_of_isCommRingBivariateForm {R K : Type} [CommRing R] [Field K]
    {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G)
    (φ : R →+* K) :
    IsBivariateForm a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.hom i hi).map φ

/-- Base-changing `IsBivariateForm` along a field homomorphism. (`w111506`) -/
theorem isBivariateForm_map {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ}
    {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) :
    IsBivariateForm a N (G.map (MvPolynomial.map f)) :=
  isBivariateForm_map_of_isCommRingBivariateForm ⟨hG.monic, hG.deg, hG.hom⟩ f

/-- `integralFormToField G₀` satisfies `IsBivariateForm a N`. (`w173215`) -/
theorem isBivariateForm_integralFormToField {F : Type} [Field F] [NumberField F] {a N : ℕ}
    {G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsCommRingBivariateForm a N G₀) :
    IsBivariateForm a N (integralFormToField G₀) :=
  isBivariateForm_map_of_isCommRingBivariateForm hG _

/-- `IsCommRingBivariateForm` descends along injective ring homomorphisms. (`w032341`) -/
theorem isCommRingBivariateForm_of_map_injective {R S : Type} [CommRing R] [CommRing S]
    [Nontrivial S] {f : R →+* S} (hf : Function.Injective f) {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (h : IsCommRingBivariateForm a N (G.map (MvPolynomial.map f))) :
    IsCommRingBivariateForm a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => is_homogeneous_of_map_injective hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.hom i hi

/-- Coefficient total degrees of an `IsCommRingBivariateForm a N G` are at most `a * N`.
(`w966492`) -/
theorem totalDegree_coeff_le_of_isCommRingBivariateForm {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.hom i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · simp [coeff_eq_zero_of_isCommRingBivariateForm hG hi]

/-- Support characterization for coefficients of `IsCommRingBivariateForm a N G`. (`w631687`) -/
theorem mem_support_coeff_of_isCommRingBivariateForm {R : Type} [CommRing R] {a N i : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, exponent_sum_eq_degree (hG.hom i hi) hm⟩
  · simp [coeff_eq_zero_of_isCommRingBivariateForm hG hi] at hm

/-- Exponent sum bound `m 0 + m 1 ≤ a * N` on supports of coefficients of
`IsCommRingBivariateForm a N G`. (`w198534`) -/
theorem exponent_sum_le_of_isCommRingBivariateForm {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) (i : ℕ)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (mem_support_coeff_of_isCommRingBivariateForm hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

/-- Coefficient `i` of `derivative G` for `G : (MvPolynomial (Fin 2) R)[X]`. (`w970786`) -/
theorem coeff_derivative_bivariate {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, natCast_add_one_mvPoly]

/-- Homogeneity of coefficients of `derivative G`. (`w710145`) -/
theorem coeff_derivative_isHomogeneous {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative_bivariate]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [coeff_eq_zero_of_isCommRingBivariateForm hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Coefficients of `derivative G` vanish for `N ≤ i`. (`w362897`) -/
theorem coeff_derivative_eq_zero_of_le {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [coeff_derivative_bivariate, coeff_eq_zero_of_isCommRingBivariateForm hG (Nat.lt_succ_of_le hi),
    mul_zero]

/-- Coefficient `n` of `pderivPoly i G`. (`w315522`) -/
theorem coeff_pderivPoly {K : Type} [Field K] (i : Fin 2) (G : (BivariatePoly K)[X]) (n : ℕ) :
    (pderivPoly i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  coeff_commRingPderivPoly i G n

-- w520482
private theorem isCommRingBivariateForm_of_isBivariateForm {K : Type} [Field K] {a N : ℕ}
    {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) : IsCommRingBivariateForm a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

/-- `resultantNorm G (derivative G)` is homogeneous of degree `N * (a * (N - 1))`. (`w560924`) -/
theorem resultantNorm_derivative_isHomogeneous {K : Type} [Field K] {a N : ℕ}
    {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) :
    (resultantNorm G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  resultantNorm_isHomogeneous hG
    (coeff_derivative_isHomogeneous (isCommRingBivariateForm_of_isBivariateForm hG))
    fun i hi => coeff_derivative_eq_zero_of_le (isCommRingBivariateForm_of_isBivariateForm hG) i
      (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

/-- `resultantNorm G (diffForm G α β lam)` is homogeneous of degree `N * (a * N - 1)`.
(`w450414`) -/
theorem resultantNorm_diffForm_isHomogeneous {K : Type} [Field K] {a N : ℕ}
    {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) (ha : 1 ≤ a) {lam : BivariatePoly K}
    (hlam : lam.IsHomogeneous (a - 1)) (α β : K) :
    (resultantNorm G (diffForm G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine resultantNorm_isHomogeneous hG
    (commRingDiffForm_isHomogeneous (isCommRingBivariateForm_of_isBivariateForm hG) ha hlam α β)
    fun i hi => ?_
  refine coeff_commRingDiffForm_eq_zero (isCommRingBivariateForm_of_isBivariateForm hG)
    (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

/-- Nonvanishing of `resultantNorm G (derivative G)` for `ModelData`. (`w253874`) -/
theorem resultantNorm_derivative_ne_zero {K : Type} [Field K] {a N : ℕ} {G : (BivariatePoly K)[X]}
    {α β : K} {lam : BivariatePoly K} (hD : ModelData a N G α β lam) :
    resultantNorm G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hle : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases hdiff0 : resultantNorm G (diffForm G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [hdiff0]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(resultantNorm_diffForm_isHomogeneous hD.form ha hD.lamHom α β).totalDegree hdiff0] at h
    omega

/-- Weighted scaling identity for evaluating `IsBivariateForm a N G` at `(μ * x, μ * z, μ ^ a * y)`.
(`w112984`) -/
theorem eval₂_scaled_of_isBivariateForm {K : Type} [Field K] {a N : ℕ}
    {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_scaled_of_is_homogeneous (hG.hom i hiN), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel hiN], pow_add]
  ring

end FormTransferAndHomogeneity

-- Project 11 · P.M20233 · lines 301–390
section DehomogenizationAndFiveVar

/-- Dehomogenize coefficients of `G : (MvPolynomial (Fin 2) R)[X]` into `R[X][X]` over any
commutative ring `R`. (`w899477`) -/
def dehomogenizeCommRingForm {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

/-- `dehomogenizeCommRingForm` commutes with coefficient ring homomorphisms. (`w135479`) -/
theorem dehomogenizeCommRingForm_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    dehomogenizeCommRingForm (G.map (MvPolynomial.map φ)) =
      (dehomogenizeCommRingForm G).map (mapRingHom φ) := by
  rw [dehomogenizeCommRingForm, dehomogenizeCommRingForm, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

/-- Explicit formula for `bivariateCoeff (dehomogenizeCommRingForm G) (i, j)`. (`w901105`) -/
theorem bivariateCoeff_dehomogenizeCommRingForm {R : Type} [CommRing R]
    (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    bivariateCoeff (dehomogenizeCommRingForm G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [bivariateCoeff, dehomogenizeCommRingForm, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

-- w400893
private theorem natDegree_coeff_dehomogenizeCommRingForm_le {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) (i : ℕ) :
    ((dehomogenizeCommRingForm G).coeff i).natDegree ≤ a * (N - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := bivariateCoeff_dehomogenizeCommRingForm G i j
  rw [bivariateCoeff] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (mem_support_coeff_of_isCommRingBivariateForm hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

/-- `dehomogenizeCommRingForm G` satisfies `HasBivariateDegree N (a * N)`. (`w234267`) -/
theorem hasBivariateDegree_dehomogenizeCommRingForm {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) :
    HasBivariateDegree N (a * N) (dehomogenizeCommRingForm G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (natDegree_coeff_dehomogenizeCommRingForm_le hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

/-- Bundled degree, monicity, and weighted degree properties of `dehomogenizeForm G`.
(`w374725`) -/
theorem dehomogenizeForm_spec {K : Type} [Field K] {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) :
    (dehomogenizeForm G).Monic ∧ (dehomogenizeForm G).natDegree = N ∧
      HasBivariateDegree N (a * N) (dehomogenizeForm G) ∧
      WeightedDegLe a (a * N : ℕ) (dehomogenizeForm G) := by
  have hdeg : (dehomogenizeForm G).natDegree = N := by
    rw [dehomogenizeForm, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, hdeg,
    hasBivariateDegree_dehomogenizeCommRingForm (isCommRingBivariateForm_of_isBivariateForm hG),
    fun i hi => ?_⟩
  have hiN : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (hdeg ▸ h))
  have h1 := natDegree_coeff_dehomogenizeCommRingForm_le
    (isCommRingBivariateForm_of_isBivariateForm hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hiN]
  have h3 : ((dehomogenizeForm G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

/-- Evaluating `evalFiveVarForm G` at `z : Fin 5 → R` equals `G.eval₂ (eval ![z 0, z 2]) (z 1)`.
(`w766086`) -/
theorem eval_evalFiveVarForm {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (z : Fin 5 → R) :
    MvPolynomial.eval z (evalFiveVarForm G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [evalFiveVarForm, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

/-- Total degree of `evalFiveVarForm G` is at most `a * N` when `1 ≤ a` and
`IsCommRingBivariateForm a N G`. (`w652689`) -/
theorem totalDegree_evalFiveVarForm_le {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ}
    (ha : 1 ≤ a) {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsCommRingBivariateForm a N G) :
    (evalFiveVarForm G).totalDegree ≤ a * N := by
  rw [evalFiveVarForm, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.hom i hiN).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hiN
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end DehomogenizationAndFiveVar

/-! ### Wronskian Uniqueness and Reducible Dichotomy (`P.M16247`) -/

-- Project 11 · P.M16247 · lines 11–143
section WronskianDichotomy

-- w464294
private theorem hasBivariateDegree_of_weightedDegLe {K : Type} [Field K] {a A n : ℕ}
    {u : K[X][X]} (hw : WeightedDegLe a n u) (hA : u.natDegree ≤ A) :
    HasBivariateDegree A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

-- w718351
private theorem hasBivariateDegree_derivative_pred {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : HasBivariateDegree A T u) : HasBivariateDegree (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative.2⟩

/-- Over a characteristic-`0` field `L`, an irreducible monic `G : L[X][X]` of degree `N ≥ 1`
(still irreducible over `AlgebraicClosure L`) admits only trivial low-degree Wronskian solutions
`u = c * G'` (`w = 0`) and only the zero low-degree syzygy `(0, 0)`. (`w083983`) -/
theorem wronskian_and_syzygy_charZero_uniqueness :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → SatisfiesDifferentialEquation G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G hGmon hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := hGmon.map _
  have hdegb : (G.map (mapRingHom ι)).natDegree = N := by rw [hGmon.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivative_ne_zero_of_monic hmb (by omega) (by rw [hdegb]; exact_mod_cast (by omega : N ≠ 0))
  have hdeg_deriv : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [hdegb])
  constructor
  · intro u w hu hR
    have hRb := differential_equation_map ι hR
    obtain ⟨cb, hcb⟩ := dvd_sub_const_mul_derivative (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have hu_eq : u.map (mapRingHom ι) = C (C cb) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [hdegb]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans hdeg_deriv))) (by omega)
    have hGderiv_coeff : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, hGmon.coeff_natDegree,
        one_mul]
    have hcoeff0 := congrArg (fun q => (q.coeff (N - 1)).coeff 0) hu_eq
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, hGderiv_coeff,
      Polynomial.map_natCast, natCast_coeff_zero] at hcoeff0
    have hNne : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have hcb_eq : cb = ι c := by
      rw [map_div₀, hcoeff0, map_natCast, mul_div_cancel_right₀ cb (by exact_mod_cast hNne)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← hcb_eq, ← derivative_map]
      exact hu_eq
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [SatisfiesDifferentialEquation, iteratedWronskian, hu',
        infinitesimal_derivation_const_mul] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left hGmon.ne_zero
  · intro x y hy hxy
    have hmap : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination hmap⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [hdegb]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right hGmon.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

/-- Over a characteristic-`p` field with `N < p`, any nontrivial monic factorization
`G = G₁ * G₂` with `WeightedDegLe a (a * N) G` yields either a nontrivial Wronskian solution
or a nonzero low-degree syzygy. (`w837267`) -/
theorem wronskian_or_syzygy_of_reducible :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      WeightedDegLe a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], HasBivariateDegree (N - 1) (a * N) u ∧
        HasBivariateDegree (2 * N) (2 * a * N) w ∧
        SatisfiesDifferentialEquation G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], HasBivariateDegree (N - 1) (a * N) x ∧
          HasBivariateDegree (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 hdeg1 hdeg2 hN hNp hwt
  have hsum : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨hw1, hw2⟩ := weightedDegFactor_holds K a N G G₁ G₂ hG h1 h2 hN hwt
  have bG1 : HasBivariateDegree G₁.natDegree (a * G₁.natDegree) G₁ :=
    hasBivariateDegree_of_weightedDegLe hw1 le_rfl
  have bG2 : HasBivariateDegree G₂.natDegree (a * G₂.natDegree) G₂ :=
    hasBivariateDegree_of_weightedDegLe hw2 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, hsum]
  have hg : derivative G ≠ 0 :=
    derivative_ne_zero_of_monic (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) hNp)
  refine ⟨hg, ?_⟩
  have bG : HasBivariateDegree N (a * N) G := by
    rw [hG, ← hsum, mul_add]
    exact bG1.mul bG2
  have dG1 := hasBivariateDegree_derivative_pred bG1
  have dG2 := hasBivariateDegree_derivative_pred bG2
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, dG2.neg.mono (by omega) (by omega),
      (bG2.const_mul _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (derivative_ne_zero_of_monic h2 hdeg2 (hcast _ hdeg2 (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := differential_equation_of_product G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (dG1.mul bG2).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have bdG := bG.derivative
    have bcdG := bG.coeffDerivative
    have hmix12 : HasBivariateDegree N (a * N)
        (derivative G₂ * coeffDerivative G₁ - coeffDerivative G₂ * derivative G₁) :=
      ((bG2.derivative.mul bG1.coeffDerivative).mono (by omega) (by omega)).sub
        ((bG2.coeffDerivative.mul bG1.derivative).mono (by omega) (by omega))
    have hmixG : ∀ {A T : ℕ} {v : K[X][X]}, HasBivariateDegree A T v →
        HasBivariateDegree (N + A) (a * N + T) (mixedWronskian G v) := fun hv =>
      (bdG.mul hv.coeffDerivative).sub (bcdG.mul hv.derivative)
    have haN2 : 2 * a * N = a * N + a * N := by ring
    have t1 := ((bG1.derivative.mul bG2.derivative).mul hmix12).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (bG2.derivative.mul (hmixG bG1.derivative)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t3 := (bG1.derivative.mul (hmixG bG2.derivative)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.neg.add t2).sub t3

end WronskianDichotomy

end MordellPlaneCurvesReading.Arith
