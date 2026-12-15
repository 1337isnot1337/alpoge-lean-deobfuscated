/- Reading edition
Constructs the classical modular polynomial by taking norms of E4³ − yΔ translated by
diag(N,1) over coset representatives, writing them as Δ-powers times polynomials in j, and
interpolating.
-/

import Mathlib
import P.AdditionalResults.J.JFunctionModularRelationSpecs
import P.AdditionalResults.J.JInvariantAnalyticProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.J.ModularPolynomialConstruction2

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups Pointwise

noncomputable section


theorem E4_pow_qExpansion_const (n : ℕ) : (PowerSeries.coeff 0) (qExpansion 1 ⇑(E₄.pow n)) = 1 := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_zero_eq_constantCoeff,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow]

theorem level_one_form_eq_disc_pow_poly_j : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ,
    P.natDegree ≤ m ∧ ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (ModularUnlikelyIntersections.jScaled τ) := by
  intro m
  induction m with
  | zero =>
    intro f
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (b := 0) (by simp) f)
    refine ⟨Polynomial.C c, by simp, fun τ => ?_⟩
    have h := congrFun hc τ
    simp only [coe_mcast, Function.const_apply] at h
    simp [h]
  | succ m ih =>
    intro f
    set c := (PowerSeries.coeff 0) (qExpansion 1 ⇑f) with hc
    let E : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (m + 1)))
    have hCoeEPow : ⇑E = ⇑(E₄.pow (3 * (m + 1))) := coe_mcast _ _
    let g : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) := f - c • E
    have hg0 : (PowerSeries.coeff 0) (qExpansion 1 ⇑g) = 0 := by
      have h1 : ⇑g = ⇑f - ⇑(c • E) := rfl
      rw [h1, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • E),
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E,
        map_sub, PowerSeries.coeff_smul, hCoeEPow, E4_pow_qExpansion_const, smul_eq_mul, mul_one, ← hc, sub_self]
    let g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)
    let h' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) g'
    obtain ⟨P', hdeg, hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', ?_, fun τ => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hdeg.trans (Nat.le_succ m)))
      exact Polynomial.natDegree_C_mul_X_pow_le c (m + 1)
    · have hgt : g τ = discriminant τ * h' τ := by
        rw [show h' τ = g' τ from congrFun (coe_mcast _ _) τ,
          ModularForm.discriminant_mul_discriminantEquiv_apply, ModularForm.toCuspForm_apply]
      have hf : f τ = g τ + c * E τ := by
        show f τ = (f τ - c * E τ) + c * E τ
        ring
      have hE : E τ = (ModularUnlikelyIntersections.jScaled τ * discriminant τ) ^ (m + 1) := by
        rw [hCoeEPow, ModularForm.coe_pow, Pi.pow_apply, ModularUnlikelyIntersections.jScaled_mul_discriminant, ← pow_mul]
      rw [hf, hgt, hP' τ, hE]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring


def scaleMat (n : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((n + 1 : ℕ) : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; positivity)

def scaleMatReal (n : ℕ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (scaleMat n)

theorem diagScaleR_matrix (n : ℕ) : (scaleMatReal n : Matrix (Fin 2) (Fin 2) ℝ) = !![((n + 1 : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleMatReal, scaleMat, Matrix.GeneralLinearGroup.map]

theorem diagScaleR_det (n : ℕ) : ((scaleMatReal n).det : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, diagScaleR_matrix, Matrix.det_fin_two_of]; ring

theorem diagScaleR_det_pos (n : ℕ) : 0 < ((scaleMatReal n).det : ℝ) := by
  rw [diagScaleR_det]; positivity

instance instIsArithmeticConjugateModularGroup (n : ℕ) : (ConjAct.toConjAct (scaleMatReal n)⁻¹ • 𝒮ℒ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj 𝒮ℒ (scaleMat n)⁻¹
  rwa [map_inv] at h

theorem diagScaleR_smul (n : ℕ) (w : ℍ) : ((scaleMatReal n • w : ℍ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (w : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (diagScaleR_det_pos n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, diagScaleR_matrix]

theorem sigma_diagScaleR (n : ℕ) (z : ℂ) : UpperHalfPlane.σ (scaleMatReal n) z = z := by
  have h := diagScaleR_det_pos n
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [UpperHalfPlane.σ, h]

theorem denom_diagScaleR (n : ℕ) (w : ℂ) : UpperHalfPlane.denom (scaleMatReal n) w = 1 := by
  simp [UpperHalfPlane.denom, diagScaleR_matrix]

def ValuedField (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 11 * UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ)

theorem quotientFunc_translate_eq_slash {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    quotientFunc (ModularForm.translate f (scaleMatReal n))
        (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧ :
          𝒮ℒ ⧸ (ConjAct.toConjAct (scaleMatReal n)⁻¹ • 𝒮ℒ).subgroupOf 𝒮ℒ) τ =
      ((⇑f ∣[(12 : ℤ)] scaleMatReal n) ∣[(12 : ℤ)] γ⁻¹) τ := by
  rw [quotientFunc_mk, ModularForm.coe_translate]
  show ((⇑f ∣[(12 : ℤ)] scaleMatReal n) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹) τ = _
  rw [← map_inv]
  rfl

theorem slash_diagScale_eq {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑f ∣[(12 : ℤ)] scaleMatReal n) ∣[(12 : ℤ)] γ⁻¹) τ =
      ValuedField n γ τ * f (scaleMatReal n • (γ⁻¹ • τ)) := by
  rw [ModularForm.SL_slash_apply, ModularForm.slash_apply, sigma_diagScaleR, denom_diagScaleR, diagScaleR_det, ValuedField]
  have h : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
  rw [h]
  norm_num
  ring

theorem slashFactor_ne_zero (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ValuedField n γ τ ≠ 0 := by
  unfold ValuedField
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

abbrev BoundedRepresentation (n : ℕ) : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct (scaleMatReal n)⁻¹ • 𝒮ℒ

abbrev BoundedFormData (n : ℕ) : Type := 𝒮ℒ ⧸ (BoundedRepresentation n).subgroupOf 𝒮ℒ

def GeometricPointStabilizers : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

def discForm : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def IsAdmissibleData2 (y : ℂ) : ModularForm 𝒮ℒ 12 := GeometricPointStabilizers - y • discForm

theorem e4CubeForm_apply (w : ℍ) : GeometricPointStabilizers w = E₄ w ^ 3 := by
  have h : ⇑GeometricPointStabilizers = ⇑(E₄.pow 3) := ModularForm.coe_mcast _ _
  rw [h, ModularForm.coe_pow, Pi.pow_apply]

theorem discForm_apply (w : ℍ) : discForm w = discriminant w := rfl

theorem jShiftForm_apply (y : ℂ) (w : ℍ) : IsAdmissibleData2 y w = discriminant w * (ModularUnlikelyIntersections.jScaled w - y) := by
  have h1 : IsAdmissibleData2 y w = GeometricPointStabilizers w - y * discForm w := rfl
  rw [h1, e4CubeForm_apply, discForm_apply, ← ModularUnlikelyIntersections.jScaled_mul_discriminant]
  ring

def extendModuli {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ) (q : BoundedFormData n)
    (τ : ℍ) : ℂ :=
  quotientFunc (ModularForm.translate f (scaleMatReal n)) q τ

def cosetOf (n : ℕ) (γ : SL(2, ℤ)) : BoundedFormData n :=
  ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧

theorem rep (n : ℕ) (q : BoundedFormData n) : ∃ γ : SL(2, ℤ), q = cosetOf n γ := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨_, ⟨γ, rfl⟩⟩ := h
    exact ⟨γ, rfl⟩

theorem cosetValue_cosetOf {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    extendModuli f n (cosetOf n γ) τ = ValuedField n γ τ * f (scaleMatReal n • (γ⁻¹ • τ)) := by
  unfold extendModuli cosetOf
  rw [quotientFunc_translate_eq_slash, slash_diagScale_eq]

theorem cosetValue_jShiftForm (n : ℕ) (y : ℂ) (q : BoundedFormData n) (τ : ℍ) :
    extendModuli (IsAdmissibleData2 y) n q τ = extendModuli GeometricPointStabilizers n q τ - y * extendModuli discForm n q τ := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [cosetValue_cosetOf, cosetValue_cosetOf, cosetValue_cosetOf, jShiftForm_apply, e4CubeForm_apply, discForm_apply, ← ModularUnlikelyIntersections.jScaled_mul_discriminant]
  ring

def modularNormPoly (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  letI := Fintype.ofFinite (BoundedFormData n)
  ∏ q : BoundedFormData n, (Polynomial.C (extendModuli GeometricPointStabilizers n q τ) - Polynomial.C (extendModuli discForm n q τ) * Polynomial.X)

theorem norm_translate_eq_eval (n : ℕ) (y : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (IsAdmissibleData2 y) (scaleMatReal n))) τ = (modularNormPoly n τ).eval y := by
  let _ := Fintype.ofFinite (BoundedFormData n)
  rw [ModularForm.coe_norm, Finset.prod_apply, modularNormPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := cosetValue_jShiftForm n y q τ
  unfold extendModuli at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, extendModuli]
  ring

theorem modularNormPoly_natDegree_le (n : ℕ) (τ : ℍ) : (modularNormPoly n τ).natDegree ≤ Nat.card (BoundedFormData n) := by
  let _ := Fintype.ofFinite (BoundedFormData n)
  rw [Nat.card_eq_fintype_card, modularNormPoly]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _q : BoundedFormData n, 1 := Finset.sum_le_sum fun q _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    _ = Fintype.card (BoundedFormData n) := by simp

theorem eval_linear_factor (n : ℕ) (y : ℂ) (q : BoundedFormData n) (τ : ℍ) :
    (Polynomial.C (extendModuli GeometricPointStabilizers n q τ) - Polynomial.C (extendModuli discForm n q τ) * Polynomial.X).eval y =
      extendModuli (IsAdmissibleData2 y) n q τ := by
  rw [cosetValue_jShiftForm]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem modularNormPoly_eval_eq_zero_iff (n : ℕ) (τ : ℍ) (y : ℂ) :
    (modularNormPoly n τ).eval y = 0 ↔ ∃ γ : SL(2, ℤ), ModularUnlikelyIntersections.jScaled (scaleMatReal n • (γ⁻¹ • τ)) = y := by
  let _ := Fintype.ofFinite (BoundedFormData n)
  rw [modularNormPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    obtain ⟨γ, rfl⟩ := rep n q
    rw [eval_linear_factor, cosetValue_cosetOf, jShiftForm_apply] at hq
    refine ⟨γ, ?_⟩
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (slashFactor_ne_zero n γ τ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (discriminant_ne_zero _)
      · exact sub_eq_zero.mp h
  · rintro ⟨γ, hγ⟩
    refine ⟨cosetOf n γ, Finset.mem_univ _, ?_⟩
    rw [eval_linear_factor, cosetValue_cosetOf, jShiftForm_apply, hγ, sub_self, mul_zero, mul_zero]

theorem modularNormPoly_ne_zero (n : ℕ) (τ : ℍ) : modularNormPoly n τ ≠ 0 := by
  let _ := Fintype.ofFinite (BoundedFormData n)
  rw [modularNormPoly, Finset.prod_ne_zero_iff]
  intro q _ h
  obtain ⟨γ, rfl⟩ := rep n q
  have h1 : (Polynomial.C (extendModuli GeometricPointStabilizers n (cosetOf n γ) τ) -
      Polynomial.C (extendModuli discForm n (cosetOf n γ) τ) * Polynomial.X).coeff 1 =
        -extendModuli discForm n (cosetOf n γ) τ := by simp
  rw [h, Polynomial.coeff_zero, cosetValue_cosetOf, discForm_apply] at h1
  exact mul_ne_zero (slashFactor_ne_zero n γ τ) (discriminant_ne_zero _) (neg_eq_zero.mp h1.symm)

def HeightElimination (n : ℕ) (y : ℂ) : ModularForm 𝒮ℒ ((12 * Nat.card (BoundedFormData n) : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (IsAdmissibleData2 y) (scaleMatReal n)))

def isDefinedAtLevel (n k : ℕ) : Polynomial ℂ := Classical.choose (level_one_form_eq_disc_pow_poly_j _ (HeightElimination n k))

theorem modularNormPoly_eval_nat (n k : ℕ) (τ : ℍ) :
    (modularNormPoly n τ).eval (k : ℂ) = discriminant τ ^ Nat.card (BoundedFormData n) * (isDefinedAtLevel n k).eval (ModularUnlikelyIntersections.jScaled τ) := by
  rw [← norm_translate_eq_eval]
  have h := (Classical.choose_spec (level_one_form_eq_disc_pow_poly_j _ (HeightElimination n k))).2 τ
  rw [show HeightElimination n k τ = _ from congrFun (ModularForm.coe_mcast _ _) τ] at h
  exact h

def constrainedValue (n : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (Nat.card (BoundedFormData n) + 1),
    Polynomial.C (isDefinedAtLevel n k) *
      (Lagrange.basis (Finset.range (Nat.card (BoundedFormData n) + 1)) (fun i : ℕ => (i : ℂ)) k).map
        Polynomial.C

theorem evalEval_modularPoly (n : ℕ) (τ : ℍ) (y : ℂ) :
    Polynomial.evalEval (ModularUnlikelyIntersections.jScaled τ) y (constrainedValue n) =
      (modularNormPoly n τ).eval y / discriminant τ ^ Nat.card (BoundedFormData n) := by
  have hΔ : discriminant τ ^ Nat.card (BoundedFormData n) ≠ 0 := pow_ne_zero _ (discriminant_ne_zero τ)
  set R := modularNormPoly n τ * Polynomial.C (discriminant τ ^ Nat.card (BoundedFormData n))⁻¹ with hR
  have hdeg : R.degree < ((Finset.range (Nat.card (BoundedFormData n) + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (Polynomial.degree_le_natDegree)
      Polynomial.degree_C_le) ?_
    rw [add_zero]
    exact_mod_cast Nat.lt_succ_of_le (modularNormPoly_natDegree_le n τ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (Nat.card (BoundedFormData n) + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hL := Lagrange.eq_interpolate hinj hdeg
  have hEvalREq : (fun i : ℕ => R.eval (i : ℂ)) = fun i => (isDefinedAtLevel n i).eval (ModularUnlikelyIntersections.jScaled τ) := by
    funext i
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C, modularNormPoly_eval_nat]
    field_simp
  rw [hEvalREq] at hL
  have h2 : Polynomial.evalEval (ModularUnlikelyIntersections.jScaled τ) y (constrainedValue n) =
      (Lagrange.interpolate (Finset.range (Nat.card (BoundedFormData n) + 1)) (fun i : ℕ => (i : ℂ))
        fun i => (isDefinedAtLevel n i).eval (ModularUnlikelyIntersections.jScaled τ)).eval y := by
    rw [Lagrange.interpolate_apply, constrainedValue, Polynomial.eval_finsetSum, Polynomial.evalEval,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_map]
  rw [h2, ← hL, hR, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]

theorem modular_polynomial_exists_proof : ModularUnlikelyIntersections.J.ModularPolynomialExists := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨constrainedValue n, ?_, fun x y => ?_⟩
  · intro h0
    apply modularNormPoly_ne_zero n UpperHalfPlane.I
    refine Polynomial.funext fun y => ?_
    have h := evalEval_modularPoly n UpperHalfPlane.I y
    rw [h0] at h
    simp only [Polynomial.evalEval, Polynomial.eval_zero] at h
    rw [Polynomial.eval_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (pow_ne_zero _ (discriminant_ne_zero _))
  · have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (BoundedFormData n) ≠ 0 :=
      fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := ModularUnlikelyIntersections.J.siegel_action_properties x
      rw [evalEval_modularPoly, div_eq_zero_iff, or_iff_left (hΔ τ), modularNormPoly_eval_eq_zero_iff] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ⁻¹ • τ, scaleMatReal n • (γ⁻¹ • τ), diagScaleR_smul n _, ?_, hγ.symm⟩
      exact ((ModularUnlikelyIntersections.J.JAnalyticFacts.j_invariant_and_discriminant_transform γ⁻¹ τ).1).symm
    · rintro ⟨σ, σ', hσ', rfl, rfl⟩
      rw [evalEval_modularPoly, div_eq_zero_iff, or_iff_left (hΔ σ), modularNormPoly_eval_eq_zero_iff]
      refine ⟨1, ?_⟩
      have h1 : scaleMatReal n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
        apply UpperHalfPlane.ext
        rw [inv_one, one_smul, diagScaleR_smul, hσ']
      rw [h1]

end

end ModularUnlikelyIntersections.J.ModularPolynomialConstruction2

namespace ModularUnlikelyIntersections.J

theorem level_one_forms_poly_spec : ModularUnlikelyIntersections.J.LevelOneFormsPolynomialInJ := ModularPolynomialConstruction2.level_one_form_eq_disc_pow_poly_j

theorem modular_polynomial_exists_spec : ModularUnlikelyIntersections.J.ModularPolynomialExists := ModularPolynomialConstruction2.modular_polynomial_exists_proof

theorem form_and_modular_poly_spec : ModularUnlikelyIntersections.J.ModularRelationProperties := ⟨level_one_forms_poly_spec, modular_polynomial_exists_spec⟩

end ModularUnlikelyIntersections.J
