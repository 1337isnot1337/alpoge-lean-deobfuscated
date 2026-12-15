import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Basic
import MordellPlaneCurves.Arith.ModelNormalization
import MordellPlaneCurves.Arith.ModelSpecs
import MordellPlaneCurves.Arith.NumberFieldBasis
import MordellPlaneCurves.Arith.NumberFieldHeights
import MordellPlaneCurves.Arith.PolynomialHeights
import MordellPlaneCurves.Arith.WittModelSpecs

/-!
# Bivariate Chart Shifts, Integral Clearing, and Five-Variable Integral Witnesses

Reading edition of project 11 integral-clearing and model-transformation modules:
- `P.M18083` (lines 1–201): invertible bivariate shift-and-scale maps `shiftScaleBivariate`
  (`w702063`) and `invShiftScaleBivariate` (`w407851`), preservation of `ModelData`
  (`modelData_shiftScaleBivariate` / `w761238`), and point-evaluation transformation
  (`eval₂_map_shiftScaleBivariate` / `w233419`).
- `P.M80029` (lines 1–211): denominator clearing over `𝓞 F`
  (`exists_pos_nat_denom_clearing` / `w723253`, `exists_common_nat_denom_clearing` / `w893390`),
  shift height bounds (`absoluteLogHeight_add_nat_le` / `w041655`,
  `absoluteLogHeight_sub_nat_le` / `w478525`), bounded-infinite-place height bound
  (`absoluteLogHeight_le_of_infinitePlaces_le_two` / `w382617`), and integrality/house bounds
  for `C (m ^ c) * shiftScaleBivariate m j p`.
- `P.M24538` (lines 1–107): scaled discriminant nonvanishing and solution lift, Cauchy root bound
  (`norm_le_nat_mul_of_monic_poly_bound` / `w521418`), embedding norm bound
  (`norm_embedding_mul_abs_algebraNorm_le` / `w102711`), and bounded integral remainder
  (`exists_int_remainder_house_le` / `w471683`).
- `P.M90266` (lines 1–265): five-variable house bounds (`house_coeff_evalFiveVarForm_le` /
  `w216068`), bounded-height Bézout representations (`exists_bounded_linear_combination_mem_span`
  / `w837068`), and integral solution lifting (`exists_integral_solution_house_le` / `w662913`).
- `P.M22479` (lines 1–210): explicit constant `integralClearingConst` (`w322994`) and full
  five-variable integral witness existence under `∀ w, w t' ≤ 2`
  (`exists_integral_fiveVar_witness_of_infinitePlaces_le_two` / `w643708`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules (`P.M35372`, `P.M21353`, `P.M30392`, `P.M93694`) can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial Module
open RationalAbcReading

/-! ### Invertible Bivariate Shift-and-Scale Transformations (`P.M18083`) -/

-- Project 11 · P.M18083 · lines 10–200
section ShiftScaleBivariate

variable {K : Type} [Field K]

/-- Linear bivariate change of variables `(X₀, X₁) ↦ (m * (X₀ - j * X₁), m * X₁)`. (`w702063`) -/
def shiftScaleBivariate (m j : K) : BivariatePoly K →ₐ[K] BivariatePoly K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

/-- Inverse linear bivariate change of variables
`(X₀, X₁) ↦ (m⁻¹ * (X₀ + j * X₁), m⁻¹ * X₁)`. (`w407851`) -/
def invShiftScaleBivariate (m j : K) : BivariatePoly K →ₐ[K] BivariatePoly K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem shiftScaleBivariate_X_zero (m j : K) :
    shiftScaleBivariate m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [shiftScaleBivariate]

@[simp] theorem shiftScaleBivariate_X_one (m j : K) :
    shiftScaleBivariate m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [shiftScaleBivariate]

@[simp] theorem shiftScaleBivariate_C (m j c : K) :
    shiftScaleBivariate m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [shiftScaleBivariate]

/-- `shiftScaleBivariate m j` as a `K`-algebra equivalence when `m ≠ 0`. (`w768383`) -/
def shiftScaleBivariateEquiv {m : K} (hm : m ≠ 0) (j : K) : BivariatePoly K ≃ₐ[K] BivariatePoly K :=
  AlgEquiv.ofAlgHom (shiftScaleBivariate m j) (invShiftScaleBivariate m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : BivariatePoly K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [invShiftScaleBivariate, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, shiftScaleBivariate_C,
          shiftScaleBivariate_X_zero, shiftScaleBivariate_X_one]
        linear_combination (MvPolynomial.X 0 : BivariatePoly K) * h
      · simp only [invShiftScaleBivariate, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
          shiftScaleBivariate_C, shiftScaleBivariate_X_one]
        linear_combination (MvPolynomial.X 1 : BivariatePoly K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : BivariatePoly K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, shiftScaleBivariate_X_zero,
          AlgHom.coe_id, id_eq]
        simp only [invShiftScaleBivariate, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : BivariatePoly K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, shiftScaleBivariate_X_one,
          AlgHom.coe_id, id_eq]
        simp only [invShiftScaleBivariate, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : BivariatePoly K) * h)

-- w507350
private theorem shiftScaleBivariateEquiv_apply {m : K} (hm : m ≠ 0) (j : K) (p : BivariatePoly K) :
    shiftScaleBivariateEquiv hm j p = shiftScaleBivariate m j p := rfl

-- w128048
private theorem isHomogeneous_shiftScaleBivariate_X (m j : K) (i : Fin 2) :
    (shiftScaleBivariate m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : BivariatePoly K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, shiftScaleBivariate_X_zero,
    shiftScaleBivariate_X_one]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

-- w272608
private theorem isHomogeneous_shiftScaleBivariate (m j : K) {p : BivariatePoly K} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    (shiftScaleBivariate m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [shiftScaleBivariate] using
    isHomogeneous_shiftScaleBivariate_X m j i
  rwa [one_mul] at h

-- w993714
private theorem totalDegree_shiftScaleBivariate_le (m j : K) (p : BivariatePoly K) :
    (shiftScaleBivariate m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (isHomogeneous_shiftScaleBivariate m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

-- w168467
private theorem map_comp_shiftScaleBivariate {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K) =
      (shiftScaleBivariate (φ m) (φ j) : BivariatePoly L →+* BivariatePoly L).comp
        (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

-- w765799
private theorem pderiv_shiftScaleBivariate (m j : K) (p : BivariatePoly K) :
    MvPolynomial.pderiv 0 (shiftScaleBivariate m j p) =
        MvPolynomial.C m * shiftScaleBivariate m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (shiftScaleBivariate m j p) =
        MvPolynomial.C m * shiftScaleBivariate m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * shiftScaleBivariate m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

-- w654837
private theorem diffForm_map_shiftScaleBivariate (G : (BivariatePoly K)[X]) (α β m j : K)
    (lam : BivariatePoly K) :
    diffForm (G.map (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K))
        (m * (α + j * β)) (m * β) (MvPolynomial.C (m ^ 2) * shiftScaleBivariate m j lam) =
      C (MvPolynomial.C (m ^ 2)) *
        (diffForm G α β lam).map (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K) := by
  ext1 n
  simp only [diffForm, coeff_add, coeff_C_mul, coeff_pderivPoly, coeff_map, coeff_derivative,
    RingHom.coe_coe, (pderiv_shiftScaleBivariate m j _).1, (pderiv_shiftScaleBivariate m j _).2]
  simp only [map_mul, map_add, map_pow, shiftScaleBivariate_C, map_natCast, map_one]
  ring

-- w723359
private theorem dvd_norm_C_mul {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

/-- Point evaluation of `shiftScaleBivariate m j p` at `![x, z]`. (`w393570`) -/
theorem eval_shiftScaleBivariate (m j x z : K) (p : BivariatePoly K) :
    MvPolynomial.eval ![x, z] (shiftScaleBivariate m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

/-- `resultantNorm` commutes with `shiftScaleBivariate m j`. (`w160341`) -/
theorem resultantNorm_map_shiftScaleBivariate {G : (BivariatePoly K)[X]} (hG : G.Monic) (m j : K) :
    resultantNorm (G.map (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K))
        (derivative (G.map (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K))) =
      shiftScaleBivariate m j (resultantNorm G (derivative G)) := by
  rw [derivative_map, resultantNorm, resultantNorm]
  exact (map_norm_adjoinRoot (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K) hG
    (derivative G)).symm

/-- `ModelData` is preserved by `shiftScaleBivariate m j` when `m ≠ 0`. (`w761238`) -/
theorem modelData_shiftScaleBivariate {a N : ℕ} {G : (BivariatePoly K)[X]} {α β : K}
    {lam : BivariatePoly K} (hD : ModelData a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    ModelData a N (G.map (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K))
      (m * (α + j * β)) (m * β) (MvPolynomial.C (m ^ 2) * shiftScaleBivariate m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact isHomogeneous_shiftScaleBivariate m j (hD.form.hom i hi)⟩
  lamHom := (isHomogeneous_shiftScaleBivariate m j hD.lamHom).C_mul _
  irred := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, map_comp_shiftScaleBivariate, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (shiftScaleBivariateEquiv ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.irred
  R := by
    intro h h1 h2
    let e := shiftScaleBivariateEquiv hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : BivariatePoly K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [resultantNorm_map_shiftScaleBivariate hD.form.monic] at h1
    rw [diffForm_map_shiftScaleBivariate, resultantNorm, dvd_norm_C_mul hu,
      ← map_norm_adjoinRoot (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K)
        hD.form.monic] at h2
    have h1' : e.symm h ∣ resultantNorm G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← shiftScaleBivariateEquiv_apply hm j, AlgEquiv.symm_apply_apply] at this
    have h2' : e.symm h ∣ resultantNorm G (diffForm G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← shiftScaleBivariateEquiv_apply hm j, AlgEquiv.symm_apply_apply] at this
    have hdeg : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← shiftScaleBivariateEquiv_apply hm j] using
        totalDegree_shiftScaleBivariate_le m j (e.symm h)
    have := hD.R _ h1' h2'
    omega

/-- Evaluating `G.map (shiftScaleBivariate m j)` at `(![1, t / (1 + j * t)], (m / (1 + j * t)) ^ a * s)`.
(`w233419`) -/
theorem eval₂_map_shiftScaleBivariate {a N : ℕ} {G : (BivariatePoly K)[X]}
    (hG : IsBivariateForm a N G) (m j s t : K) (hj : 1 + j * t ≠ 0) :
    (G.map (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K)).eval₂
        (MvPolynomial.eval ![1, t / (1 + j * t)]) ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp
      (shiftScaleBivariate m j : BivariatePoly K →+* BivariatePoly K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, eval_shiftScaleBivariate]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, eval₂_scaled_of_isBivariateForm hG]

end ShiftScaleBivariate

/-! ### Denominator Clearing and Integral Polynomial House Bounds (`P.M80029`) -/

-- Project 11 · P.M80029 · lines 15–207
section DenominatorClearing

variable {F : Type} [Field F] [NumberField F]

/-- Clear denominators of a single element `x : F` by a positive natural number `n` with
`log n ≤ [F : ℚ] * ht x` and `log (max 1 (house x)) ≤ [F : ℚ] * ht x`. (`w723253`) -/
theorem exists_pos_nat_denom_clearing (x : F) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 F, (y : F) = n * x) ∧
      Real.log n ≤ finrank ℚ F * absoluteLogHeight x ∧
      Real.log (max 1 (house x)) ≤ finrank ℚ F * absoluteLogHeight x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb0
  change ∃ n : ℕ, _ ∧ (∃ y : 𝓞 F, (y : F) = n * ((a : F) / b)) ∧ _ ∧ _
  have hF := finrank_mul_absoluteLogHeight_add_log_absNorm_span F a b hb0
  set I : Ideal (𝓞 F) := Ideal.span {a, b}
  have hbI : b ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hbI)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hb0 hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    intro h
    rw [h, Ideal.mem_bot] at hbI
    exact hb0 hbI
  have hlogb : logAbsNorm b =
      Real.log (Ideal.absNorm I : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [logAbsNorm, ← Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0),
      ← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  set t := (a : F) / b
  have hw0 : ∀ w : InfinitePlace F, 0 ≤ (w.mult : ℝ) * Real.log (max 1 (w t)) :=
    fun w ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) :=
    Finset.sum_nonneg fun w _ ↦ hw0 w
  have hbound (w : InfinitePlace F) :
      Real.log (max 1 (w t)) ≤ finrank ℚ F * absoluteLogHeight t := by
    have h1 := Finset.single_le_sum (fun v _ ↦ hw0 v) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w t)) ≤ (w.mult : ℝ) * Real.log (max 1 (w t)) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) (by exact_mod_cast w.mult_pos)
    have := Real.log_natCast_nonneg (Ideal.absNorm B)
    linarith
  have hd : 0 ≤ finrank ℚ F * absoluteLogHeight t :=
    mul_nonneg (Nat.cast_nonneg _) (absoluteLogHeight_nonneg' t)
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 F) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) (Ideal.subset_span (by simp))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 F) F) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : F) * (b : F) = (Ideal.absNorm B : F) * (a : F) at e
    change (y : F) = _ * ((a : F) / b)
    rw [mul_div_assoc', eq_div_iff hbF, e]
  · refine logHouse_le_of_le_exp hd
      (house_le_of_embeddings _ (Real.exp_pos _).le fun φ ↦ ?_)
    have hw := hbound (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at hw
    exact le_exp_of_log_max_le hw

/-- Clear denominators of a finite family `x : ι → F` simultaneously by a positive natural
number `n`. (`w893390`) -/
theorem exists_common_nat_denom_clearing {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ∈ s, ∃ y : 𝓞 F, (y : F) = n * x i) ∧
      Real.log n ≤ ∑ i ∈ s, finrank ℚ F * absoluteLogHeight (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, hy, hl⟩ := ih
    obtain ⟨k, hk, ⟨z, hz⟩, hlk, -⟩ := exists_pos_nat_denom_clearing (x i)
    refine ⟨k * n, Nat.mul_pos hk hn, fun l hl' ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl' with rfl | hl'
      · exact ⟨z * n, by push_cast; linear_combination (n : F) * hz⟩
      · obtain ⟨y, hy'⟩ := hy l hl'
        exact ⟨k * y, by push_cast; linear_combination (k : F) * hy'⟩
    · rw [Finset.sum_insert hi, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith

/-- `absoluteLogHeight (y + n) ≤ absoluteLogHeight y + n * Real.log 2`. (`w041655`) -/
theorem absoluteLogHeight_add_nat_le (y : F) (n : ℕ) :
    absoluteLogHeight (y + n) ≤ absoluteLogHeight y + n * Real.log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (absoluteLogHeight_arith_identities F (y + n)).1
    push_cast
    rw [← add_assoc]
    linarith

/-- `absoluteLogHeight (y - n) ≤ absoluteLogHeight y + n * Real.log 2`. (`w478525`) -/
theorem absoluteLogHeight_sub_nat_le (y : F) (n : ℕ) :
    absoluteLogHeight (y - n) ≤ absoluteLogHeight y + n * Real.log 2 := by
  have h1 := (absoluteLogHeight_arith_identities F (y - n)).2.2.2.2
  have h2 := absoluteLogHeight_add_nat_le (-y) n
  have h3 := (absoluteLogHeight_arith_identities F y).2.2.2.2
  rw [show -(y - n) = -y + n by ring] at h1
  linarith

/-- Height bound `absoluteLogHeight t ≤ logHouseInt c + Real.log 2` when `(y : F) = c * t` and
`∀ w, w t ≤ 2`. (`w382617`) -/
theorem absoluteLogHeight_le_of_infinitePlaces_le_two {c y : 𝓞 F} (hc : c ≠ 0) {t : F}
    (hy : (y : F) = c * t) (ht : ∀ w : InfinitePlace F, w t ≤ 2) :
    absoluteLogHeight t ≤ logHouseInt c + Real.log 2 := by
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have hF := finrank_mul_absoluteLogHeight_add_log_absNorm_span F y c hc
  rw [show (y : F) / c = t by rw [hy]; field_simp] at hF
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) ≤
      finrank ℚ F * Real.log 2 := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (max_le one_le_two (ht w))) (Nat.cast_nonneg _)
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hI := Real.log_natCast_nonneg (Ideal.absNorm (Ideal.span {y, c}))
  have hN := (logAbsNorm_bounds c hc).2
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ hd
  rw [mul_add]
  linarith

-- w912029
omit [NumberField F] in
private theorem C_pow_mul_shiftScaleBivariate_eq (p : BivariatePoly F) (m j : F) (c : ℕ) :
    MvPolynomial.C (m ^ c) * shiftScaleBivariate m j p = ∑ e ∈ p.support,
      MvPolynomial.C (p.coeff e * m ^ (e 0 + e 1 + c)) *
        ((MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) ^ e 0 *
          MvPolynomial.X 1 ^ e 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, shiftScaleBivariate_C, shiftScaleBivariate_X_zero,
    shiftScaleBivariate_X_one, mul_pow, pow_add]
  ring

omit [NumberField F] in
/-- Clearing denominators in `shiftScaleBivariate (m : F) (j : F) p` puts it in the range of
`MvPolynomial.map (algebraMap (𝓞 F) F)`. (`w136931`) -/
theorem C_pow_mul_shiftScaleBivariate_mem_range_map_int (p : BivariatePoly F) (m j c : ℕ)
    (hint : ∀ e ∈ p.support, ∃ y : 𝓞 F, (y : F) = p.coeff e * (m : F) ^ (e 0 + e 1 + c)) :
    MvPolynomial.C ((m : F) ^ c) * shiftScaleBivariate (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [C_pow_mul_shiftScaleBivariate_eq]
  refine Subring.sum_mem _ fun e he ↦ Subring.mul_mem _ ?_
    (Subring.mul_mem _ (Subring.pow_mem _ ?_ _) (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := hint e he
    exact ⟨MvPolynomial.C y, by rw [MvPolynomial.map_C, ← hy]⟩
  · exact ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, by simp⟩
  · exact ⟨MvPolynomial.X 1, by simp⟩

-- w842762
private theorem houseLength_C_pow_mul_shiftScaleBivariate_le (p : BivariatePoly F) (m j c : ℕ) :
    houseLength (MvPolynomial.C ((m : F) ^ c) * shiftScaleBivariate (m : F) (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [C_pow_mul_shiftScaleBivariate_eq]
  refine (houseLength_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  refine (houseLength_mul_le _ _).trans ?_
  rw [MvPolynomial.C_apply, houseLength_monomial]
  refine mul_le_mul_of_nonneg_left ((houseLength_mul_le _ _).trans ?_) (house_nonneg _)
  have h1 := (houseLength_pow_le _ (e 0)).trans (pow_le_pow_left₀ (houseLength_nonneg _)
    (house_norm_X_sub_nat_mul_X_le (F := F) j) _)
  have h2 : houseLength ((MvPolynomial.X 1 : BivariatePoly F) ^ e 1) ≤ 1 :=
    (houseLength_pow_le _ _).trans (by rw [bivariate_house_norm_X, one_pow])
  simpa using mul_le_mul h1 h2 (houseLength_nonneg _) (by positivity)

/-- Log-house bound on coefficients of `C (m ^ c) * shiftScaleBivariate m j p`. (`w407455`) -/
theorem logHouse_coeff_C_pow_mul_shiftScaleBivariate_le {p : BivariatePoly F} {n : ℕ}
    (hp : p.IsHomogeneous n) (m j c : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    (hpL : ∀ e, Real.log (max 1 (house (p.coeff e))) ≤ L)
    (hmL : Real.log m ≤ L) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1
        (house ((MvPolynomial.C ((m : F) ^ c) *
          shiftScaleBivariate (m : F) (j : F) p).coeff e'))) ≤
      n + (1 + n + c) * L + n * j := by
  have hmexp : (m : ℝ) ≤ Real.exp L := (Real.log_le_iff_le_exp (by exact_mod_cast hm)).1 hmL
  set B := (1 + n + c) * L + n * j
  have hterm : ∀ e ∈ p.support,
      house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤ Real.exp B := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    simp only [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Pi.one_apply,
      smul_eq_mul, mul_one, implies_true] at hw
    rw [hw]
    have h2 : house ((m : F) ^ (n + c)) ≤ Real.exp L ^ (n + c) := by
      rw [← Nat.cast_pow, house_natCast, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmexp _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ n :=
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (j : ℝ)]) _).trans
        (pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) (by omega))
    calc house (p.coeff e * (m : F) ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ (Real.exp L * Real.exp L ^ (n + c)) * Real.exp j ^ n :=
          mul_le_mul ((house_mul_le _ _).trans (mul_le_mul (le_exp_of_log_max_le (hpL e)) h2
            (house_nonneg _) (Real.exp_pos _).le)) h3 (by positivity) (by positivity)
      _ = Real.exp B := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hcard : (p.support.card : ℝ) ≤ Real.exp n :=
    (Nat.cast_le.2 (card_support_le_degree_add_one hp)).trans (by
      push_cast
      linarith [Real.add_one_le_exp (n : ℝ)])
  refine logHouse_le_of_le_exp (by positivity) ((house_coeff_le_houseLength _ _).trans
    ((houseLength_C_pow_mul_shiftScaleBivariate_le p m j c).trans ?_))
  calc ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ p.support.card * Real.exp B := by
        simpa using Finset.sum_le_sum hterm
    _ ≤ Real.exp n * Real.exp B := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (n + (1 + n + c) * L + n * j) := by rw [← Real.exp_add, add_assoc]

end DenominatorClearing

/-! ### Scaled Discriminants, Cauchy Root Bound, and Integral Remainders (`P.M24538`) -/

-- Project 11 · P.M24538 · lines 9–106
section ScaledSolutionsAndRemainders

/-- Discriminant nonvanishing scales from `(1, t)` to `(x, x * t)` for `x ≠ 0`. (`w943885`) -/
theorem eval_resultantNorm_derivative_scaled_ne_zero {K : Type} [Field K] {a N : ℕ}
    {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) {x t : K} (hx : x ≠ 0)
    (h₁ : MvPolynomial.eval ![1, t] (resultantNorm G (derivative G)) ≠ 0) :
    MvPolynomial.eval ![x, x * t] (resultantNorm G (derivative G)) ≠ 0 := by
  have h := eval_scaled_of_is_homogeneous (resultantNorm_derivative_isHomogeneous hG) x 1 t
  rw [mul_one] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ hx) h₁

/-- Lifting a root `(s, t)` of `G(1, t)(s) = 0` to `(s * x ^ a, x, x * t)`. (`w139687`) -/
theorem eval₂_scaled_eq_zero_of_eval₂_eq_zero {K : Type} [Field K] {a N : ℕ}
    {G : (BivariatePoly K)[X]} (hG : IsBivariateForm a N G) {s t : K} (x : K)
    (h : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    G.eval₂ (MvPolynomial.eval ![x, x * t]) (s * x ^ a) = 0 := by
  have h' := eval₂_scaled_of_isBivariateForm hG x 1 t s
  rwa [mul_one, h, mul_zero, mul_comm (x ^ a)] at h'

/-- Cauchy root bound: if `‖c i‖ ≤ μ ^ (N - i)` and `y ^ N + ∑ i < N, c i * y ^ i = 0`, then
`‖y‖ ≤ N * μ`. (`w521418`) -/
theorem norm_le_nat_mul_of_monic_poly_bound {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : 0 ≤ μ)
    (c : ℕ → ℂ) (y : ℂ) (hc : ∀ i < N, ‖c i‖ ≤ μ ^ (N - i))
    (hy : y ^ N + ∑ i ∈ Finset.range N, c i * y ^ i = 0) :
    ‖y‖ ≤ N * μ := by
  by_contra! hlt
  have hμle : μ ≤ N * μ := le_mul_of_one_le_left hμ (by exact_mod_cast hN)
  have hy0 : 0 < ‖y‖ := hμ.trans_lt (hμle.trans_lt hlt)
  have hsum : ‖y‖ ^ N ≤ N * (μ * ‖y‖ ^ (N - 1)) := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left hy, norm_neg]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ μ * ‖y‖ ^ (N - 1))
      fun i hi ↦ ?_).trans_eq (by simp)
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by simp at hi; omega⟩
    calc ‖c i * y ^ i‖ ≤ μ ^ (N - i) * ‖y‖ ^ i := by
          rw [norm_mul, norm_pow]; gcongr; exact hc i (Finset.mem_range.1 hi)
      _ = μ * μ ^ k * ‖y‖ ^ i := by rw [hk, pow_succ']
      _ ≤ μ * ‖y‖ ^ k * ‖y‖ ^ i := by gcongr; exact hμle.trans hlt.le
      _ = μ * ‖y‖ ^ (N - 1) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [← pow_sub_one_mul (by omega : N ≠ 0)] at hsum
  have hpos : 0 < ‖y‖ ^ (N - 1) := pow_pos hy0 _
  nlinarith

/-- Embedding-norm bound: `‖φ w‖ * |Algebra.norm ℤ x| ≤ house (w * x) * max 1 (house x) ^ (d - 1)`.
(`w102711`) -/
theorem norm_embedding_mul_abs_algebraNorm_le {F : Type} [Field F] [NumberField F] (w : F)
    (x : 𝓞 F) (φ : F →+* ℂ) :
    ‖φ w‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
      house (w * x) * max 1 (house (x : F)) ^ (finrank ℚ F - 1) := by
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  have hx := pow_le_pow_left₀ (house_nonneg (x : F)) (le_max_right 1 (house (x : F)))
    (finrank ℚ F - 1)
  calc ‖φ w‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)|
      ≤ ‖φ w‖ * (‖φ x‖ * house (x : F) ^ (finrank ℚ F - 1)) := by
        rw [hN]; gcongr; exact norm_norm_le_norm_mul_house_pow _ φ
    _ = ‖φ (w * x)‖ * house (x : F) ^ (finrank ℚ F - 1) := by rw [map_mul, norm_mul, mul_assoc]
    _ ≤ house (w * x) * max 1 (house (x : F)) ^ (finrank ℚ F - 1) :=
        mul_le_mul (norm_embedding_le_house _ φ) hx (pow_nonneg (house_nonneg _) _)
          (house_nonneg _)

/-- Euclidean-style remainder in `𝓞 F`: given `x ≠ 0` and `u`, there exists `q : 𝓞 F` with
`house (u - q * x) ≤ house x * (d * (√|discr F| * 2 ^ d + 2) ^ d)`. (`w471683`) -/
theorem exists_int_remainder_house_le {F : Type} [Field F] [NumberField F] (x u : 𝓞 F)
    (hx : x ≠ 0) :
    ∃ q : 𝓞 F, house ((u - q * x : 𝓞 F) : F) ≤
      house (x : F) *
        (finrank ℚ F * (Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) ^ finrank ℚ F) := by
  obtain ⟨θ, hθ, hθ_house⟩ := exists_primitive_integral_element_house_le F
  obtain ⟨pb, hpb⟩ := powerBasis_of_adjoin_eq_top (θ : F) hθ
  set M : ℝ := Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2
  have hM : 1 ≤ M := by
    have : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F := by positivity
    linarith
  set r := pb.basis.repr ((u : F) / x)
  set q : 𝓞 F := ∑ k, (⌊r k⌋ : 𝓞 F) * θ ^ (k : ℕ)
  refine ⟨q, ?_⟩
  have hsum : (u : F) / x = ∑ k, (r k : F) * (θ : F) ^ (k : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr ((u : F) / x)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerBasis.coe_basis, hpb, Algebra.smul_def]
    rfl
  have hq : (q : F) = ∑ k, ((⌊r k⌋ : ℤ) : F) * (θ : F) ^ (k : ℕ) := by
    push_cast [q]
    rfl
  have heq : ((u - q * x : 𝓞 F) : F) =
      x * ∑ k, ((Int.fract (r k) : ℚ) : F) * (θ : F) ^ (k : ℕ) := by
    have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
    have h : ((u - q * x : 𝓞 F) : F) = x * ((u : F) / x - q) := by
      push_cast
      field_simp
    rw [h, hsum, hq, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.fract]
    push_cast
    ring
  rw [heq]
  refine (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, map_sum]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ M ^ finrank ℚ F)
    fun k _ ↦ ?_).trans_eq (by simp [pb.finrank])
  rw [map_mul, map_pow, map_ratCast, norm_mul, norm_pow, Complex.norm_ratCast]
  have hf : |((Int.fract (r k) : ℚ) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast Int.fract_nonneg (r k))]
    exact_mod_cast (Int.fract_lt_one (r k)).le
  have hθφ : ‖φ θ‖ ≤ M := (norm_embedding_le_house _ φ).trans (by linarith)
  calc |((Int.fract (r k) : ℚ) : ℝ)| * ‖φ θ‖ ^ (k : ℕ) ≤ 1 * M ^ (k : ℕ) := by gcongr
    _ ≤ M ^ finrank ℚ F := by
        rw [one_mul]; exact pow_le_pow_right₀ hM (by rw [pb.finrank]; exact k.2.le)

end ScaledSolutionsAndRemainders

/-! ### Five-Variable House Bounds, Bézout Lifting, and Integral Solutions (`P.M90266`) -/

-- Project 11 · P.M90266 · lines 10–264
section FiveVarHouseAndLifting

-- w208603
private theorem house_le_of_embeddings' {F : Type} [Field F] [NumberField F] (x : F) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h

section

-- w929793
private theorem bivariate_support_card_le_deg_add_one {K : Type} [Field K]
    {c : MvPolynomial (Fin 2) K} {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  have hsum : ∀ m ∈ c.support, m 0 + m 1 = n := fun m hm => by
    have h := hc (MvPolynomial.mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at h
  simpa using Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 0)
    (t := Finset.range (n + 1)) (fun m hm => by grind)
    fun m₁ h₁ m₂ h₂ he => by
      ext i
      fin_cases i
      · exact he
      · have := hsum m₁ h₁
        have := hsum m₂ h₂
        simp only at he
        simp only [Fin.mk_one, Fin.isValue]
        omega

-- w853815
private theorem norm_eval_homogeneous_le {K : Type} [Field K] [NumberField K]
    {c : MvPolynomial (Fin 2) K} {n : ℕ} (hc : c.IsHomogeneous n) {B M : ℝ} (hB : 0 ≤ B)
    (hM : 1 ≤ M) (hcB : ∀ m, house (c.coeff m) ≤ B) (v : Fin 2 → K) (φ : K →+* ℂ)
    (hvM : ∀ i, ‖φ (v i)‖ ≤ M) :
    ‖φ (MvPolynomial.eval v c)‖ ≤ (n + 1) * B * M ^ n := by
  rw [MvPolynomial.eval_eq, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ c.support, ‖φ (c.coeff m * ∏ i ∈ m.support, v i ^ m i)‖ ≤ B * M ^ n := by
    intro m hm
    have hdeg : ∑ i ∈ m.support, m i = n := by
      have h := hc (MvPolynomial.mem_support_iff.mp hm)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
      simpa only [Finsupp.sum] using h
    rw [map_mul, norm_mul, map_prod, norm_prod, ← hdeg, ← Finset.prod_pow_eq_pow_sum]
    gcongr with i
    · exact (norm_embedding_le_house _ φ).trans (hcB m)
    · rw [map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hvM i) _
  calc ∑ m ∈ c.support, ‖φ (c.coeff m * ∏ i ∈ m.support, v i ^ m i)‖
      ≤ c.support.card * (B * M ^ n) := by
        simpa using Finset.sum_le_sum hterm
    _ ≤ (n + 1) * B * M ^ n := by
        rw [mul_assoc]
        gcongr
        exact_mod_cast bivariate_support_card_le_deg_add_one hc

-- w258455
private theorem house_coeff_rename_mul_X_pow_le {F : Type} [Field F] [NumberField F]
    {P : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ m, house ((P.coeff m : 𝓞 F) : F) ≤ B) (i : ℕ) (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.rename ![(0 : Fin 5), 2] P * MvPolynomial.X 1 ^ i).coeff μ : 𝓞 F) : F)
      ≤ B := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
  split_ifs
  · rw [mul_one]
    have hinj : Function.Injective ![(0 : Fin 5), 2] := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
    by_cases hex : ∃ u : Fin 2 →₀ ℕ, u.mapDomain ![(0 : Fin 5), 2] = μ - Finsupp.single 1 i
    · obtain ⟨u, hu⟩ := hex
      rw [← hu, MvPolynomial.coeff_rename_mapDomain _ hinj]
      exact hP u
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd ⟨u, hu⟩ hex]
      simp [house, hB]
  · simp [house, hB]

/-- Coefficient house bound for `evalFiveVarForm G` when `IsCommRingBivariateForm a N G`.
(`w216068`) -/
theorem house_coeff_evalFiveVarForm_le {F : Type} [Field F] [NumberField F] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsCommRingBivariateForm a N G) {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ B) (μ : Fin 5 →₀ ℕ) :
    house (((evalFiveVarForm G).coeff μ : 𝓞 F) : F) ≤ (N + 1) * B := by
  have hsum : evalFiveVarForm G = ∑ i ∈ Finset.range (N + 1),
      MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i) * MvPolynomial.X 1 ^ i := by
    rw [evalFiveVarForm, eval₂_eq_sum_range, hG.natDegree_eq]
    rfl
  rw [hsum, MvPolynomial.coeff_sum]
  have hterm : ∀ i ∈ Finset.range (N + 1), house (((MvPolynomial.rename ![(0 : Fin 5), 2]
      (G.coeff i) * MvPolynomial.X 1 ^ i).coeff μ : 𝓞 F) : F) ≤ B :=
    fun i _ => house_coeff_rename_mul_X_pow_le hB (hc i) i μ
  have := house_sum_le_card_mul _ _ hterm
  rw [Finset.card_range] at this
  exact_mod_cast this

end

section

variable {F : Type} [Field F] [NumberField F]

/-- `house v ≤ Real.exp (logHouseInt v)`. (`w763970`) -/
theorem house_coe_le_exp_logHouseInt (v : 𝓞 F) : house (v : F) ≤ Real.exp (logHouseInt v) := by
  rw [logHouseInt, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

/-- `logHouseInt v ≤ b` from `0 ≤ b` and `house v ≤ Real.exp b`. (`w212577`) -/
theorem logHouseInt_le_of_house_le_exp (v : 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : house (v : F) ≤ Real.exp b) :
    logHouseInt v ≤ b := by
  rw [logHouseInt, Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hb) h

-- w514059
private theorem finrank_mul_primitive_factor_le_exp {d : ℕ} {D Y : ℝ} (hD : 1 ≤ |D|)
    (hY : 1 + Real.log |D| ≤ Y) :
    (d : ℝ) * (Real.sqrt |D| * 2 ^ d + 2) ^ d ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by
  have hl : 0 ≤ Real.log |D| := Real.log_nonneg hD
  have hs : Real.sqrt |D| ≤ |D| := by
    nlinarith [Real.sq_sqrt (zero_le_one.trans hD), Real.sqrt_nonneg |D|]
  have h2d : (2 : ℝ) ^ d ≤ Real.exp d := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) d
  have hM : Real.sqrt |D| * 2 ^ d + 2 ≤ Real.exp (d + 2 + Real.log |D|) := by
    have h1 : Real.sqrt |D| * 2 ^ d ≤ Real.exp (Real.log |D| + d) := by
      rw [Real.exp_add, Real.exp_log (by linarith)]
      gcongr
    have h2 : (1 : ℝ) ≤ Real.exp (Real.log |D| + d) := Real.one_le_exp (by positivity)
    calc Real.sqrt |D| * 2 ^ d + 2 ≤ 3 * Real.exp (Real.log |D| + d) := by linarith
      _ ≤ Real.exp 2 * Real.exp (Real.log |D| + d) := by
          gcongr
          linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = Real.exp (d + 2 + Real.log |D|) := by rw [← Real.exp_add]; ring_nf
  calc (d : ℝ) * (Real.sqrt |D| * 2 ^ d + 2) ^ d
      ≤ Real.exp d * Real.exp (d + 2 + Real.log |D|) ^ d := by
        gcongr
        linarith [Real.add_one_le_exp (d : ℝ)]
    _ = Real.exp (d + d * (d + 2 + Real.log |D|)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by
        gcongr
        have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_le_mul_of_nonneg_left hY (sq_nonneg ((d : ℝ) + 2)),
          mul_nonneg hl (add_nonneg (mul_nonneg hd0 hd0) (by positivity : (0 : ℝ) ≤ 3 * d + 4))]

/-- Construct a bounded-house Bézout representation `u₁ * x + u₂ * z = m` for `m ∈ Ideal.span {z, x}`.
(`w837068`) -/
theorem exists_bounded_linear_combination_mem_span (x z m : 𝓞 F) (hx : x ≠ 0) {h Y : ℝ}
    (hh : 0 ≤ h) (hY : 1 + Real.log |(discr F : ℝ)| ≤ Y)
    (hxh : house (x : F) ≤ Real.exp (h + Y)) (hzh : house (z : F) ≤ Real.exp (h + 2 * Y))
    (hmh : house (m : F) ≤ Real.exp (finrank ℚ F * Y))
    (hN : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)|)
    (hm : m ∈ Ideal.span {z, x}) :
    ∃ u₁ u₂ : 𝓞 F, u₁ * x + u₂ * z = m ∧
      house (u₂ : F) ≤ Real.exp (h + (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * Y) ∧
      house (u₁ : F) ≤ Real.exp (h + (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * Y) := by
  set d := finrank ℚ F
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast finrank_pos (R := ℚ) (M := F)
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨v₂, v₁, hv⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨q, hq⟩ := exists_int_remainder_house_le x v₂ hx
  set u₂ := v₂ - q * x
  have hu₂ : house (u₂ : F) ≤ Real.exp (h + ((d + 2) ^ 2 + 1) * Y) := by
    calc house (u₂ : F) ≤ house (x : F) * (d * (Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2) ^ d) := hq
      _ ≤ Real.exp (h + Y) * Real.exp ((d + 2) ^ 2 * Y) := by
          gcongr
          exact finrank_mul_primitive_factor_le_exp hD hY
      _ = Real.exp (h + ((d + 2) ^ 2 + 1) * Y) := by rw [← Real.exp_add]; ring_nf
  refine ⟨v₁ + q * z, u₂, by rw [← hv]; ring, hu₂, ?_⟩
  set u₁ := v₁ + q * z
  have hrel : (u₁ : F) * x = m - u₂ * z := by
    rw [← hv]
    push_cast [u₁, u₂]
    ring
  set A : ℝ := 2 * h + ((d + 2) ^ 2 + 3) * Y
  have hux : house ((u₁ : F) * x) ≤ 2 * Real.exp A := by
    have h2 : house (m : F) ≤ Real.exp A :=
      hmh.trans (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (d : ℝ)]))
    have h3 : house (u₂ : F) * house (z : F) ≤ Real.exp A := by
      calc house (u₂ : F) * house (z : F)
          ≤ Real.exp (h + ((d + 2) ^ 2 + 1) * Y) * Real.exp (h + 2 * Y) :=
            mul_le_mul hu₂ hzh (house_nonneg _) (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; congr 1; simp only [A]; ring
    rw [hrel]
    linarith [house_sub_le (m : F) (u₂ * z), house_mul_le (u₂ : F) z]
  have hxpow : max 1 (house (x : F)) ^ (finrank ℚ F - 1) ≤ Real.exp ((d - 1) * (h + Y)) := by
    calc max 1 (house (x : F)) ^ (finrank ℚ F - 1) ≤ Real.exp (h + Y) ^ (finrank ℚ F - 1) := by
          gcongr
          exact max_le (Real.one_le_exp (by linarith)) hxh
      _ = Real.exp ((d - 1) * (h + Y)) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub finrank_pos, Nat.cast_one]
  refine house_le_of_embeddings' _ (Real.exp_pos _).le fun φ => ?_
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (d * h - d))
  calc ‖φ (u₁ : F)‖ * Real.exp (d * h - d) ≤ ‖φ (u₁ : F)‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
        gcongr
    _ ≤ house ((u₁ : F) * x) * max 1 (house (x : F)) ^ (finrank ℚ F - 1) :=
        norm_embedding_mul_abs_algebraNorm_le (u₁ : F) x φ
    _ ≤ Real.exp 1 * Real.exp A * Real.exp ((d - 1) * (h + Y)) := by
        refine mul_le_mul (hux.trans ?_) hxpow (pow_nonneg (le_max_of_le_left zero_le_one) _)
          (by positivity)
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
    _ = Real.exp (1 + A + (d - 1) * (h + Y)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (h + ((d + 2) ^ 2 + 2 * d + 4) * Y + (d * h - d)) := by
        rw [Real.exp_le_exp]
        simp only [A]
        nlinarith [mul_le_mul_of_nonneg_left hY1 (by linarith : (0 : ℝ) ≤ d + 2)]
    _ = _ := by rw [Real.exp_add]

end

section

-- w368657
private theorem algebraMap_eval_bivariate_int {F : Type} [Field F] [NumberField F] (x z : 𝓞 F) :
    (algebraMap (𝓞 F) F).comp (MvPolynomial.eval ![x, z]) =
      (MvPolynomial.eval ![(x : F), (z : F)]).comp (MvPolynomial.map (algebraMap (𝓞 F) F)) :=
  MvPolynomial.ringHom_ext (fun r => by simp) fun i => by fin_cases i <;> simp

/-- Lift a root `(s, t)` of `integralFormToField G₀` to an integral root `y : 𝓞 F` of
`G₀.eval₂ (MvPolynomial.eval ![x, z]) y = 0` with explicit house bound. (`w662913`) -/
theorem exists_integral_solution_house_le {F : Type} [Field F] [NumberField F] {a N : ℕ}
    {G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsCommRingBivariateForm a N G₀) (hN : 1 ≤ N)
    {Λ : ℝ} (hc : ∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    {s t : F} (hst : (integralFormToField G₀).eval₂ (MvPolynomial.eval ![1, t]) s = 0)
    (x z : 𝓞 F) (hzx : (z : F) = t * x) {M : ℝ} (hM : 1 ≤ M)
    (hxM : house (x : F) ≤ M) (hzM : house (z : F) ≤ M) :
    ∃ y : 𝓞 F, (y : F) = s * (x : F) ^ a ∧ G₀.eval₂ (MvPolynomial.eval ![x, z]) y = 0 ∧
      house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * M ^ a) := by
  have hF := isBivariateForm_integralFormToField hG
  have hscaled := eval₂_scaled_eq_zero_of_eval₂_eq_zero hF (x : F) hst
  rw [show (![(x : F), (x : F) * t] : Fin 2 → F) = ![(x : F), (z : F)] by rw [hzx, mul_comm]]
    at hscaled
  have hcomm := algebraMap_eval_bivariate_int x z
  have hint : IsIntegral (𝓞 F) (s * (x : F) ^ a) := by
    refine ⟨G₀.map (MvPolynomial.eval ![x, z]), hG.monic.map _, ?_⟩
    rwa [eval₂_map, hcomm, ← eval₂_map]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨y, hy, IsFractionRing.injective (𝓞 F) F ?_, ?_⟩
  · rwa [map_zero, Polynomial.hom_eval₂, hcomm, ← eval₂_map, hy]
  have hΛ : ∀ i m, house (((integralFormToField G₀).coeff i).coeff m) ≤ Real.exp Λ := fun i m => by
    rw [integralFormToField, coeff_map, MvPolynomial.coeff_map]
    exact le_exp_of_log_max_le (hc i m)
  have hxzM : ∀ φ : F →+* ℂ, ∀ j, ‖φ ((![(x : F), (z : F)] : Fin 2 → F) j)‖ ≤ M := fun φ j => by
    fin_cases j
    · exact (norm_embedding_le_house _ φ).trans hxM
    · exact (norm_embedding_le_house _ φ).trans hzM
  have he : 1 ≤ (a * N + 1) * Real.exp Λ := by
    have := Real.one_le_exp ((Real.log_nonneg (le_max_left 1 _)).trans (hc 0 0))
    nlinarith [(by positivity : (0 : ℝ) ≤ a * N)]
  refine house_le_of_embeddings' _ (by positivity) fun φ => ?_
  rw [show ((y : 𝓞 F) : F) = s * (x : F) ^ a from hy, map_mul, map_pow]
  rw [eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ, hF.monic.coeff_natDegree.symm.trans
    (congrArg _ hF.deg) |>.symm, map_one, one_mul] at hscaled
  have hφ := congrArg φ hscaled
  simp only [map_add, map_sum, map_zero, map_mul, map_pow] at hφ
  refine norm_le_nat_mul_of_monic_poly_bound hN (by positivity)
    (fun i => φ (MvPolynomial.eval ![(x : F), (z : F)] ((integralFormToField G₀).coeff i))) _
    (fun i hi => ?_) (by rw [add_comm]; exact hφ)
  refine (norm_eval_homogeneous_le (hF.hom i hi.le) (Real.exp_pos Λ).le hM (hΛ i) _ φ
    (hxzM φ)).trans ?_
  obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
  have h1 : ((a * (N - i) : ℕ) : ℝ) + 1 ≤ a * N + 1 := by
    gcongr
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc (((a * (N - i) : ℕ) : ℝ) + 1) * Real.exp Λ * M ^ (a * (N - i))
      ≤ (a * N + 1) * Real.exp Λ * M ^ (a * (N - i)) := by gcongr
    _ ≤ ((a * N + 1) * Real.exp Λ) ^ (N - i) * (M ^ a) ^ (N - i) := by
        rw [← pow_mul]
        gcongr
        rw [hk]
        exact le_self_pow₀ he k.succ_ne_zero
    _ = ((a * N + 1) * Real.exp Λ * M ^ a) ^ (N - i) := by rw [← mul_pow]

end

end FiveVarHouseAndLifting

/-! ### Five-Variable Integral Witnesses Under `∀ w, w t' ≤ 2` (`P.M22479`) -/

-- Project 11 · P.M22479 · lines 13–210
section FiveVarWitness

/-- Constant `100 * (a * N + d + 2) ^ 3` controlling the integral-clearing height loss. (`w322994`) -/
def integralClearingConst (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

-- w949185
private theorem integralClearingConst_bounds (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ integralClearingConst a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ integralClearingConst a N d ∧
    (d : ℝ) + 2 ≤ integralClearingConst a N d ∧ (N : ℝ) + 1 ≤ integralClearingConst a N d ∧
    (2 : ℝ) ≤ integralClearingConst a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have hd2 : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have hN1 : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (integralClearingConst a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [integralClearingConst]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at hd2 hN1 ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

-- w585938
private theorem le_one_mul_add_const_mul {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K)
    (hv : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

-- w836642
private theorem clearing_y_exponent_le {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y)
    (hΛ : Λ ≤ Y) (hN : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have haY : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

-- w422850
private theorem totalDegree_bezout_rel_le {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

-- w707045
private theorem house_coeff_bezout_rel_le {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have hXX : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (house_sub_le _ _).trans ?_
  linarith [house_sub_le (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    hXX 3 0, hXX 4 2]

/-- Existence of a bounded five-variable integral witness `(m0, z)` for a solution `(s', t')`
satisfying `∀ w, w t' ≤ 2` and nonvanishing discriminant at `(1, t')`. (`w643708`) -/
theorem exists_integral_fiveVar_witness_of_infinitePlaces_le_two :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      IsCommRingBivariateForm a N G₀ →
      (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1]
        (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
      MvPolynomial.eval ![1, t']
        (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 →
      (integralFormToField G₀).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (fiveVarRelation G₀ m0 i).totalDegree ≤ wittPrimeCutoff a N d ∧
          (∀ m, Real.log (max 1 (house (((fiveVarRelation G₀ m0 i).coeff m : 𝓞 F) : F))) ≤
            integralClearingConst a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (fiveVarRelation G₀ m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          integralClearingConst a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          fiveVarWeight a l *
            (absoluteLogHeight t' + integralClearingConst a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (absoluteLogHeight t' - integralClearingConst a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          integerLogHeight (Algebra.norm ℤ (z 0)) ∧
        integerLogHeight (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (absoluteLogHeight t' + integralClearingConst a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 := by
  intro a N d F _ _ hd G₀ s' t' Λ hΛ ha hN hG hc _ h₁ hst ht
  subst hd
  have hd0 : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hDY : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hΛY : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hdiscrY : discrLogParam F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold discrLogParam; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at hDY hΛY hdiscrY ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := integralClearingConst_bounds a N (finrank ℚ F) ha
  generalize (integralClearingConst a N (finrank ℚ F) : ℝ) = K at hK1 hK2 hK3 hK4 hK5 ⊢
  have h2Y : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right hK5 (by linarith)
  have hd2Y : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right hK3 (by linarith)
  have hh : 0 ≤ absoluteLogHeight t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, hcx, hcz, -, hxN, hm⟩ :=
    exists_coprime_int_rep_of_infinitePlaces_le_exp t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize absoluteLogHeight t' = h at hh hcx hcz hxN ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (house_coe_le_exp_logHouseInt x).trans (Real.exp_le_exp.2 (by linarith))
  have hzh : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (house_coe_le_exp_logHouseInt z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have hmh : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left hdiscrY hd0))
  have hN1 := one_le_abs_algebraNorm hx
  have hNexp : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ hxN)
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hd0]
  obtain ⟨u₁, u₂, hrel, hu₂, hu₁⟩ :=
    exists_bounded_linear_combination_mem_span x z _ hx hh hDY hxh hzh hmh hNexp
      (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := exists_integral_solution_house_le hG (by omega) hc hst x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) hzh
  have haN : a * N ≤ wittPrimeCutoff a N (finrank ℚ F) := by
    have : a * N ≤ wittTotalWeightBound a N := by
      unfold wittTotalWeightBound
      nlinarith [Nat.zero_le (wittWeightedThreshold a N), Nat.le_mul_of_pos_right (a * N)
        (by positivity : 0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hcut2 : 2 ≤ wittPrimeCutoff a N (finrank ℚ F) := le_trans (by nlinarith) haN
  have hlogabs : integerLogHeight (Algebra.norm ℤ x) = logAbsNorm x := by
    rw [integerLogHeight, logAbsNorm, max_eq_right hN1]
  have hGexp : ∀ i m, house (((G₀.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, u₂], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(totalDegree_evalFiveVarForm_le ha hG).trans haN,
        fun m => ?_, by simpa [fiveVarRelation, eval_evalFiveVarForm]⟩
      have hb : house (((evalFiveVarForm G₀).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (house_coeff_evalFiveVarForm_le hG (Real.exp_pos Λ).le hGexp m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (logHouseInt_le_of_house_le_exp _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right hK4 (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(totalDegree_bezout_rel_le _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((fiveVarRelation G₀ (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (house_coeff_bezout_rel_le _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (logHouseInt_le_of_house_le_exp _ (by positivity) hb).trans ?_
        linarith
      · simp [fiveVarRelation]
        linear_combination -hrel
  · refine (logHouseInt_le_of_house_le_exp _ (by positivity) hmh).trans ?_
    linarith
  · fin_cases l
    · change logHouseInt x ≤ 1 * _
      linarith
    · change logHouseInt y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (logHouseInt_le_of_house_le_exp _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact clearing_y_exponent_le ha' hY hΛY (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) hK1
    · change logHouseInt z ≤ 1 * _
      linarith
    · exact le_one_mul_add_const_mul (by linarith) hK2 (logHouseInt_le_of_house_le_exp _ (by positivity) hu₁)
    · exact le_one_mul_add_const_mul (by linarith) (by linarith)
        (logHouseInt_le_of_house_le_exp _ (by positivity) hu₂)
  · change _ ≤ integerLogHeight (Algebra.norm ℤ x)
    rw [hlogabs]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hd0) hxN
  · change integerLogHeight (Algebra.norm ℤ x) ≤ _
    rw [hlogabs]
    exact (logAbsNorm_bounds x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) hd0)
  · simpa [hzx, mul_comm] using eval_resultantNorm_derivative_scaled_ne_zero
      (isBivariateForm_integralFormToField hG) (by exact_mod_cast hx) h₁

end FiveVarWitness

end MordellPlaneCurvesReading.Arith
