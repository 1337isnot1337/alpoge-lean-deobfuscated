import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import EffectiveRoth.WittSetup
import RationalAbc.Certificates.Construction
import RationalAbc.Weights.DegreeBound

/-!
# Linear form embeddings in two Witt variables

Reading edition of project 11:
- `P.M75506` (lines 11–28): constant binary depth, linear Witt forms `α U + β V`, and
  approximation ideals
- `P.M49390` (lines 10–25): exact-weight index sets, first-slot strict-weight subsets, and the
  injective coordinate-change criterion
- `P.M06143` (lines 9–199) and `Q.M97701` (lines 27–65): invertible `2×2` Witt matrix
  substitutions preserving exact weights and sending the first-variable approximation ideal to
  the linear-form approximation ideal
-/

open MvPolynomial
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M49390 · lines 10–14
/-- Indicator weight selecting the first Witt slot (`0` has weight `1`, `1` has weight `0`). -/
def firstSlotIndicator : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

/-- Multi-indices of two-variable Witt polynomials of exact normalized weight `e`. -/
def exactWeightIndices (p n : ℕ) (e : ℝ) : Set (WittMultiIndex (constantDepth 2 n)) :=
  {a | indexWeight p 1 a = e}

/-- Multi-indices of exact normalized weight `e` whose first-slot weight is strictly less than `ν`. -/
def exactWeightFirstSlotLt (p n : ℕ) (e ν : ℝ) : Set (WittMultiIndex (constantDepth 2 n)) :=
  {a | indexWeight p 1 a = e ∧ indexWeight p firstSlotIndicator a < ν}

-- Project 11 · P.M49390 · lines 16–25
/-- Existence of an injective algebra endomorphism preserving exact weights and transporting
the approximation ideal of `X_0` into that of `α U + β V`. -/
def InjectiveCoordinateChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (PrimeFieldClosure p)),
    (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →ₐ[PrimeFieldClosure p]
        WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n),
      Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)),
        Q ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 γ →
        σ Q ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 γ) ∧
      ∀ (t : ℝ) (Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)),
        Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
          (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 0) t →
        σ Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
          (linearWittForm p n α β) t

section Grading

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

-- Project 11 · P.M06143 · lines 12–60
omit [Fact p.Prime] in
/-- Integer weight `(p : ℤ) ^ j` assigned to a level-`j` Witt coordinate. -/
def wittLevelWeight (v : WittCoordIdx (constantDepth 2 n)) : ℤ := (p : ℤ) ^ v.1.2

/-- Grading filtration by `wittLevelWeight` on two-variable Witt coordinate polynomials. -/
def weightedHomogeneousFiltration :
    Filtration (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) where
  F N := (weightedHomogeneousSubmodule (PrimeFieldClosure p) (wittLevelWeight p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (wittLevelWeight p n)
      (1 : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
    IsWeightedHomogeneous.mul ha hb

theorem mem_weightedHomogeneousFiltration_iff
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)} {N : ℤ} :
    P ∈ (weightedHomogeneousFiltration p n).F N ↔
      IsWeightedHomogeneous (wittLevelWeight p n) P N :=
  Iff.rfl

omit [Fact p.Prime] in
theorem indexWeight_one_eq_scaled_weight (a : WittMultiIndex (constantDepth 2 n)) :
    indexWeight p 1 a = (Finsupp.weight (wittLevelWeight p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, wittLevelWeight, Pi.one_apply, one_mul, nsmul_eq_mul,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, constantDepth]
  ring

theorem mem_exactWeight_of_mem_weightedHomogeneousFiltration
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)} {N : ℤ}
    (hP : P ∈ (weightedHomogeneousFiltration p n).F N) :
    P ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (PrimeFieldClosure p) {a | indexWeight p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show indexWeight p 1 a = _
  rw [indexWeight_one_eq_scaled_weight, (mem_weightedHomogeneousFiltration_iff p n).1 hP (mem_support_iff.1 ha)]

theorem algebraMap_mem_weightedHomogeneousFiltration_zero (c : PrimeFieldClosure p) :
    algebraMap (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) c ∈
      (weightedHomogeneousFiltration p n).F 0 := by
  rw [mem_weightedHomogeneousFiltration_iff, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem wittVariables_degreeBound (l : Fin 2) (m : ℕ) :
    DegreeBound (weightedHomogeneousFiltration p n) 1 m
      (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [wittVariables, WittVector.coeff_mk]; exact dite_eq_left h
    rw [e, one_mul]
    exact (mem_weightedHomogeneousFiltration_iff p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) l).coeff j = 0 := by
      simp only [wittVariables, WittVector.coeff_mk]; exact dite_eq_right h
    rw [e]; exact zero_mem _

end Grading

section FrameHelpers

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

-- Project 11 · Q.M97701 · lines 24–65
private theorem map_mapCoefficients (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (mapCoefficients p k S c) = mapCoefficients p k S' c := by
  ext j; simp [mapCoefficients]

private theorem map_applyFrame (φ : S →ₐ[k] S') (B : Matrix (Fin m) (Fin m) (WittVector p k))
    (z : Fin m → WittVector p S) (i : Fin m) :
    WittVector.map (φ : S →+* S') (applyFrame B z i) =
      applyFrame B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [applyFrame, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
    map_mapCoefficients]

private theorem applyFrame_comp (B' B : Matrix (Fin m) (Fin m) (WittVector p k))
    (z : Fin m → WittVector p S) :
    applyFrame B' (applyFrame B z) = applyFrame (B' * B) z := by
  simp only [applyFrame, Matrix.mulVec_mulVec, Matrix.map_mul]

private theorem applyFrame_one (z : Fin m → WittVector p S) :
    applyFrame (1 : Matrix (Fin m) (Fin m) (WittVector p k)) z = z := by
  simp [applyFrame]

private theorem truncate_applyFrame_congr {d : ℕ} (B : Matrix (Fin m) (Fin m) (WittVector p k))
    {z z' : Fin m → WittVector p S}
    (h : ∀ i, WittVector.truncate d (z i) = WittVector.truncate d (z' i)) (i : Fin m) :
    WittVector.truncate d (applyFrame B z i) = WittVector.truncate d (applyFrame B z' i) := by
  simp only [applyFrame, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end FrameHelpers

section Substitution

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

-- Project 11 · P.M06143 · lines 67–181
/-- Algebra endomorphism induced by applying a `2×2` Witt matrix `B` to the two variable vectors. -/
def matrixPullback (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p))) :
    WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →ₐ[PrimeFieldClosure p]
      WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) :=
  aeval fun v =>
    (applyFrame B (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) v.1.1).coeff v.1.2

variable {p n}

theorem matrixPullback_X (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p)))
    (v : WittCoordIdx (constantDepth 2 n)) :
    matrixPullback p n B (X v) =
      (applyFrame B (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) v.1.1).coeff v.1.2 := by
  rw [matrixPullback, aeval_X]

theorem wittVariables_coeff_of_lt (l : Fin 2) {j : ℕ} (h : j < n) :
    (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [wittVariables, WittVector.coeff_mk]; exact dite_eq_left h

theorem matrixPullback_comp (B C : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p))) :
    (matrixPullback p n B).comp (matrixPullback p n C) = matrixPullback p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, matrixPullback_X, matrixPullback_X, ← applyFrame_comp]
  have hCoeff : matrixPullback p n B
      ((applyFrame C (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) v.1.1).coeff v.1.2) =
      (WittVector.map
        (matrixPullback p n B :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
            WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
        (applyFrame C (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [hCoeff, map_applyFrame]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
        (matrixPullback p n B :
          WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n) →+*
            WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n))
        (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) i)) =
      WittVector.truncate n
        (applyFrame B (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      wittVariables_coeff_of_lt i j.2]
    exact matrixPullback_X B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
    (truncate_applyFrame_congr C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem matrixPullback_one :
    matrixPullback p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p))) =
      AlgHom.id (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [matrixPullback_X, applyFrame_one, AlgHom.id_apply, wittVariables_coeff_of_lt v.1.1 v.2]
  rfl

theorem matrixPullback_injective_of_isUnit_det
    {B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p))} (hB : IsUnit B.det) :
    Function.Injective (matrixPullback p n B) := by
  have h : (matrixPullback p n B⁻¹).comp (matrixPullback p n B) =
      AlgHom.id (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)) := by
    rw [matrixPullback_comp, Matrix.mul_nonsing_inv _ hB, matrixPullback_one]
  exact Function.LeftInverse.injective (g := matrixPullback p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem applyFrame_coeff_mem_filtration
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p)))
    (v : WittCoordIdx (constantDepth 2 n)) :
    (applyFrame B (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) v.1.1).coeff v.1.2 ∈
      (weightedHomogeneousFiltration p n).F (wittLevelWeight p n v) := by
  have h := DegreeBound.applyFrame (algebraMap_mem_weightedHomogeneousFiltration_zero p n) B
    (fun i => wittVariables_degreeBound p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem isWeightedHomogeneous_matrixPullback_monomial
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p)))
    (a : WittMultiIndex (constantDepth 2 n)) (c : PrimeFieldClosure p) :
    IsWeightedHomogeneous (wittLevelWeight p n) (matrixPullback p n B (monomial a c))
      (Finsupp.weight (wittLevelWeight p n) a) := by
  have hProd := IsWeightedHomogeneous.prod a.support
    (fun v => (applyFrame B (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • wittLevelWeight p n v)
    fun v _ => ((mem_weightedHomogeneousFiltration_iff p n).1
      (applyFrame_coeff_mem_filtration B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (wittLevelWeight p n) c).mul hProd
  rw [zero_add] at h
  rw [matrixPullback, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem matrixPullback_mem_exactWeight
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p))) {γ : ℝ}
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)}
    (hQ : Q ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 γ) :
    matrixPullback p n B Q ∈ exactWeight p (constantDepth 2 n) (PrimeFieldClosure p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hWeight : indexWeight p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := mem_exactWeight_of_mem_weightedHomogeneousFiltration p n
    ((mem_weightedHomogeneousFiltration_iff p n).2
      (isWeightedHomogeneous_matrixPullback_monomial B a (Q.coeff a)))
  rwa [← indexWeight_one_eq_scaled_weight, hWeight] at h

theorem matrixPullback_comp_evalWitt_first
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p))) :
    (matrixPullback p n B).comp
        (evalWitt (PrimeFieldClosure p) (fun _ : Unit => n)
          (fun _ => wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 0)) =
      evalWitt (PrimeFieldClosure p) (fun _ : Unit => n)
        (fun _ => applyFrame B (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, evalWitt, aeval_X]
  rw [wittVariables_coeff_of_lt 0 w.2]
  exact matrixPullback_X B _

theorem applyFrame_zero_eq_linearWittForm
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p))) :
    applyFrame B (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p)) 0 =
      linearWittForm p n (B 0 0) (B 0 1) := by
  simp only [applyFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    mapCoefficients, linearWittForm]

theorem matrixPullback_mem_approximationIdeal
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p))) {t : ℝ}
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) (constantDepth 2 n)}
    (hQ : Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
      (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 0) t) :
    matrixPullback p n B Q ∈ approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
      (linearWittForm p n (B 0 0) (B 0 1)) t := by
  have hle : approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
        (wittVariables p (constantDepth 2 n) (PrimeFieldClosure p) 0) t ≤
      (approximationIdeal p (PrimeFieldClosure p) (constantDepth 2 n) n
        (linearWittForm p n (B 0 0) (B 0 1)) t).comap (matrixPullback p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (matrixPullback_comp_evalWitt_first (n := n) B) P
    rw [AlgHom.comp_apply, applyFrame_zero_eq_linearWittForm] at e
    simpa using e.symm
  exact hle hQ

end Substitution

-- Project 11 · P.M06143 · lines 185–198
/-- Any primitive linear Witt form `α U + β V` admits an injective weight-preserving coordinate
change sending the first-variable approximation ideal into its approximation ideal. -/
theorem exists_injective_coordinate_change : InjectiveCoordinateChange := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeFieldClosure p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨matrixPullback p n B, matrixPullback_injective_of_isUnit_det hB,
    fun γ Q hQ => matrixPullback_mem_exactWeight B hQ,
    fun t Q hQ => matrixPullback_mem_approximationIdeal B hQ⟩

end EffectiveRothReading
