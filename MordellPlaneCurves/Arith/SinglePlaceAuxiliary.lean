import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Arith.CharPApproximation
import MordellPlaneCurves.Arith.DepthTwoCalculus
import MordellPlaneCurves.Arith.RemainderDimension
import MordellPlaneCurves.Arith.WeightedHomogeneous
import MordellPlaneCurves.Arith.WeightedRemainder
import MordellPlaneCurves.Arith.WittEmbeddingBridge

/-!
# Five-Variable Null-Filtration Membership and Single-Place Witt Auxiliary Existence

Reading edition of project 11 `P.M10611` Layer 4 characteristic-`p` auxiliary witness modules:
- `P.M29601` (lines 1–231): homogeneous binary division lifted to five-variable depth-two Witt
  coordinate polynomials, proving membership in
  `(Submodule.span K {liftForm p depthTwo K (MvPolynomial.X 0) ^ (n + 1)} ⊔ relationSpace p K 2 k r) * weightAtMost p depthTwo K 1 k`
  (`mem_span_liftForm_sup_relationSpace_mul_weightAtMost` / `w253607`).
- `P.M67642` (lines 1–164): depth-two Taylor-lift auxiliary construction in `DepthTwoPoly K`
  (`exists_depthTwo_wittLift_aux_poly` / `w989474`).
- `P.M65318` (lines 1–110): proof of `SinglePlaceWittAuxiliaryProp` from
  `DepthTwoNonvanishingProp` (`singlePlaceWittAuxiliary_of_depthTwoNonvanishing` / `w400933`).

Original `w*` identifiers are noted on every declaration so downstream `P.M10611` modules such as
`P.M81657` can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates (PrimeFieldClosure liftForm)
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint (relationSpace)

/-! ### Five-Variable Null-Filtration Membership (`P.M29601`) -/

section FiveVarNullFiltration

section Degrees

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M29601 · lines 11–46

-- w282860
omit [Fact p.Prime] in
private theorem weightAtMost_mono' {ω : ι → ℝ} {x y : ℝ} {Q : WittCoordinatePolynomial K dep}
    (h : Q ∈ weightAtMost p dep K ω x) (hxy : x ≤ y) : Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hxy

-- w879107
omit [Fact p.Prime] in
private theorem C_mem_weightAtMost_zero (ω : ι → ℝ) (c : K) :
    (C c : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, indexWeight]
  · exact absurd rfl ha

-- w539713
private theorem pow_mem_weightAtMost' {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K ω γ) (k : ℕ) :
    Q ^ k ∈ weightAtMost p dep K ω ((k : ℕ) * γ) := by
  induction k with
  | zero => simpa using C_mem_weightAtMost_zero (p := p) (K := K) (dep := dep) ω 1
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtMost ih hQ

-- w192249
omit [Fact p.Prime] in
private theorem X_pow_mem_exactWeight (v : WittCoordIdx dep) (e : ℕ) :
    (X v ^ e : WittCoordinatePolynomial K dep) ∈ exactWeight p dep K 1 (e * coordWeight p v) := by
  refine mem_exactWeight_iff.2 fun a ha => ?_
  rw [MvPolynomial.X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

-- w206469
private theorem aeval_mem_weightAtMost_of_isHomogeneous {σ : Type}
    (f : σ → WittCoordinatePolynomial K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ weightAtMost p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    MvPolynomial.aeval f F ∈ weightAtMost p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (MvPolynomial.mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using C_mem_weightAtMost_zero (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (pow_mem_weightAtMost' (hf i) _) ih

end Degrees

section DivisionLift

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M29601 · lines 53–170

-- w444795
private theorem X_levelZero_mem_weightAtMost (l : Fin 5) :
    (X (fiveVarDepthTwoIdx l 0) : WittCoordinatePolynomial K depthTwo) ∈
      weightAtMost p depthTwo K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := X_pow_mem_exactWeight (p := p) (K := K) (fiveVarDepthTwoIdx l 0) 1
  refine mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [coordWeight, fiveVarDepthTwoIdx, depthTwo, Fin.val_zero, zero_add, pow_one]
  field_simp

-- w955528
private theorem mul_one_div_prime (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

-- w805154
omit [Fact p.Prime] in
private theorem liftForm_X_zero_eq_X_pow :
    liftForm p depthTwo K (X 0) = X (fiveVarDepthTwoIdx 0 0) ^ p := by
  simp [liftForm, wittVariables, fiveVarDepthTwoIdx, WittVector.coeff_mk]

-- w921894
private theorem wittRelation_coeffs_mem_relationSpace
    (r : Fin 2 → WittVector p (WittCoordinatePolynomial K depthTwo)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ relationSpace p K 2 k r ∧
      (r q).coeff 1 ∈ relationSpace p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : WittCoordIdx (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * coordWeight p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ relationSpace p K 2 k r := by
    intro v e he
    have h := X_pow_mem_exactWeight (p := p) (K := K) v e
    rw [he] at h
    rw [relationSpace, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_weightAtLeast_iff.2 fun a ha =>
        (mem_exactWeight_iff.1 h a ha).ge,
      mem_weightAtMost_iff.2 fun a ha =>
        (mem_exactWeight_iff.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [evalWitt]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [coordWeight, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [coordWeight, hp0])

-- w567383
private theorem X_zero_mul_X_two_pow_decomp {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (hΔ01 : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : WittCoordinatePolynomial K depthTwo,
      X (fiveVarDepthTwoIdx 0 0) ^ i * X (fiveVarDepthTwoIdx 2 0) ^ j =
        a * MvPolynomial.aeval ![X (fiveVarDepthTwoIdx 0 0), X (fiveVarDepthTwoIdx 2 0)] Δ ^ (p * T) +
          b * liftForm p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p depthTwo K 1 ((n + 1 : ℕ) : ℝ) ∧
      b ∈ weightAtMost p depthTwo K 1 ((T * δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_homogeneous_pow_decomposition (T := p * T)
    (n := p * (n + 1) - 1) hΔ hΔ01 ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (fiveVarDepthTwoIdx 0 0), X (fiveVarDepthTwoIdx 2 0)] :
      Fin 2 → WittCoordinatePolynomial K depthTwo) l ∈
      weightAtMost p depthTwo K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact X_levelZero_mem_weightAtMost _
  refine ⟨MvPolynomial.aeval ![X (fiveVarDepthTwoIdx 0 0), X (fiveVarDepthTwoIdx 2 0)] A,
    MvPolynomial.aeval ![X (fiveVarDepthTwoIdx 0 0), X (fiveVarDepthTwoIdx 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (MvPolynomial.aeval ![X (fiveVarDepthTwoIdx 0 0), X (fiveVarDepthTwoIdx 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] WittCoordinatePolynomial K depthTwo) hAB
    simp only [map_mul, map_pow, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, liftForm_X_zero_eq_X_pow, ← pow_mul]
  · exact mul_one_div_prime (p := p) (n + 1) ▸ aeval_mem_weightAtMost_of_isHomogeneous _ hf hA
  · exact mul_one_div_prime (p := p) (T * δ) ▸ aeval_mem_weightAtMost_of_isHomogeneous _ hf hB

-- w686830
private theorem linear_pair_pow_decomp {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (hΔ01 : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : WittCoordinatePolynomial K depthTwo,
      (X (fiveVarDepthTwoIdx 3 0) * X (fiveVarDepthTwoIdx 0 0) +
          X (fiveVarDepthTwoIdx 4 0) * X (fiveVarDepthTwoIdx 2 0)) ^ (p * (T * δ + n + 1)) =
        a * MvPolynomial.aeval ![X (fiveVarDepthTwoIdx 0 0), X (fiveVarDepthTwoIdx 2 0)] Δ ^ (p * T) +
          b * liftForm p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weightAtMost p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : WittCoordinatePolynomial K depthTwo,
      y = a * MvPolynomial.aeval ![X (fiveVarDepthTwoIdx 0 0), X (fiveVarDepthTwoIdx 2 0)] Δ ^ (p * T) +
        b * liftForm p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weightAtMost p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ :=
      X_zero_mul_X_two_pow_decomp (p := p) hΔ hΔ01 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : WittCoordinatePolynomial K depthTwo) ∈
        weightAtMost p depthTwo K 1 0 := by
      rw [← map_natCast (C : K →+* WittCoordinatePolynomial K depthTwo)]
      exact C_mem_weightAtMost_zero 1 _
    have hc := mul_mem_weightAtMost
      (mul_mem_weightAtMost hch (pow_mem_weightAtMost' (X_levelZero_mem_weightAtMost (p := p) (K := K) 3) i))
      (pow_mem_weightAtMost' (X_levelZero_mem_weightAtMost (p := p) (K := K) 4)
        (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', mul_one_div_prime] at hc
    refine ⟨_ * a, _ * b, ?_, mul_mem_weightAtMost hc ha, mul_mem_weightAtMost hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) :
      WittCoordinatePolynomial K depthTwo) *
      X (fiveVarDepthTwoIdx 3 0) ^ i *
      X (fiveVarDepthTwoIdx 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

-- w260279
private theorem geom_sum_char_mem_weightAtMost (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : WittCoordinatePolynomial K depthTwo) ^ p) ^ i *
        ((X (fiveVarDepthTwoIdx 3 0) * X (fiveVarDepthTwoIdx 0 0) +
          X (fiveVarDepthTwoIdx 4 0) * X (fiveVarDepthTwoIdx 2 0)) ^ p) ^ (L - 1 - i) ∈
      weightAtMost p depthTwo K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (fiveVarDepthTwoIdx 3 0) * X (fiveVarDepthTwoIdx 0 0) +
      X (fiveVarDepthTwoIdx 4 0) * X (fiveVarDepthTwoIdx 2 0) :
      WittCoordinatePolynomial K depthTwo) ∈ weightAtMost p depthTwo K 1 (1 / p + 1 / p) :=
    add_mem (mul_mem_weightAtMost (X_levelZero_mem_weightAtMost 3) (X_levelZero_mem_weightAtMost 0))
      (mul_mem_weightAtMost (X_levelZero_mem_weightAtMost 4) (X_levelZero_mem_weightAtMost 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : WittCoordinatePolynomial K depthTwo) ^ p) ^ i ∈
      weightAtMost p depthTwo K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact C_mem_weightAtMost_zero 1 _
  refine weightAtMost_mono'
    (mul_mem_weightAtMost hm (pow_mem_weightAtMost' (pow_mem_weightAtMost' hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end DivisionLift

-- Project 11 · P.M29601 · lines 174–229
/-- Given a weighted relation between `aeval ![X_{(0,0)}, X_{(2,0)}] Δ ^ (p * T) * P`,
`liftForm ... (X 0) ^ (n + 1)`, and the first two Witt coordinates of `r 0`, infer membership of `P`
in `(span {liftForm (X 0) ^ (n + 1)} ⊔ relationSpace p K 2 k r) * weightAtMost p depthTwo K 1 k`.
(`w253607`) -/
theorem mem_span_liftForm_sup_relationSpace_mul_weightAtMost {p : ℕ} [Fact p.Prime] {K : Type}
    [Field K] [CharP K p] {r : Fin 2 → WittVector p (WittCoordinatePolynomial K depthTwo)} {m : K}
    {Δ : MvPolynomial (Fin 2) K} {P A B C : WittCoordinatePolynomial K depthTwo}
    {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (fiveVarDepthTwoIdx 3 0) * MvPolynomial.X (fiveVarDepthTwoIdx 0 0) +
        MvPolynomial.X (fiveVarDepthTwoIdx 4 0) * MvPolynomial.X (fiveVarDepthTwoIdx 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (hΔ01 : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ weightAtMost p depthTwo K 1 n) (hA : A ∈ weightAtMost p depthTwo K 1 c)
    (hB : B ∈ weightAtMost p depthTwo K 1 c) (hC : C ∈ weightAtMost p depthTwo K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (fiveVarDepthTwoIdx 0 0),
        MvPolynomial.X (fiveVarDepthTwoIdx 2 0)] Δ ^ (p * T) * P =
      A * liftForm p depthTwo K (MvPolynomial.X 0) ^ (n + 1) + B * (r 0).coeff 0 ^ p +
        C * (r 0).coeff 1)
    (hk : 1 ≤ k) (hbound : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {liftForm p depthTwo K (MvPolynomial.X 0) ^ (n + 1)} ⊔
        relationSpace p K 2 k r) * weightAtMost p depthTwo K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ :=
    linear_pair_pow_decomp (p := p) (K := K) (T := T) (n := n) hΔ hΔ01
  have hg := geom_sum_char_mem_weightAtMost (p := p) m (T * δ + n + 1)
  set η : WittCoordinatePolynomial K depthTwo :=
    MvPolynomial.X (fiveVarDepthTwoIdx 3 0) * MvPolynomial.X (fiveVarDepthTwoIdx 0 0) +
      MvPolynomial.X (fiveVarDepthTwoIdx 4 0) * MvPolynomial.X (fiveVarDepthTwoIdx 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1),
    ((MvPolynomial.C m : WittCoordinatePolynomial K depthTwo) ^ p) ^ i *
      (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have hchar : (MvPolynomial.C m : WittCoordinatePolynomial K depthTwo) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul
      ((MvPolynomial.C m : WittCoordinatePolynomial K depthTwo) ^ p) (η ^ p) (T * δ + n + 1)
  have hmul : (MvPolynomial.C m : WittCoordinatePolynomial K depthTwo) ^ (p * (T * δ + n + 1)) * P =
      liftForm p depthTwo K (MvPolynomial.X 0) ^ (n + 1) * (a * A + b * P) +
        (r 0).coeff 0 ^ p * (a * B) + (r 0).coeff 1 * (a * C) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * hchar + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at hbound
    exact_mod_cast hbound
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := wittRelation_coeffs_mem_relationSpace r hk 0
  have hmem : (MvPolynomial.C m : WittCoordinatePolynomial K depthTwo) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {liftForm p depthTwo K (MvPolynomial.X 0) ^ (n + 1)} ⊔
          relationSpace p K 2 k r) * weightAtMost p depthTwo K 1 k := by
    rw [hmul]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (weightAtMost_mono' (mul_mem_weightAtMost ha hA) ?_)
          (weightAtMost_mono' (mul_mem_weightAtMost hb hP) ?_)) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (weightAtMost_mono' (mul_mem_weightAtMost ha hB) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (weightAtMost_mono' (mul_mem_weightAtMost ha hC) (by linarith))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_right (wittRelation_coeffs_mem_relationSpace r hk 1).1)
        (weightAtMost_mono' (mul_mem_weightAtMost hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ •
      ((MvPolynomial.C m : WittCoordinatePolynomial K depthTwo) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← MvPolynomial.C_mul', ← mul_assoc, ← map_pow, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end FiveVarNullFiltration

/-! ### Depth-Two Taylor-Lift Auxiliary Construction (`P.M67642`) -/

section DepthTwoTaylorAux

section Helpers

open MvPolynomial

variable {K : Type} [Field K]

-- Project 11 · P.M67642 · lines 13–39

-- w322396
private theorem liftThreeVarToDepthTwo_rename_zero_two (Δ : MvPolynomial (Fin 2) K) :
    liftThreeVarToDepthTwo K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

-- w292302
private theorem depthTwoDeriv_liftThreeVar_rename_zero_two (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    depthTwoDeriv p K (liftThreeVarToDepthTwo K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v hv => ?_
  rw [liftThreeVarToDepthTwo_rename_zero_two] at hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hv)
  fin_cases i <;> simp [depthTwoDeriv_apply, pderiv_X]

-- w802683
private theorem isWeightedHomogeneous_liftThreeVar_rename_zero_two (a p : ℕ)
    {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (liftThreeVarToDepthTwo K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous
      (depthTwoWeights a p) δ := by
  classical
  rw [liftThreeVarToDepthTwo_rename_zero_two]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • depthTwoWeights a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [depthTwoWeights, threeVarWeights]

end Helpers

-- Project 11 · P.M67642 · lines 43–55

-- w182903
private theorem poleExcess_weight_ineq (p a M : ℕ) (ha : 1 ≤ a) :
    p * (wittWeightedThreshold a (M + 1) + 1) ≤
      (targetWeight p a (M + 1) + poleExcess p (M + 1)) * wittAuxBoundBase a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * poleExcess p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [poleExcess]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [wittWeightedThreshold, targetWeight, wittAuxBoundBase, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

-- Project 11 · P.M67642 · lines 57–162
/-- Construct the depth-two auxiliary polynomial `P` via `taylorLift` and decompose its multiple
by `rename ![0, 2] Δ ^ (p * wittAuxBoundBase a N)` into weighted homogeneous components in the ideal
`(X_{(0,0)}^{p(wittWeightedThreshold + 1)}, P_G^p, w_1)`. (`w989474`) -/
theorem exists_depthTwo_wittLift_aux_poly {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a N δ : ℕ} {PG w1 Q : DepthTwoPoly K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (_hg : depthTwoDeriv p K PG ≠ 0)
    (hw1 : depthTwoDeriv p K w1 = -(PG ^ (p - 1) * depthTwoDeriv p K PG))
    (hdPG : (depthTwoDeriv p K PG).IsWeightedHomogeneous (depthTwoWeights a p) (a * (N - 1)))
    (hPG : PG.IsWeightedHomogeneous (depthTwoWeights a p) (a * N))
    (hw1_hom : w1.IsWeightedHomogeneous (depthTwoWeights a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (depthTwoWeights a p) (targetWeight p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (targetWeight p a N + poleExcess p N), PG, w1}) :
    ∃ P A B C : DepthTwoPoly K,
      P.IsWeightedHomogeneous (depthTwoWeights a p) (p * wittWeightedThreshold a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ PG = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (depthTwoDeriv p K PG) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ wittAuxBoundBase a N) ∧
      liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^
          (p * wittAuxBoundBase a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (wittWeightedThreshold a N + 1)) +
          B * PG ^ p + C * w1 ∧
      A.IsWeightedHomogeneous (depthTwoWeights a p)
        (p * (wittAuxBoundBase a N * δ + wittWeightedThreshold a N) -
          p * (wittWeightedThreshold a N + 1)) ∧
      B.IsWeightedHomogeneous (depthTwoWeights a p)
        (p * (wittAuxBoundBase a N * δ + wittWeightedThreshold a N) - p * (a * N)) ∧
      C.IsWeightedHomogeneous (depthTwoWeights a p)
        (p * (wittAuxBoundBase a N * δ + wittWeightedThreshold a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : depthTwoDeriv p K
      (liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^
        (p * wittAuxBoundBase a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, depthTwoDeriv_liftThreeVar_rename_zero_two, smul_zero, smul_zero]
  have hX : ∀ k, depthTwoDeriv p K (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 :=
    fun k => by simp [Derivation.leibniz_pow, depthTwoDeriv_apply, MvPolynomial.pderiv_X]
  have hP_hom : (taylorLift p (depthTwoDeriv p K) (depthTwoDeriv p K PG) PG
      (Q ^ wittAuxBoundBase a (M + 1))).IsWeightedHomogeneous (depthTwoWeights a p)
        (p * wittWeightedThreshold a (M + 1)) := by
    have hPG_int : PG.IsWeightedHomogeneous (fun v => (depthTwoWeights a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (isWeightedHomogeneous_intCast_weights_iff _ _ _).2 hPG using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := isWeightedHomogeneous_taylorLift hp a
      ((isWeightedHomogeneous_intCast_weights_iff _ _ _).2 hdPG) hPG_int
      ((isWeightedHomogeneous_intCast_weights_iff _ _ _).2 (hQ.pow (wittAuxBoundBase a (M + 1))))
    rw [← isWeightedHomogeneous_intCast_weights_iff]
    convert h using 1
    simp only [wittWeightedThreshold, targetWeight, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have hP_eval : ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ PG = 0 →
      MvPolynomial.eval ξ (taylorLift p (depthTwoDeriv p K) (depthTwoDeriv p K PG) PG
        (Q ^ wittAuxBoundBase a (M + 1))) =
        MvPolynomial.eval ξ (depthTwoDeriv p K PG) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ wittAuxBoundBase a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (taylorLift_sub_mem_span (depthTwoDeriv p K) p (depthTwoDeriv p K PG) PG
        (Q ^ wittAuxBoundBase a (M + 1)))
    have h := congrArg (MvPolynomial.eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, hmem_z⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^
        wittAuxBoundBase a (M + 1) -
      (α * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^
        (targetWeight p a (M + 1) + poleExcess p (M + 1))) ^
          wittAuxBoundBase a (M + 1) ∈ Ideal.span {PG, w1} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [hmem_z, add_sub_cancel_left])
  obtain ⟨B₀, C₀, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have hT_eq : liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^
        (p * wittAuxBoundBase a (M + 1)) *
      taylorLift p (depthTwoDeriv p K) (depthTwoDeriv p K PG) PG
        (Q ^ wittAuxBoundBase a (M + 1)) =
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^
          ((targetWeight p a (M + 1) + poleExcess p (M + 1)) * wittAuxBoundBase a (M + 1)) *
        taylorLift p (depthTwoDeriv p K) (depthTwoDeriv p K PG) PG
          (α ^ wittAuxBoundBase a (M + 1)) +
        (taylorLift p (depthTwoDeriv p K) (depthTwoDeriv p K PG) PG (PG * B₀) +
          taylorLift p (depthTwoDeriv p K) (depthTwoDeriv p K PG) PG (w1 * C₀)) := by
    rw [← taylorLift_const_mul _ _ _ _ hL, ← taylorLift_const_mul _ _ _ _ (hX _),
      ← taylorLift_add, ← taylorLift_add]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (wittWeightedThreshold a (M + 1) + 1)),
      PG ^ p, w1])
  have h0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^
      (p * (wittWeightedThreshold a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {PG ^ p, w1} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have hmem_I : liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^
        (p * wittAuxBoundBase a (M + 1)) *
      taylorLift p (depthTwoDeriv p K) (depthTwoDeriv p K PG) PG
        (Q ^ wittAuxBoundBase a (M + 1)) ∈ I := by
    rw [hT_eq]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (poleExcess_weight_ineq p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (taylorLift_mul_mem_span_pow _ p _ PG B₀ rfl))
    · exact taylorLift_mul_mem_span_pair _ p _ PG w1 C₀ hw1
  have hgens : ∀ i, (![MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^
        (p * (wittWeightedThreshold a (M + 1) + 1)), PG ^ p, w1] i).IsWeightedHomogeneous
      (depthTwoWeights a p)
      (![p * (wittWeightedThreshold a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [depthTwoWeights, threeVarWeights] using
        (MvPolynomial.isWeightedHomogeneous_X K (depthTwoWeights a p)
          ((0 : Fin 3), (0 : Fin 2))).pow (p * (wittWeightedThreshold a (M + 1) + 1))
    · simpa using hPG.pow p
    · exact hw1_hom
  have hLP := ((isWeightedHomogeneous_liftThreeVar_rename_zero_two a p hΔ).pow
    (p * wittAuxBoundBase a (M + 1))).mul hP_hom
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, hcspec⟩ := exists_weighted_homogeneous_coeffs _ _ _ hgens hLP hmem_I
  refine ⟨_, c 0, c 1, c 2, hP_hom, hP_eval, ?_, (hcspec 0).1, (hcspec 1).1, (hcspec 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end DepthTwoTaylorAux

/-! ### Single-Place Witt Auxiliary Existence (`P.M65318`) -/

section SinglePlaceWittAux

-- Project 11 · P.M65318 · lines 15–41

-- w579604
private theorem weightAtMost_mono_depthTwo {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ}
    {x y : ℝ} (h : x ≤ y) :
    weightAtMost p depthTwo K ω x ≤ weightAtMost p depthTwo K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

-- w916248
private theorem wittTotalWeightBound_ineq {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * wittAuxBoundBase a N * (a * N * (N - 1)) + 3 * wittWeightedThreshold a N + 2 +
        (wittAuxBoundBase a N * (a * N * (N - 1)) + wittWeightedThreshold a N) ≤
      wittTotalWeightBound a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [wittTotalWeightBound, wittWeightedThreshold, wittAuxBoundBase, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

-- w408644
private theorem embedDepthTwo_liftThreeVar_rename_zero_two {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    embedDepthTwoToFiveVar K (liftThreeVarToDepthTwo K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (fiveVarDepthTwoIdx 0 0),
        MvPolynomial.X (fiveVarDepthTwoIdx 2 0)] f := by
  have h : (embedDepthTwoToFiveVar K).comp
        ((liftThreeVarToDepthTwo K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (fiveVarDepthTwoIdx 0 0),
        MvPolynomial.X (fiveVarDepthTwoIdx 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [embedDepthTwoToFiveVar, liftThreeVarToDepthTwo, threeToFiveIdx]
  exact DFunLike.congr_fun h f

-- Project 11 · P.M65318 · lines 43–108
/-- Reduction of `SinglePlaceWittAuxiliaryProp` to `DepthTwoNonvanishingProp`. (`w400933`) -/
theorem singlePlaceWittAuxiliary_of_depthTwoNonvanishing (h : DepthTwoNonvanishingProp) :
    SinglePlaceWittAuxiliaryProp := by
  intro a N p _ hp G m0 ζ α β lam hG hD hΔ01 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [wittTotalWeightBound, wittWeightedThreshold, wittAuxBoundBase]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set Gred := G.map (MvPolynomial.map (wittConstCoeff (p := p) (K := PrimeFieldClosure p)))
  set Δ := resultantNorm Gred (derivative Gred)
  set ξ := restrictFiveVarWittCoeffs ζ
  have hw := isWeightedHomogeneous_homogenizeToThreeVars_of_commRingForm hG
  obtain ⟨C0, hc0_hom, hc0, hc1, hpderiv⟩ :=
    exists_depthTwo_wittCoeffOne_decomp (p := p) (K := PrimeFieldClosure p) hw
  have hL : DepthTwoLiftInput p (PrimeFieldClosure p) a N G C0 :=
    ⟨hG, ⟨α, β, lam, hD⟩, hΔ01, hc0_hom, hc1, hpderiv⟩
  obtain ⟨b, hA⟩ := exists_charPModelSpec_of_depthTwoLiftInput hL
  have hΔ_hom : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := resultantNorm_isHomogeneous hD.form
      (coeff_derivative_isHomogeneous_of_isBivariateForm hD.form)
      (fun _ hi => coeff_derivative_eq_zero_of_mul_lt hD.form hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : threeVarDepthTwoFormCoeff p (PrimeFieldClosure p) G 0 =
      liftThreeVarToDepthTwo (PrimeFieldClosure p) (homogenizeToThreeVars Gred) := by
    rw [threeVarDepthTwoFormCoeff, hc0, homogenizeToThreeVars_map]
  have hPG0 : MvPolynomial.eval ξ
      (liftThreeVarToDepthTwo (PrimeFieldClosure p) (homogenizeToThreeVars Gred)) = 0 := by
    rw [← hW]
    exact eval_restrictFiveVarWittCoeffs_threeVarDepthTwoFormCoeff G m0 ζ (hrel 0) 0 (by norm_num)
  have hw1_eval := eval_restrictFiveVarWittCoeffs_threeVarDepthTwoFormCoeff G m0 ζ (hrel 0) 1
    (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have hΔ_eval : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨hw1_deriv, hdPG_hom, hPG_hom, hw1_hom, hEval⟩ :=
    depthTwo_wittCoeffOne_and_eval_props hL hw hA hΔ_hom ξ
  obtain ⟨hat, hΔ_dehom, hg⟩ := hEval hPG0 hx' hΔ_eval
  obtain ⟨q, qs, qt, R, R', hcong, hrem, hR_ne⟩ :=
    exists_wittLiftCongruence_eval_ne_zero hA h12 hat hΔ_dehom
      (t1 := MvPolynomial.eval ξ (wittDet02 p) / ξ (0, 0) ^ (2 * p))
  have hrem0 : RemainderWeightBound p a N 0 R R' :=
    ⟨hrem.1.mono (by omega), hrem.2.mono (by omega)⟩
  obtain ⟨q', qs', qt', hcong', hq', hqs', hqt'⟩ := wittLiftCongruence_reduce hA h12 hcong hrem0
  obtain ⟨hQ_hom, hQ_mem, hQ_eval⟩ := h p (PrimeFieldClosure p) a N G C0 b hL h12 hA
    q' qs' qt' R R' hcong' hrem hq' hqs' hqt'
  have hQ_ne := hQ_eval ξ hPG0 hw1_eval hx' hΔ_eval hR_ne
  have hg0 : depthTwoDeriv p (PrimeFieldClosure p)
      (liftThreeVarToDepthTwo (PrimeFieldClosure p) (homogenizeToThreeVars Gred)) ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero]
  obtain ⟨P, A, B, C, hP_hom, hP_eval, hP_eq, hA_hom, hB_hom, hC_hom⟩ :=
    exists_depthTwo_wittLift_aux_poly ha (by omega) hg0 hw1_deriv hdPG_hom hPG_hom hw1_hom hQ_hom
      hΔ_hom hQ_mem
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hP_weights := embedDepthTwoToFiveVar_mem_weightAtMost_both ha hP_hom
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at hP_weights
  have h_embed_mem : ∀ (e : ℕ) (E : DepthTwoPoly (PrimeFieldClosure p)),
      E.IsWeightedHomogeneous (depthTwoWeights a p) e →
      e ≤ p * (wittAuxBoundBase a N * (a * N * (N - 1)) + wittWeightedThreshold a N) →
      embedDepthTwoToFiveVar (PrimeFieldClosure p) E ∈
        weightAtMost p depthTwo (PrimeFieldClosure p) 1
          ((wittAuxBoundBase a N * (a * N * (N - 1)) + wittWeightedThreshold a N : ℕ) : ℝ) := by
    intro e E hE he
    refine weightAtMost_mono_depthTwo ?_ (embedDepthTwoToFiveVar_mem_weightAtMost_both ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (embedDepthTwoToFiveVar (PrimeFieldClosure p)) hP_eq
  simp only [map_mul, map_pow, map_add] at heq
  rw [embedDepthTwo_liftThreeVar_rename_zero_two, ← hW,
    embedDepthTwoToFiveVar_threeVarDepthTwoFormCoeff G m0,
    embedDepthTwoToFiveVar_threeVarDepthTwoFormCoeff G m0,
    pow_mul (embedDepthTwoToFiveVar (PrimeFieldClosure p) (MvPolynomial.X (0, 0))),
    ← liftForm_X_zero_eq_embedDepthTwoToFiveVar_pow] at heq
  have hmem := mem_span_liftForm_sup_relationSpace_mul_weightAtMost hm
    (coeff_zero_fiveVarWittRelations_one G m0) hΔ_hom hΔ01 hP_weights.2
    (h_embed_mem _ A hA_hom (Nat.sub_le _ _))
    (h_embed_mem _ B hB_hom (Nat.sub_le _ _))
    (h_embed_mem _ C hC_hom (Nat.sub_le _ _))
    heq (k := wittTotalWeightBound a N) (by unfold wittTotalWeightBound; omega)
    (wittTotalWeightBound_ineq ha hN)
  refine ⟨embedDepthTwoToFiveVar (PrimeFieldClosure p) P,
    weightAtMost_mono_depthTwo ?_ hP_weights.2, hP_weights.1, hmem, ?_⟩
  · exact_mod_cast (by unfold wittTotalWeightBound; omega : wittWeightedThreshold a N ≤ _)
  · rw [evalWitt_embedDepthTwoToFiveVar, hP_eval _ hPG0]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hQ_ne)

end SinglePlaceWittAux

end MordellPlaneCurvesReading.Arith
