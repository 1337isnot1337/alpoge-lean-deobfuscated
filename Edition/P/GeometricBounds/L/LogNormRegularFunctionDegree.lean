/- Reading edition
Expands log‖Q(z)‖² for polynomials as weighted sums of log‖z−β‖², relates fiber products
of regular functions to polynomials, and deduces that log‖f‖² has degree zero.
-/

import P.GeometricBounds.C.CurveWeightDegreeCharacterization

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CurveDegree
open Hyperbolic2 (ComplexVec normSq2)

private theorem log_norm_sq_mul {u v : ℂ} (hu : u ≠ 0) (hWitness : v ≠ 0) :
    Real.log (‖u * v‖ ^ 2) = Real.log (‖u‖ ^ 2) + Real.log (‖v‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (by simpa using hu) (by simpa using hWitness)]

private theorem log_norm_sq_finprod {X : Type} {F : Set X} {f : X → ℂ} (hF : F.Finite) (h : ∀ x ∈ F, f x ≠ 0) :
    Real.log (‖∏ᶠ x ∈ F, f x‖ ^ 2) = ∑ᶠ x ∈ F, Real.log (‖f x‖ ^ 2) := by
  rw [finprod_mem_eq_finite_toFinset_prod _ hF, finsum_mem_eq_finite_toFinset_sum _ hF, norm_prod,
    ← Finset.prod_pow, Real.log_prod]
  intro x hx
  simpa using h x (hF.mem_toFinset.1 hx)

private theorem log_norm_sq_multiset_prod (s : Multiset ℂ) : ∃ a : ℂ →₀ ℝ, ∀ z, (s.map (z - ·)).prod ≠ 0 →
    Real.log (‖(s.map (z - ·)).prod‖ ^ 2) = a.sum fun β r => r * Real.log (‖z - β‖ ^ 2) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons β s ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨Finsupp.single β 1 + a, fun z hz => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons] at hz ⊢
    rw [log_norm_sq_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz), ha z (right_ne_zero_of_mul hz),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), one_mul]

theorem log_norm_sq_polynomial_eval {Q : Polynomial ℂ} (hQ : Q ≠ 0) : ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ z, Q.eval z ≠ 0 →
    Real.log (‖Q.eval z‖ ^ 2) = c + a.sum fun β r => r * Real.log (‖z - β‖ ^ 2) := by
  obtain ⟨a, ha⟩ := log_norm_sq_multiset_prod Q.roots
  refine ⟨a, Real.log (‖Q.leadingCoeff‖ ^ 2), fun z hz => ?_⟩
  rw [(IsAlgClosed.splits Q).eval_eq_prod_roots] at hz ⊢
  rw [log_norm_sq_mul (Polynomial.leadingCoeff_ne_zero.2 hQ) (right_ne_zero_of_mul hz),
    ha z (right_ne_zero_of_mul hz)]

variable {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1}

theorem exists_polynomial_fiber_prod (sh : BranchedDomainBasicProperties) (polynomialGrowth2 : RegularFunctionFacts) (hC : C.IsFiniteCover) {f : X → ℂ}
    (hf : C.IsRegularFunction f) : ∃ (m : ℕ) (Q : Polynomial ℂ), ∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0 →
      Q.eval z = MvPolynomial.eval (fun _ => z) C.Δ ^ m * ∏ᶠ x ∈ C.stableLead (fun _ => z), f x := by
  obtain ⟨a, P, hP⟩ := (polynomialGrowth2 1 X C hC).2.2.2.1 f hf
  obtain ⟨Q, -, -, hQ⟩ := CurveData3.exists_univariate_polynomial_eval_eq (P.coeff 0)
  refine ⟨a * C.indexWeight, (-1) ^ C.indexWeight * Q, fun z hz => ?_⟩
  have hfin := hC.2.2.2 fun _ => z
  have h := hP _ hz 0
  rw [Polynomial.eval₂_at_zero, hQ, finprod_mem_eq_finite_toFinset_prod _ hfin] at h
  simp only [zero_sub, ← neg_mul, Finset.prod_mul_distrib, Finset.prod_const] at h
  rw [← ncard_eq_toFinset_card _ hfin, (sh 1 X C hC).2.1 _ hz] at h
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin, Polynomial.eval_mul, h, ← mul_assoc, pow_mul]
  simp [← mul_pow]

theorem log_norm_sq_regular_has_degree_zero (sh : BranchedDomainBasicProperties) (polynomialGrowth2 : RegularFunctionFacts) (hC : C.IsFiniteCover) {f : X → ℂ} (hf : C.IsRegularFunction f)
    {z₀ : ℂ} (hz₀ : MvPolynomial.eval (fun _ => z₀) C.Δ ≠ 0) (h₀ : ∀ x ∈ C.stableLead (fun _ => z₀), f x ≠ 0) :
    C.HasLogarithmicFiberSumGrowth (fun x => Real.log (‖f x‖ ^ 2)) 0 ∧ {z : ℂ | ∃ x ∈ C.stableLead (fun _ => z), f x = 0}.Finite := by
  obtain ⟨m, Q, hQ⟩ := exists_polynomial_fiber_prod sh polynomialGrowth2 hC hf
  obtain ⟨D, hDProp, -, hD⟩ := CurveData3.exists_univariate_polynomial_eval_eq C.Δ
  have hFinprodNeIff : ∀ z : ℂ, ∏ᶠ x ∈ C.stableLead (fun _ => z), f x ≠ 0 ↔ ∀ x ∈ C.stableLead (fun _ => z), f x ≠ 0 := fun z => by
    rw [finprod_mem_eq_finite_toFinset_prod _ (hC.2.2.2 _), Finset.prod_ne_zero_iff]
    simp only [Finite.mem_toFinset]
  have hQNeZero : Q ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero m hz₀) ((hFinprodNeIff z₀).2 h₀) ((hQ z₀ hz₀).symm.trans Polynomial.eval_zero)
  obtain ⟨a, c, ha⟩ := log_norm_sq_polynomial_eval hQNeZero
  obtain ⟨b, d, hb⟩ := log_norm_sq_polynomial_eval (hDProp hC.1)
  have hroots : {z : ℂ | Q.eval z = 0}.Finite := Polynomial.finite_setOfPred_isRoot hQNeZero
  refine ⟨(hasDegree_iff_log_expansion hC.1).2 ⟨a - (m : ℝ) • b, |c - m * d|, _,
    hroots.union (CurveData3.finite_univariate_zero_set hC.1), fun z hz => le_of_eq ?_⟩, hroots.subset ?_⟩
  · simp only [mem_union, mem_ofPred_eq, not_or] at hz
    have h₁ := hQ z hz.2
    have h₂ : ∏ᶠ x ∈ C.stableLead (fun _ => z), f x ≠ 0 := right_ne_zero_of_mul (h₁ ▸ hz.1)
    have h₃ := ha z hz.1
    have h₄ := hb z (hD z ▸ hz.2)
    rw [h₁, log_norm_sq_mul (pow_ne_zero m hz.2) h₂, norm_pow, ← pow_mul, mul_comm m, pow_mul, Real.log_pow, hD, h₄,
      log_norm_sq_finprod (hC.2.2.2 _) ((hFinprodNeIff z).1 h₂)] at h₃
    rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _, Finsupp.sum_smul_index' fun _ => zero_mul _]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
    congr 1
    linarith
  · rintro z ⟨x, hx, hfx⟩
    have hz : MvPolynomial.eval (fun _ => z) C.Δ ≠ 0 := by
      have := hC.2.1 x hx.1
      rwa [show C.p x = fun _ => z from hx.2] at this
    by_contra h
    exact (hFinprodNeIff z).1 (right_ne_zero_of_mul fun e => h ((hQ z hz).trans e)) x hx hfx

end ArithmeticCore.MilnorWood2.ChartCover2.CurveDegree
