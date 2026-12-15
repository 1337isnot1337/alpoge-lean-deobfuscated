import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import RationalAbc.Certificates.Derivative

/-!
# From a derivative ideal to multipliers of bounded weight

An ideal allows arbitrary polynomial multipliers. The certificate
requires a bound on the weight of each multiplier. To get it, project
the ideal expression onto the exact weight δ of the lifted form.

If Q has weight γ, a nonzero derivative indexed by I has weight
γ − w(I) ≥ 0. In the δ-component, only multiplier monomials of
weight δ − (γ − w(I)) survive. Their weight is at most δ. The last

lemma turns this observation into membership in a linear span.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Certificates

-- Project 11 · P.M28689 · lines 11–14
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

-- Generators are all coefficient derivatives of weight at most c.
variable (p) in
def derivativeIdeal (c : ℝ) (Q : WittCoordinatePolynomial K dep) : Ideal (WittCoordinatePolynomial K dep) :=
  Ideal.span {x | ∃ I : WittMultiIndex dep, indexWeight p 1 I ≤ c ∧ x = wittDerivative p K I Q}

-- Project 11 · P.M29515 · lines 12–39
omit [Fintype ι] [DecidableEq ι] in
theorem derivativeIdeal_mono {c c' : ℝ} (h : c ≤ c') (Q : WittCoordinatePolynomial K dep) :
    derivativeIdeal p c Q ≤ derivativeIdeal p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem derivative_mem {c : ℝ} {I : WittMultiIndex dep} (h : indexWeight p 1 I ≤ c)
    (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p K I Q ∈ derivativeIdeal p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem indexWeight_zero (ω : ι → ℝ) : indexWeight p ω (0 : WittMultiIndex dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem unitWeight_single (v : WittCoordIdx dep) (k : ℕ) :
    indexWeight p 1 (Finsupp.single v k) = k * coordWeight p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

-- At nonnegative budget the identity derivative includes Q itself.
omit [Fintype ι] [DecidableEq ι] in
theorem self_mem_derivativeIdeal {c : ℝ} (h : 0 ≤ c) (Q : WittCoordinatePolynomial K dep) :
    Q ∈ derivativeIdeal p c Q := by
  have h0 : wittDerivative p K (0 : WittMultiIndex dep) Q ∈ derivativeIdeal p c Q :=
    derivative_mem (by rw [indexWeight_zero]; exact h) Q
  rwa [derivative_zero] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem unitWeight_nonneg (a : WittMultiIndex dep) : 0 ≤ indexWeight p 1 a :=
  indexWeight_nonneg (fun _ => zero_le_one) a

theorem unitWeight_eq_add {I J L : WittMultiIndex dep} (h : slotDegree p L = slotDegree p I + slotDegree p J) :
    indexWeight p 1 L = indexWeight p 1 I + indexWeight p 1 J := by
  rw [indexWeight_eq_sum, indexWeight_eq_sum, indexWeight_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

-- Project 11 · P.M29515 · lines 41–75
-- Successive derivatives have additive budgets.
theorem iterated_derivative_mem (I J : WittMultiIndex dep) (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p K I (wittDerivative p K J Q) ∈
      derivativeIdeal p (indexWeight p 1 J + indexWeight p 1 I) Q := by
  rw [← Module.End.mul_apply, derivative_comp, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (derivative_mem (by rw [unitWeight_eq_add hL, add_comm]) Q)

-- For a product, the outer derivative splits between the multiplier and the ideal element.
theorem derivative_mem_derivativeIdeal {c : ℝ} {Q R : WittCoordinatePolynomial K dep}
    (h : R ∈ derivativeIdeal p c Q) (I : WittMultiIndex dep) :
    wittDerivative p K I R ∈ derivativeIdeal p (c + indexWeight p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, hJ, rfl⟩ := hx
    exact derivativeIdeal_mono (by linarith) Q (iterated_derivative_mem I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    -- The part spent on A has nonnegative weight.
    rw [smul_eq_mul, derivative_mul]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (derivativeIdeal_mono ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, indexWeight_add]
    linarith [unitWeight_nonneg (p := p) q.1]

theorem derivative_pow_mem (I : WittMultiIndex dep) (k : ℕ) (Q : WittCoordinatePolynomial K dep) :
    (wittDerivative p K I ^ k) Q ∈ derivativeIdeal p (k * indexWeight p 1 I) Q := by
  induction k with
  | zero => simpa using self_mem_derivativeIdeal le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact derivative_mem_derivativeIdeal ih I

theorem derivative_pow_exactWeight (I : WittMultiIndex dep) (k : ℕ)
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (h : Q ∈ exactWeight p dep K 1 γ) :
    (wittDerivative p K I ^ k) Q ∈ exactWeight p dep K 1 (γ - k * indexWeight p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact derivative_exactWeight I ih

-- Project 11 · P.M29515 · lines 77–107
omit [Fintype ι] [DecidableEq ι] in
theorem exactWeight_nonneg {Q : WittCoordinatePolynomial K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (h : Q ∈ exactWeight p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← mem_exactWeight_iff.1 h a ha]
  exact unitWeight_nonneg a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_exactWeight (ω : ι → ℝ) (a : WittMultiIndex dep) (c : K) :
    monomial a c ∈ exactWeight p dep K ω (indexWeight p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

-- A homogeneous component keeps exactly the monomials of the specified weight.
section Components
open Classical in
variable (p dep K) in
def weightComponent (δ : ℝ) : WittCoordinatePolynomial K dep →ₗ[K] WittCoordinatePolynomial K dep :=
  weightedHomogeneousComponent (fun v : WittCoordIdx dep => (1 : ι → ℝ) v.1.1 * coordWeight p v) δ

theorem weightedHomogeneous_of_exactWeight {p : ℕ} [Fact p.Prime] {ι : Type}
    {dep : ι → ℕ} {K : Type} [Field K] {Q : WittCoordinatePolynomial K dep} {γ : ℝ}
    (h : Q ∈ exactWeight p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : WittCoordIdx dep => (1 : ι → ℝ) v.1.1 * coordWeight p v) Q γ :=
  fun a ha => mem_exactWeight_iff.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem component_same {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (h : Q ∈ exactWeight p dep K 1 γ) :
    weightComponent p dep K γ Q = Q :=
  (weightedHomogeneous_of_exactWeight h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem component_ne {Q : WittCoordinatePolynomial K dep} {γ δ : ℝ}
    (h : Q ∈ exactWeight p dep K 1 γ) (hδ : δ ≠ γ) :
    weightComponent p dep K δ Q = 0 :=
  (weightedHomogeneous_of_exactWeight h).weightedHomogeneousComponent_ne δ hδ

-- Project 11 · P.M29515 · lines 109–133
-- Allow an extra factor B so the induction absorbs ideal multiplication.
theorem component_mem_span {c γ δ : ℝ} {Q R : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ exactWeight p dep K 1 γ) (h : R ∈ derivativeIdeal p c Q)
    (B : WittCoordinatePolynomial K dep) :
    weightComponent p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : WittMultiIndex dep, indexWeight p 1 I ≤ c ∧
        ∃ A ∈ weightAtMost p dep K 1 δ, x = wittDerivative p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    -- Reduce an arbitrary multiplier to one monomial.
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : wittDerivative p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := derivative_exactWeight I hQ
      have hx := exactWeight_mul hD (monomial_exactWeight 1 a b)
      -- The product is either retained in full or killed by projection.
      by_cases hδ : δ = γ - indexWeight p 1 I + indexWeight p 1 a
      · rw [← hδ] at hx
        rw [component_same hx]
        refine Submodule.subset_span ⟨I, hI, _, mem_weightAtMost_iff.2 fun a' ha' => ?_, rfl⟩
        -- A nonzero derivative has nonnegative weight, so the multiplier fits the budget.
        linarith [mem_exactWeight_iff.1 (monomial_exactWeight (p := p) 1 a b) a' ha', exactWeight_nonneg h0 hD]
      · rw [component_ne hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end Components

-- Project 11 · P.M58801 · lines 156–160
-- Take B = 1. Projection fixes R because it already has exact weight δ.
theorem mem_span_derivative_products {c γ δ : ℝ} {Q R : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ exactWeight p dep K 1 γ) (hR : R ∈ exactWeight p dep K 1 δ)
    (h : R ∈ derivativeIdeal p c Q) :
    R ∈ Submodule.span K {x | ∃ I : WittMultiIndex dep, indexWeight p 1 I ≤ c ∧
      ∃ A ∈ weightAtMost p dep K 1 δ, x = wittDerivative p K I Q * A} := by
  have hc := component_mem_span (δ := δ) hQ h 1
  rwa [mul_one, component_same hR] at hc

end RationalAbcReading.Certificates
