import RationalAbc.Elimination.FirstDerivativeOriginal

/-!
# Derivatives at an omitted highest Witt coordinate

Project 11, P.M82888:15–36,51–72,80–88.
Original mathematics: Alpöge–Anonymous–Claude.
The support and last-nonzero-iterate arguments are retained from
the source; use the accepted first Witt derivative identities.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K]

section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}

-- Project 11 · P.M82888 · line 15
theorem supported_omit_iff_exponent_zero : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)

-- Project 11 · P.M82888 · line 26
theorem pderiv_preserves_omitted_coordinate (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [supported_omit_iff_exponent_zero] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega

-- Project 11 · P.M82888 · line 35
theorem pderiv_omitted_coordinate_zero (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl
end supported

variable {y : WittCoordIdx dep} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M82888 · line 51
theorem first_derivative_preserves_omitted_top_coordinate (hy : y.1.2 + 1 = dep y.1.1) (v : WittCoordIdx dep) (h : Q ∈ supported K {u | u ≠ y}) :
    wittDerivative p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [first_derivative_partial_sum]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (pderiv_preserves_omitted_coordinate h u)
  refine supported_mono ?_ (first_derivative_variable v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega

-- Project 11 · P.M82888 · line 61
theorem first_derivative_omitted_top_coordinate_zero (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    wittDerivative p K (Finsupp.single y 1) Q = 0 := by
  rw [first_derivative_partial_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, pderiv_omitted_coordinate_zero h, mul_zero]
  · rw [(first_derivative_variable y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))

-- Project 11 · P.M82888 · line 80
theorem exists_last_nonzero_iterate {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', Module.End.mul_apply] at hn⟩

end RationalAbcReading.Elimination
