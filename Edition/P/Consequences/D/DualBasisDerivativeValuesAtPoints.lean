/- Reading edition
Uses residue evaluation of sums and polynomials to express iterated derivatives of dual
basis elements at points where the discriminant is nonzero.
-/

module
public import P.Consequences.R.RecursivePolynomialEvaluationHeights

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem value_add_mul_constants (hV : PlaceResidueProperties) (O : points2 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, residueValue O (x + y) = residueValue O x + residueValue O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, residueValue O (x * y) = residueValue O x * residueValue O y) ∧
    ∀ c : F, residueValue O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

private theorem aeval_mem_and_residueValue (hV : PlaceResidueProperties) (O : points2 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ residueValue O (aeval t p) = p.eval (residueValue O t) := by
  obtain ⟨hAddRelation, hmul, hc⟩ := value_add_mul_constants hV O
  have hPowMemAndValue : ∀ n : ℕ, t ^ n ∈ O.1 ∧ residueValue O (t ^ n) = residueValue O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, hAddRelation _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (hPowMemAndValue n).1, by rw [hmul _ ha _ (hPowMemAndValue n).1, hc, (hPowMemAndValue n).2]⟩

private theorem regular_sum_value (hV : PlaceResidueProperties) (O : points2 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ residueValue O (∑ i ∈ s, f i) = ∑ i ∈ s, residueValue O (f i) := by
  classical
  obtain ⟨hAddRelation, -, hc⟩ := value_add_mul_constants hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [hAddRelation _ (hf a) _ ih.1, ih.2]⟩

private theorem value_iterated_dual_derivative (hV : PlaceResidueProperties) (𝓑 : IntegralBasisData F K) (O : points2 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (hDualMem6 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    residueValue O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a).eval (residueValue O 𝓑.t) * residueValue O (𝓑.ω a)) /
        (traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := value_add_mul_constants hV O
  have hDualIterMem : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact hDualMem6 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  obtain ⟨hδ, hValueAux⟩ := aeval_mem_and_residueValue hV O ht (traceTableDet 𝓑.m 𝓑.table)
  have hPowMem : ∀ n : ℕ, aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      residueValue O (aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) ^ n) =
        (traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := aeval_mem_and_residueValue hV O ht (traceTableDet 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have hCoeffMulMem : ∀ a, aeval 𝓑.t (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (aeval_mem_and_residueValue hV O ht _).1 (hω a)
  have h := congrArg (residueValue O) (traceTableDet_pow_mul_iter_deriv_dual 𝓑 l k)
  rw [hmul _ (hPowMem (k + 1)).1 _ (hDualIterMem k), (hPowMem (k + 1)).2,
    (regular_sum_value hV O Finset.univ _ hCoeffMulMem).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (aeval_mem_and_residueValue hV O ht _).1 _ (hω a), (aeval_mem_and_residueValue hV O ht _).2]

end Values

theorem dual_derivative_bounds_of_point_values : DualDerivativeHeightReduction := by
  intro hV G G' hL hR F K _ _ _ _ 𝓑 P₀ y g H O hS hP l k
  obtain ⟨hPlaceAux, hdisc, hEntryBounds⟩ := hP
  obtain ⟨htMemO, htBound⟩ := hEntryBounds 𝓑.t (Or.inl rfl)
  have hω : ∀ a, 𝓑.ω a ∈ O.1 ∧ ht (residueValue O (𝓑.ω a)) ≤ H := fun a =>
    hEntryBounds (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have hDualMem6 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (hEntryBounds (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hH : 0 ≤ H := (ht_nonneg _).trans htBound
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.tableIntegral l l' a h
      have := hS.hSuccDegreeLePow l
      have := hS.hSuccDegreeLePow l'
      omega
  rw [value_iterated_dual_derivative hV 𝓑 O hPlaceAux htMemO (fun a => (hω a).1) hDualMem6 hdisc l k]
  refine (ht_normalized_derivative_eval_le hL.1 𝓑.m 𝓑.table g H (residueValue O 𝓑.t)
    (fun a => residueValue O (𝓑.ω a)) hm hd hS.table htBound (fun a => (hω a).2) l k).trans ?_
  gcongr
  exact_mod_cast hL.2 (g + k)

end ArithmeticResults.Curves2
