/- Reading edition
Establishes closure of bounded rational-quotient representations under field arithmetic,
finite sums, powers, finite products, and composition with bounded integer multivariate
polynomials with explicit size bounds.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.SpecializationStatement
open MvPolynomial ArithmeticCore.V.Vojta

section Laws

variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_mono (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties_hold σ σ g g' P P).1 h hP

private theorem bounded_zero : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties_hold σ σ g g 0 0).2.1

private theorem bounded_C_of_nat_abs_le (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties_hold σ σ g g 0 0).2.2.2.1 m hm

private theorem bounded_one : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using bounded_C_of_nat_abs_le (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem bounded_neg2 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties_hold σ σ g g P P).2.2.2.2.1 hP

private theorem bounded_add2 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (polynomial_bound_properties_hold σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem bounded_mul9 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties_hold σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem support_card_le_two_pow_of_bounded2 (hP : Bounded2 g P) : P.support.card ≤ 2 ^ g :=
  (polynomial_bound_properties_hold σ σ g g P P).2.2.2.2.2.2.2.2.2.2.1 hP

end Laws

variable {ι K : Type} [Field K] {w : ι → K} {N N' : ℕ} {x y : K}

theorem quot_of_size_mono (h : QuotOfSize2 N w x) (hN : N ≤ N') : QuotOfSize2 N' w x := by
  obtain ⟨a, b, ha, hb, hNonneg6, hx⟩ := h
  exact ⟨a, b, bounded_mono hN ha, bounded_mono hN hb, hNonneg6, hx⟩

theorem quot_of_size_aeval_of_bounded {P : MvPolynomial ι ℤ} (hP : Bounded2 N P) : QuotOfSize2 N w (aeval w P) :=
  ⟨P, 1, hP, bounded_one, by simp, by simp⟩

private theorem quot_of_size_zero : QuotOfSize2 0 w (0 : K) :=
  ⟨0, 1, bounded_zero, bounded_one, by simp, by simp⟩

private theorem quot_of_size_one : QuotOfSize2 0 w (1 : K) :=
  ⟨1, 1, bounded_one, bounded_one, by simp, by simp⟩

theorem quot_of_size_add (hx : QuotOfSize2 N w x) (hy : QuotOfSize2 N' w y) : QuotOfSize2 (N + N' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hx⟩ := hx
  obtain ⟨a', b', ha', hb', hEvalBNe2, hy⟩ := hy
  refine ⟨a * b' + b * a', b * b', bounded_add2 (bounded_mul9 ha hb')
    (by simpa [Nat.add_comm] using bounded_mul9 hb ha'), bounded_mono (by omega) (bounded_mul9 hb hb'),
    by rw [map_mul]; exact mul_ne_zero hNonneg6 hEvalBNe2, ?_⟩
  simp only [map_add, map_mul]
  rw [← hx, ← hy]
  ring

theorem quot_of_size_neg (hx : QuotOfSize2 N w x) : QuotOfSize2 N w (-x) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hx⟩ := hx
  exact ⟨-a, b, bounded_neg2 ha, hb, hNonneg6, by rw [map_neg, ← hx]; ring⟩

theorem quot_of_size_sub (hx : QuotOfSize2 N w x) (hy : QuotOfSize2 N' w y) : QuotOfSize2 (N + N' + 1) w (x - y) := by
  rw [sub_eq_add_neg]
  exact quot_of_size_add hx (quot_of_size_neg hy)

theorem quot_of_size_mul (hx : QuotOfSize2 N w x) (hy : QuotOfSize2 N' w y) : QuotOfSize2 (N + N') w (x * y) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hx⟩ := hx
  obtain ⟨a', b', ha', hb', hEvalBNe2, hy⟩ := hy
  refine ⟨a * a', b * b', bounded_mul9 ha ha', bounded_mul9 hb hb',
    by rw [map_mul]; exact mul_ne_zero hNonneg6 hEvalBNe2, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy]
  ring

theorem quot_of_size_div (hx : QuotOfSize2 N w x) (hy : QuotOfSize2 N' w y) (h0 : y ≠ 0) :
    QuotOfSize2 (N + N') w (x / y) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hx⟩ := hx
  obtain ⟨a', b', ha', hb', hEvalBNe2, hy⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hy]; exact mul_ne_zero hEvalBNe2 h0
  refine ⟨a * b', b * a', bounded_mul9 ha hb', bounded_mul9 hb ha',
    by rw [map_mul]; exact mul_ne_zero hNonneg6 ha0, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy, div_eq_mul_inv]
  linear_combination (aeval w b * aeval w b' * x) * mul_inv_cancel₀ h0

theorem quot_of_size_sum {β : Type} (s : Finset β) (f : β → K) (h : ∀ j ∈ s, QuotOfSize2 N w (f j)) :
    QuotOfSize2 (s.card * (N + 1)) w (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (quot_of_size_zero : QuotOfSize2 0 w (0 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have hs := quot_of_size_add (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact quot_of_size_mono hs (le_of_eq (by ring))

private theorem quot_of_size_pow (hx : QuotOfSize2 N w x) (k : ℕ) : QuotOfSize2 (k * N) w (x ^ k) := by
  induction k with
  | zero => simpa using (quot_of_size_one : QuotOfSize2 0 w (1 : K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact quot_of_size_mul ih hx

private theorem quot_of_size_prod {β : Type} (s : Finset β) (f : β → K) (g : β → ℕ)
    (h : ∀ j ∈ s, QuotOfSize2 (g j) w (f j)) : QuotOfSize2 (∑ j ∈ s, g j) w (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (quot_of_size_one : QuotOfSize2 0 w (1 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact quot_of_size_mul (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem quot_of_size_aeval_of_quot {σ : Type} {M : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 M P) (u : σ → K)
    (hu : ∀ j, QuotOfSize2 N w (u j)) : QuotOfSize2 (2 ^ M * (M * N + M + 1)) w (aeval u P) := by
  classical
  have hPointwise : ∀ α ∈ P.support, QuotOfSize2 (M * N + M) w (aeval u (monomial α (P.coeff α))) := by
    intro α hα
    rw [aeval_monomial]
    have hc : QuotOfSize2 M w (algebraMap ℤ K (P.coeff α)) := by
      have hC : Bounded2 M (C (P.coeff α) : MvPolynomial ι ℤ) :=
        bounded_C_of_nat_abs_le _ ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs)
          (fun a _ => Nat.zero_le _) hα).trans hP.2)
      simpa [aeval_C] using quot_of_size_aeval_of_bounded (w := w) hC
    have hProdBound : QuotOfSize2 ((∑ j ∈ α.support, α j) * N) w (α.prod fun j e => u j ^ e) := by
      rw [Finset.sum_mul]
      exact quot_of_size_prod _ _ _ fun j _ => quot_of_size_pow (hu j) (α j)
    have hdeg : (∑ j ∈ α.support, α j) ≤ M := (le_totalDegree hα).trans hP.1
    have hle := Nat.mul_le_mul_right N hdeg
    exact quot_of_size_mono (quot_of_size_mul hc hProdBound) (by omega)
  rw [P.as_sum, map_sum]
  exact quot_of_size_mono (quot_of_size_sum _ _ hPointwise) (Nat.mul_le_mul_right _ (support_card_le_two_pow_of_bounded2 hP))

end ArithmeticResults.LogCotangent2.SpecializationStatement
