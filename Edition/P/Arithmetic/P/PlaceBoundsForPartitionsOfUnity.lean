/- Reading edition
Establishes place bounds for powers and products, finds a sufficiently large summand in a
sum equal to one, and proves evaluation formulas for regular functions.
-/

module
public import P.Arithmetic.L.LocalRingsAndPointEvaluation
public import P.Arithmetic.A.ArithmeticReductionStatements

@[expose] public section
namespace ArithmeticCore.Complete2.LocalWeilBoundReduction
open Variety2 ArithmeticCore.V.SchemeSetting2

variable {F : Type} [Field F] [NumberField F]

theorem norm_one2 (hL : ProductFormulaProperties) (w : IndexSet F) : w.norm 1 = 1 := by
  obtain ⟨hmul, -, -, hNormSpec, -⟩ := (hL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (hNormSpec.1 h)
  rw [mul_one] at hmul
  exact mul_left_cancel₀ h0 (hmul.symm.trans (mul_one _).symm)

theorem bound_pow (hL : ProductFormulaProperties) (w : IndexSet F) (N : ℕ+) (e : ℕ) : w.bound (N ^ e) = w.bound N ^ e := by
  induction e with
  | zero => simp [IndexSet.bound, norm_one2 hL w]
  | succ e ih => rw [pow_succ, pow_succ, ((hL F).2.1 w (N ^ e) N).2.1, ih]

theorem bound_le_bound_prod (hL : ProductFormulaProperties) (w : IndexSet F) {ι : Type} [Fintype ι] (N : ι → ℕ+) (i : ι) :
    w.bound (N i) ≤ w.bound (∏ j, N j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

private theorem norm_sum_le_bound_two_pow (hL : ProductFormulaProperties) (w : IndexSet F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have hOneLeBound : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc hOneLeBound)

theorem exists_large_term_of_sum_eq_one (hL : ProductFormulaProperties) (w : IndexSet F) {n : ℕ} (x : Fin n → F)
    (hx : ∑ a, x a = 1) : ∃ a, 1 ≤ w.bound (2 ^ n) * w.norm (x a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hx
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => w.norm (x a)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨a, ?_⟩
  have h := norm_sum_le_bound_two_pow hL w x (w.norm (x a)) ((hL F).1 w (x a) 0).2.2.1 fun b => ha b (Finset.mem_univ b)
  rwa [hx, norm_one2 hL w, ← bound_pow hL w 2 n] at h

omit [NumberField F]
variable {k : Type} [Field k] {V : Variety2 k} [Algebra k F]

theorem value_pow (P : V.RationalPoint2 F) {f : V.K} (hf : IsRegularAt2 P.pt f) (e : ℕ) :
    P.value2 (f ^ e) = P.value2 f ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.value_algebraMap, map_one]
  | succ e ih => rw [pow_succ, pow_succ, P.value_mul7 ((localRing2 P.pt).pow_mem hf e) hf, ih]

theorem value_sum3 (P : V.RationalPoint2 F) {n : ℕ} (f : Fin n → V.K) (hf : ∀ a, IsRegularAt2 P.pt (f a)) :
    P.value2 (∑ a, f a) = ∑ a, P.value2 (f a) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [← map_zero (algebraMap k V.K), P.value_algebraMap, map_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, P.value_add5 (hf 0) ((localRing2 P.pt).sum_mem fun a _ => hf a.succ),
      ih _ fun a => hf a.succ]

end ArithmeticCore.Complete2.LocalWeilBoundReduction
