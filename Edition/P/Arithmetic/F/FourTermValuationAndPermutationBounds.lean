/- Reading edition
Combines valuation comparisons, bounded products, permutation symmetries and differential
estimates for four-term solutions to derive a conditional arithmetic conclusion from local
and multiplicity hypotheses.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace four_term_reduction_of_local_bounds

theorem coord_sup_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    supCoordValuation w (u ∘ π) = supCoordValuation w u := by
  unfold supCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem differential_bound_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) (a b : Fin 4) :
    pp D w (u ∘ π) a b = pp D w u (π a) (π b) := by
  simp only [pp, coord_sup_perm]; rfl

def swapPairs : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem swap_pairs_zero2 : swapPairs 0 = 2 := by decide
theorem swap_pairs_one : swapPairs 1 = 3 := by decide
theorem swap_pairs_two2 : swapPairs 2 = 0 := by decide
theorem swap_pairs_three2 : swapPairs 3 = 1 := by decide

theorem differential_bound_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ ((σ * swapPairs : Perm (Fin 4)) : Fin 4 → Fin 4)) = ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax
  rw [differential_bound_perm, differential_bound_perm, differential_bound_perm, differential_bound_perm]
  simp only [Perm.coe_mul, Function.comp_apply, swap_pairs_zero2, swap_pairs_one, swap_pairs_two2, swap_pairs_three2]
  exact max_comm _ _

theorem log_deriv_div7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ArithmeticCore.DiophantineExamples.logDeriv2 D (x / y) = D x / x - D y / y := by
  unfold ArithmeticCore.DiophantineExamples.logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem solution_log_deriv_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (b : Fin 4) :
    ∑ i, u i * (D (u i) / u i - D (u b) / u b) = 0 := by
  have h1 : ∀ i, u i * (D (u i) / u i - D (u b) / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [mul_sub]
    congr 1
    field_simp [hSolution.ne i]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, hSolution.eq, map_zero,
    zero_mul, sub_zero]

theorem le_max_of_mul_le_max {A B C E e1 e2 hFixThree2 : Γ} (hA : A ≠ 0) (hC : C ≤ A) (hE : E ≤ A)
    (h : A * e1 ≤ max (C * e2) (E * hFixThree2)) :
    A * B * e1 ^ 7 ≤ max (C * B * e2 ^ 7) (E * B * hFixThree2 ^ 7) := by
  have key : ∀ X e : Γ, X ≤ A → A * e1 ≤ X * e → A * B * e1 ^ 7 ≤ X * B * e ^ 7 := by
    intro X e hX h1
    have hpos : (0 : Γ) < A ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ hA)
    have h7 : ∀ Y : Γ, Y ^ 7 = Y ^ 6 * Y := fun Y => pow_succ Y 6
    have hPowIdentA : A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := by
      rw [mul_pow, h7 A]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    have hPowIdentX : B * (X * e) ^ 7 = X ^ 6 * (X * B * e ^ 7) := by
      rw [mul_pow, h7 X]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    apply le_of_mul_le_mul_left _ hpos
    calc A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := hPowIdentA
      _ ≤ B * (X * e) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h1 7)
      _ = X ^ 6 * (X * B * e ^ 7) := hPowIdentX
      _ ≤ A ^ 6 * (X * B * e ^ 7) := mul_le_mul' (pow_le_pow_left' hX 6) le_rfl
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (key C e2 hC h)
  · exact le_max_of_le_right (key E hFixThree2 hE h)

theorem mul_pow_seven_le_max {A B C e1 e2 hFixThree2 : Γ} (hA : A ≤ C) (hB : B ≤ C) (h : e1 ≤ max e2 hFixThree2) :
    A * B * e1 ^ 7 ≤ max (A * C * e2 ^ 7) (C * B * hFixThree2 ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' le_rfl hB) (pow_le_pow_left' h 7))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' hA le_rfl) (pow_le_pow_left' h 7))

theorem solution_seventh_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (a b c d : Fin 4)
    (hcov : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hPb : u a * (D (u a) / u a - D (u b) / u b) + u c * (D (u c) / u c - D (u b) / u b)
      + u d * (D (u d) / u d - D (u b) / u b) = 0)
    (hPa : u b * (D (u b) / u b - D (u a) / u a) + u c * (D (u c) / u c - D (u a) / u a)
      + u d * (D (u d) / u d - D (u a) / u a) = 0) :
    pp D w u a b ≤
      max (max (pp D w u a c) (pp D w u c b)) (max (pp D w u a d) (pp D w u d b)) := by
  have hpp : ∀ x y, pp D w u x y =
      w (u x) * w (u y) * w (D (u x) / u x - D (u y) / u y) ^ 7 / supCoordValuation w u ^ 2 := by
    intro x y
    unfold pp
    rw [log_deriv_div7 D (hSolution.ne x) (hSolution.ne y), map_mul, map_mul, map_pow]
  have hmono : Monotone (fun x : Γ => x / supCoordValuation w u ^ 2) := fun x y h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  have hMaxDiv : ∀ x y : Γ, max (x / supCoordValuation w u ^ 2) (y / supCoordValuation w u ^ 2) = max x y / supCoordValuation w u ^ 2 :=
    fun x y => (hmono.map_max (a := x) (b := y)).symm
  rw [hpp a b, hpp a c, hpp c b, hpp a d, hpp d b, hMaxDiv, hMaxDiv, hMaxDiv]
  apply hmono
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hmax : ∀ i, w (u i) ≤ w (u m) := fun i => by
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    rw [hm] at this
    exact this
  have hNonzero : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hSolution.ne i)
  set va := D (u a) / u a
  set vb := D (u b) / u b
  set logDerivC := D (u c) / u c
  set logDerivD := D (u d) / u d
  rcases hcov m with h | h | h | h <;> rw [h] at hmax
  · have hPtolemyLe : w (u a) * w (va - vb) ≤ max (w (u c) * w (logDerivC - vb)) (w (u d) * w (logDerivD - vb)) := by
      have e : u a * (va - vb) = -(u c * (logDerivC - vb) + u d * (logDerivD - vb)) := by
        linear_combination hPb
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := le_max_of_mul_le_max (B := w (u b)) (hNonzero a) (hmax c) (hmax d) hPtolemyLe
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))
  · have hPtolemyLe : w (u b) * w (vb - va) ≤ max (w (u c) * w (logDerivC - va)) (w (u d) * w (logDerivD - va)) := by
      have e : u b * (vb - va) = -(u c * (logDerivC - va) + u d * (logDerivD - va)) := by
        linear_combination hPa
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := le_max_of_mul_le_max (B := w (u a)) (hNonzero b) (hmax c) (hmax d) hPtolemyLe
    rw [Valuation.map_sub_swap w vb va, Valuation.map_sub_swap w logDerivC va,
      Valuation.map_sub_swap w logDerivD va, mul_comm (w (u b)) (w (u a)),
      mul_comm (w (u c)) (w (u a)), mul_comm (w (u d)) (w (u a))] at this
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
  · have hTriangle : w (va - vb) ≤ max (w (va - logDerivC)) (w (logDerivC - vb)) := by
      have e : va - vb = (va - logDerivC) + (logDerivC - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_left (mul_pow_seven_le_max (hmax a) (hmax b) hTriangle)
  · have hTriangle : w (va - vb) ≤ max (w (va - logDerivD)) (w (logDerivD - vb)) := by
      have e : va - vb = (va - logDerivD) + (logDerivD - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_right (mul_pow_seven_le_max (hmax a) (hmax b) hTriangle)

theorem four_term_local_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (i j : Fin 3)
    (hi : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u)
    (hj : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing j u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u) : i = j := by
  have hsym : ∀ a b, pp D w u b a = pp D w u a b := by
    intro a b
    unfold pp
    rw [log_deriv_div7 D (hSolution.ne b) (hSolution.ne a),
      log_deriv_div7 D (hSolution.ne a) (hSolution.ne b), map_mul, map_mul, map_pow, map_mul,
      map_mul, map_pow, Valuation.map_sub_swap, mul_comm (w (u b))]
  have hdiag : ∀ a, pp D w u a a = 0 := by
    intro a
    unfold pp
    rw [div_self (hSolution.ne a)]
    unfold ArithmeticCore.DiophantineExamples.logDeriv2
    simp
  have hSym01 := hsym 0 1
  have hSym02 := hsym 0 2
  have hSym03 := hsym 0 3
  have hSym13 := hsym 1 3
  have hSym21 := hsym 2 1
  have f32 := hsym 2 3
  have hBound0123 := solution_seventh_power_bound D u hSolution w 0 1 2 3 (by decide)
    (by have h := solution_log_deriv_relation D u hSolution 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := solution_log_deriv_relation D u hSolution 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hBound2301 := solution_seventh_power_bound D u hSolution w 2 3 0 1 (by decide)
    (by have h := solution_log_deriv_relation D u hSolution 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := solution_log_deriv_relation D u hSolution 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hBound0213 := solution_seventh_power_bound D u hSolution w 0 2 1 3 (by decide)
    (by have h := solution_log_deriv_relation D u hSolution 2; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := solution_log_deriv_relation D u hSolution 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hBound1302 := solution_seventh_power_bound D u hSolution w 1 3 0 2 (by decide)
    (by have h := solution_log_deriv_relation D u hSolution 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := solution_log_deriv_relation D u hSolution 1; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hBound0312 := solution_seventh_power_bound D u hSolution w 0 3 1 2 (by decide)
    (by have h := solution_log_deriv_relation D u hSolution 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := solution_log_deriv_relation D u hSolution 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hBound2103 := solution_seventh_power_bound D u hSolution w 2 1 0 3 (by decide)
    (by have h := solution_log_deriv_relation D u hSolution 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := solution_log_deriv_relation D u hSolution 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have hScaleMapNeZero : max (pp D w u 0 1) (pp D w u 2 3) ≤
      max (max (pp D w u 0 2) (pp D w u 1 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans hBound0123 ?_) (le_trans hBound2301 ?_) <;>
      simp only [hSym01, hSym02, hSym03, hSym13, hSym21, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hMaxLe8 : max (pp D w u 0 2) (pp D w u 1 3) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans hBound0213 ?_) (le_trans hBound1302 ?_) <;>
      simp only [hSym01, hSym02, hSym03, hSym13, hSym21, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hMaxLe : max (pp D w u 0 3) (pp D w u 2 1) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 2) (pp D w u 1 3)) := by
    refine max_le (le_trans hBound0312 ?_) (le_trans hBound2103 ?_) <;>
      simp only [hSym01, hSym02, hSym03, hSym13, hSym21, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have hFinCases : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w u ≤ max (max (max (pp D w u 0 1) (pp D w u 2 3))
      (max (pp D w u 0 2) (pp D w u 1 3))) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, b⟩ := c
    rcases hFinCases a with rfl | rfl | rfl | rfl <;> rcases hFinCases b with rfl | rfl | rfl | rfl <;>
      simp only [hdiag, hSym01, hSym02, hSym03, hSym13, hSym21, f32, zero_le, le_max_iff, le_refl, true_or,
        or_true]
  have hPairMaxEq2 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax permutePairing
    rw [differential_bound_perm, differential_bound_perm]
    rfl
  have hn1 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax permutePairing
    rw [differential_bound_perm, differential_bound_perm]
    rfl
  have hn2 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax permutePairing
    rw [differential_bound_perm, differential_bound_perm]
    rfl
  have hc3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl <;>
  first
  | rfl
  | (rw [hPairMaxEq2, hn1, hn2] at * <;> skip
     first
     | exact absurd hep (not_le.mpr (max_lt (max_lt hi hj) (lt_of_le_of_lt hMaxLe (max_lt hi hj))))
     | exact absurd hep (not_le.mpr (max_lt (max_lt hj hi) (lt_of_le_of_lt hMaxLe (max_lt hj hi))))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hi (lt_of_le_of_lt hMaxLe8 (max_lt hi hj))) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hj (lt_of_le_of_lt hMaxLe8 (max_lt hj hi))) hi))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt hScaleMapNeZero (max_lt hi hj)) hi) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt hScaleMapNeZero (max_lt hj hi)) hj) hi)))

theorem le_iff_dim_lt_or_order_ge3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b ≤ secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem lt_iff_dim_lt_or_order_gt4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b < secondaryOrder a) := by
  rw [← not_le, le_iff_dim_lt_or_order_ge3 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (size2 a) (size2 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> linarith

theorem square_step_dim_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {g h : F} (H : S.projectedUnitValuation g < S.projectedUnitValuation h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_dim_lt_or_order_gt4 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.real2, S.real2]; exact lt_irrefl _)

theorem mul_generator_mem_bounded_products {F : Type} [Field F] {L : List F} {N : ℕ} {g x : F}
    (hg : g ∈ boundedLaurentProducts N L) (hx : x ∈ L) (hx0 : x ≠ 0) (k : ℤ) :
    g * x ^ k ∈ boundedLaurentProducts (N + k.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
  refine ⟨(e + Pi.single i k : Fin L.length → ℤ), fun j => ?_, ?_⟩
  · have := he j
    have := abs_nonneg k
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
      have := abs_add_le (e j) k
      push_cast; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]; push_cast; linarith
  · have h1 : ∀ j, L.get j ^ ((e + Pi.single i k : Fin L.length → ℤ) j) =
        L.get j ^ e j * L.get j ^ ((Pi.single i k : Fin L.length → ℤ) j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply]; exact zpow_add₀ hx0 _ _
      · simp [Pi.single_eq_of_ne hj]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp

theorem inv_mem_bounded_products3 {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ boundedLaurentProducts N L) : g⁻¹ ∈ boundedLaurentProducts N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun j => by simpa using he j, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem bounded_products_mono2 {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {g : F}
    (hg : g ∈ boundedLaurentProducts N L) : g ∈ boundedLaurentProducts M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by exact_mod_cast h), rfl⟩

theorem transfer_bounded_products {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d, d', e⟩ := e
      exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem local_derivative_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4) :
    pp D w u c d < pp D w u a b ↔
      w (u c * u d * logDeriv2 D (u c / u d) ^ 7) < w (u a * u b * logDeriv2 D (u a / u b) ^ 7) := by
  have hn : supCoordValuation w u ≠ 0 := by
    have h0 : w (u 0) ≤ supCoordValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu 0))) h0)
  unfold pp
  exact div_lt_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hn))

theorem nonzero_coord_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (v v' : Valuation F Γ)
    (hT : ∀ a b c d : Fin 4, u a * u b * logDeriv2 D (u a / u b) ^ 7 ≠ 0 →
      v (u c * u d * logDeriv2 D (u c / u d) ^ 7) < v (u a * u b * logDeriv2 D (u a / u b) ^ 7) →
      v' (u c * u d * logDeriv2 D (u c / u d) ^ 7) < v' (u a * u b * logDeriv2 D (u a / u b) ^ 7))
    (i : Fin 3) (h : ArithmeticCore.DiophantineExamples.pairValuationMax D v (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D v u) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D v' (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D v' u := by
  obtain ⟨maxPair, -, hab⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D v u c.1 c.2)
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D v u = pp D v u maxPair.1 maxPair.2 := hab
  have key : ∀ c d, pp D v u c d < ArithmeticCore.DiophantineExamples.pairValuationSup D v u →
      pp D v' u c d < ArithmeticCore.DiophantineExamples.pairValuationSup D v' u := by
    intro c d hcd
    rw [hep] at hcd
    have hX : u maxPair.1 * u maxPair.2 * logDeriv2 D (u maxPair.1 / u maxPair.2) ^ 7 ≠ 0 := by
      intro h0
      have : pp D v u maxPair.1 maxPair.2 = 0 := by simp [pp, h0]
      rw [this] at hcd
      exact not_lt_zero hcd
    refine lt_of_lt_of_le ((local_derivative_comparison D v' u hu _ _ c d).2
      (hT _ _ c d hX ((local_derivative_comparison D v u hu _ _ c d).1 hcd))) ?_
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D v' u c.1 c.2) (Finset.mem_univ maxPair)
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax at h ⊢
  unfold permutePairing at h ⊢
  rw [differential_bound_perm, differential_bound_perm] at h ⊢
  exact max_lt (key _ _ (lt_of_le_of_lt (le_max_left _ _) h))
    (key _ _ (lt_of_le_of_lt (le_max_right _ _) h))

theorem quadratic_form_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4)
    (hab : logDeriv2 D (u a / u b) ≠ 0) (hcd : logDeriv2 D (u c / u d) ≠ 0) :
    u a * u b * logDeriv2 D (u a / u b) ^ 7 / (u c * u d * logDeriv2 D (u c / u d) ^ 7) ∈ extendedComparisonSet D δ q u := by
  have hu' : ∀ a, u a ∈ comparisonList D δ u := fun a => by
    simp only [comparisonList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  have hom : ∀ a b, logDeriv2 D (u a / u b) ∈ comparisonList D δ u := fun a b => by
    simp only [comparisonList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inr ⟨a, Or.inl (Or.inr ⟨b, rfl⟩)⟩)
  have hL : ∀ {x : F}, x ∈ comparisonList D δ u → x ∈ comparisonList D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ) :=
    fun h => List.mem_append_left _ h
  have h1 : (1 : F) ∈ boundedLaurentProducts 0 (comparisonList D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) :=
    ⟨0, fun _ => by simp, by simp⟩
  have hm := mul_generator_mem_bounded_products (mul_generator_mem_bounded_products (mul_generator_mem_bounded_products
    (mul_generator_mem_bounded_products (mul_generator_mem_bounded_products (mul_generator_mem_bounded_products h1
      (hL (hu' a)) (hu a) 1) (hL (hu' b)) (hu b) 1) (hL (hom a b)) hab 7)
      (hL (hu' c)) (hu c) (-1)) (hL (hu' d)) (hu d) (-1)) (hL (hom c d)) hcd (-7)
  have he : u a * u b * logDeriv2 D (u a / u b) ^ 7 / (u c * u d * logDeriv2 D (u c / u d) ^ 7) =
      1 * u a ^ (1 : ℤ) * u b ^ (1 : ℤ) * logDeriv2 D (u a / u b) ^ (7 : ℤ) * u c ^ (-1 : ℤ) *
        u d ^ (-1 : ℤ) * logDeriv2 D (u c / u d) ^ (-7 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    ring
  rw [he]
  exact bounded_products_mono2 (by norm_num) hm

theorem log_deriv_coord_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (B : Set F) (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') (a b c d : Fin 4)
    (hX : u a * u b * logDeriv2 D (u a / u b) ^ 7 ≠ 0)
    (hlt : (C.S e.1).w e.2 (u c * u d * logDeriv2 D (u c / u d) ^ 7) <
      (C.S e.1).w e.2 (u a * u b * logDeriv2 D (u a / u b) ^ 7)) :
    (C.S e'.1).w e'.2 (u c * u d * logDeriv2 D (u c / u d) ^ 7) <
      (C.S e'.1).w e'.2 (u a * u b * logDeriv2 D (u a / u b) ^ 7) := by
  set v := (C.S e.1).w e.2
  set v' := (C.S e'.1).w e'.2
  have hX' : v' (u a * u b * logDeriv2 D (u a / u b) ^ 7) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  by_cases hY : u c * u d * logDeriv2 D (u c / u d) ^ 7 = 0
  · rw [hY, map_zero]
    exact zero_lt_iff.2 hX'
  have hab : logDeriv2 D (u a / u b) ≠ 0 := fun h => hX (by simp [h])
  have hcd : logDeriv2 D (u c / u d) ≠ 0 := fun h => hY (by simp [h])
  have hmem := quadratic_form_ratio_identity D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hu a b c d hab hcd
  obtain ⟨-, -, len, -, hE⟩ := C.edge e e' he
  have hiff := (hE _ hmem).2.2
  have hYNeZero7 : 0 < v (u c * u d * logDeriv2 D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  have hPos2 : 0 < v' (u c * u d * logDeriv2 D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  rw [map_div₀, map_div₀, div_le_one₀ hYNeZero7, div_le_one₀ hPos2] at hiff
  exact not_le.1 fun h => (not_le.2 hlt) (hiff.2 h)

theorem solution_differential_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (B : Set F) (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    (hdisj : ∀ (w : Valuation F Γ) (i j : Fin 3), ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u →
      ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing j u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u → i = j)
    (hDataZ : ∀ x, HasSubmaximalPairing D (C.S x).projectedUnitValuation u) :
    ∃ i : Fin 3, ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u := by
  have hu := hSolution.ne
  obtain ⟨i, hi⟩ := hDataZ C.root
  have dir : ∀ (x : C.V) (d : (C.S x).Dir) (k : Fin 3),
      ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (permutePairing k u) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u →
      ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S x).w d) (permutePairing k u) < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S x).w d) u :=
    fun x d k => nonzero_coord_ratio_identity D u hu _ _
      (fun _ _ _ _ _ h => square_step_dim_bound (C.S x) d h) k
  refine ⟨i, fun y => transfer_bounded_products C
    (fun x => ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u) ?_ hi y⟩
  intro e e' he hP
  obtain ⟨j, hj⟩ := hDataZ e'.1
  have h2 := nonzero_coord_ratio_identity D u hu _ _
    (fun a b c d hX h => log_deriv_coord_relation D u hu B C e e' he a b c d hX h) i (dir e.1 e.2 i hP)
  obtain rfl := hdisj _ i j h2 (dir e'.1 e'.2 j hj)
  exact hj

theorem value_le_iff_dim_or_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b ≤ secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem value_lt_iff_dim_or_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b < secondaryOrder a) := by
  rw [← not_le, value_le_iff_dim_or_order hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (size2 a) (size2 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem square_step_direction_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {g h : F}
    (H : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [value_lt_iff_dim_or_order (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.real2, S.real2]; exact lt_irrefl _)

theorem matched_solution_direction_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  exists_nondegenerate_index := have ⟨i, j, h⟩ := s.exists_nondegenerate_index; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem transfer_generator_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem transfer_direction_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    {u : Fin 4 → F} (s : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B) (x : C.V) :
    Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.exists_nondegenerate_index
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  transfer_generator_bounds C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem nu_perm_formula {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    nu2 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold nu2
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem le_of_zero_orders_and_dim_eq {X N Y : Γ} (hX : secondaryOrder X = 0) (hY : secondaryOrder Y = 0) (hl : size2 X = size2 N)
    (hN : N ≤ Y) (hX3 : X ≠ 0 → N ≠ 0) : X ≤ Y := by
  rcases eq_or_ne X 0 with rfl | hDiagZero2
  · exact zero_le
  have hMaxNe12 := hX3 hDiagZero2
  have hYNeZero7 : Y ≠ 0 := fun h => hMaxNe12 (le_antisymm (h ▸ hN) zero_le)
  have h1 : size2 N ≤ size2 Y := by
    rcases (value_le_iff_dim_or_order hMaxNe12 hYNeZero7).1 hN with c | ⟨c, -⟩
    exacts [c.le, c.le]
  rcases (hl ▸ h1).lt_or_eq with c | c
  · exact (value_le_iff_dim_or_order hDiagZero2 hYNeZero7).2 (.inl c)
  · exact (value_le_iff_dim_or_order hDiagZero2 hYNeZero7).2 (.inr ⟨c, by rw [hX, hY]⟩)

theorem local_bounds_of_general_hypotheses (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) :
    ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u := by
  intro x
  obtain ⟨t, ht, -, -⟩ := C.localSpec x
  have h2 : (C.S x).projectedUnitValuation 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, hFrobWitness⟩ := hG.1.1.1 K F D u hSolution (C.S x).projectedUnitValuation (C.S x).δ0 t h2 (C.S x).generatorPencil2 ht.1
  refine ⟨q0, hFrobWitness, fun σ E hE => ?_⟩
  obtain ⟨hRadiusNeZero2, hRes4, -⟩ := hG.1.2.1 K F D u hSolution (C.S x).projectedUnitValuation (C.S x).δ0 q0 h2 (C.S x).generatorPencil2 hFrobWitness
  obtain ⟨d⟩ := transfer_direction_estimate C hSolution hB x
  have hWLtOne2 : (C.S x).w d 2 < 1 := by
    have := square_step_direction_bound (C.S x) d (g := 2) (h := 1) (by simpa using h2)
    simpa using this
  have hex := (hG.1.2.2.2.1 K F D u hSolution ((C.S x).w d) ((C.S x).δ d) (C.q x d) hWLtOne2
    ((C.S x).ap d) (C.frob x d)).1 (σ 0)
  have hex' : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsAdmissibleAuxiliaryValue D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h1, h2⟩ := hex
    exact ⟨⟨τ, E'⟩, h1, h2⟩
  obtain ⟨Y, hYNeZero7, hYSpec24, hYWitness⟩ := ((hT.2 x).2 (σ 0) d).2 (Set.notMem_empty _)
  have hEval : to_absolute_value_apply D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0) =
      nu2 ((C.S x).w d) (u ∘ hex'.choose.1) hex'.choose.2 := by
    unfold to_absolute_value_apply; rw [dif_pos hex']
  set c := hex'.choose with hcEq
  have hc : c.1 0 = σ 0 ∧ IsAdmissibleAuxiliaryValue D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 :=
    hex'.choose_spec
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
    funext i; simp
  have hRes6 := hG.1.2.2.2.2.1 K F D (u ∘ σ) (matched_solution_direction_estimate hSolution σ) (C.S x) q0 (C.q x)
    ⟨t, ht⟩ hFrobWitness (C.frob x) d (σ⁻¹ * c.1) E c.2 (by simp [Perm.mul_apply, hc.1]) hE
    (hcomp ▸ hc.2)
  rw [hRes4 σ] at hRes6
  have hX : nu2 (C.S x).projectedUnitValuation (u ∘ σ) c.2 ≤ Y := by
    have e1 : nu2 (C.S x).projectedUnitValuation (u ∘ σ) c.2 = nu2 (C.S x).projectedUnitValuation (u ∘ c.1) c.2 := by
      rw [nu_perm_formula, nu_perm_formula, hc.1]
    rw [e1]
    refine le_of_zero_orders_and_dim_eq (N := to_absolute_value_apply D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0))
      ?_ hYNeZero7 ?_ hYSpec24 ?_
    · unfold nu2; rw [← map_pow]; exact (C.S x).real2 _
    · rw [hEval]; unfold nu2; rw [← map_pow, ← map_pow, (C.S x).size]
    · rw [hEval]; unfold nu2; rw [← map_pow, ← map_pow]
      intro h h'
      exact h ((map_eq_zero _).2 ((map_eq_zero _).1 h'))
  have hlt : (C.S x).projectedUnitValuation 2 ^ 49 * pairingGrowth D (C.S x).projectedUnitValuation (C.S x).δ0 u <
      pairingGrowth D (C.S x).projectedUnitValuation (C.S x).δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.2 hRadiusNeZero2) (pow_lt_one₀ zero_le h2 (by norm_num))
  have hSplit35 : (C.S x).projectedUnitValuation E ≤ (C.S x).projectedUnitValuation (E - c.2) ∨ (C.S x).projectedUnitValuation E ≤ (C.S x).projectedUnitValuation c.2 := by
    have := (C.S x).projectedUnitValuation.map_add (E - c.2) c.2
    rw [sub_add_cancel] at this
    exact le_max_iff.1 this
  rw [nu_perm_formula] at hRes6 hX ⊢
  rcases hSplit35 with h | h
  · exact lt_of_le_of_lt (le_trans (by gcongr) hRes6) hlt
  · exact lt_of_le_of_lt (le_trans (by gcongr) hX) hYWitness

theorem pointwise_bound_of_finsum_zero {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (n : ℤ) (a : ι) (h : ∀ d, d ≠ a → n ∣ f d) : n ∣ f a := by
  have hsub : Function.support f ⊆ ↑(insert a hfin.toFinset) := by
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self a _)] at hsum
  have hDvdSum : n ∣ ∑ d ∈ (insert a hfin.toFinset).erase a, f d :=
    Finset.dvd_sum fun d hd => h d (Finset.ne_of_mem_erase hd)
  have h0 : n ∣ f a + ∑ d ∈ (insert a hfin.toFinset).erase a, f d := by rw [hsum]; exact dvd_zero n
  exact (dvd_add_left hDvdSum).mp h0

theorem transfer_finsum_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (B : Set F) (T : (F → F) → (F → F) → Set F) (C : SquareStepGraph D B T) (g : F)
    (hg : ∀ x d, g ∈ T ((C.S x).δ d) (C.q x d)) (n : ℤ) (DirProperty : (Σ x, (C.S x).Dir) → Prop)
    (hPropagateOtherDirs : ∀ e e', C.Edge e e' → e.2 ∉ C.excludedDirs e.1 → DirProperty e → ∀ d, d ≠ e'.2 → DirProperty ⟨e'.1, d⟩)
    (hLeafDvd : ∀ e, (¬ ∃ e', C.Edge e e') → DirProperty e → n ∣ secondaryOrder ((C.S e.1).w e.2 g)) :
    ∀ e, e.2 ∉ C.excludedDirs e.1 → DirProperty e → n ∣ secondaryOrder ((C.S e.1).w e.2 g) := by
  suffices H : ∀ m, ∀ e : (Σ x, (C.S x).Dir), C.height e.1 = m → e.2 ∉ C.excludedDirs e.1 → DirProperty e →
      n ∣ secondaryOrder ((C.S e.1).w e.2 g) from fun e => H _ e rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hm he hP
  by_cases hE : ∃ e', C.Edge e e'
  · obtain ⟨e', hee'⟩ := hE
    rcases C.side e e' hee' with hx | ⟨hEdgeEq, hlt⟩
    · exact absurd hx he
    obtain ⟨-, -, len, -, hOrderZero19⟩ := C.edge e e' hee'
    have h1 := (hOrderZero19 g (hg e.1 e.2)).1
    have hd : n ∣ secondaryOrder ((C.S e'.1).w e'.2 g) := by
      refine pointwise_bound_of_finsum_zero (fun d => secondaryOrder ((C.S e'.1).w d g)) ((C.S e'.1).fin g)
        ((C.S e'.1).sum g) n e'.2 fun d hd => ?_
      refine ih (C.height e'.1) (hm ▸ hlt) ⟨e'.1, d⟩ rfl ?_ (hPropagateOtherDirs e e' hee' he hP d hd)
      show d ∉ C.excludedDirs e'.1
      rw [hEdgeEq, Set.mem_singleton_iff]
      exact hd
    have h2 : secondaryOrder ((C.S e.1).w e.2 g) = -secondaryOrder ((C.S e'.1).w e'.2 g) := by rw [h1]; ring
    rw [h2]
    exact (dvd_neg).mpr hd
  · exact hLeafDvd e hE hP

def permutedLocalCondition (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : Prop :=
  w (u (σ 0)) = w (u (σ 1)) ∧ w (u (σ 0)) < supCoordValuation w u ∧
    ∀ c : K, ¬ w (u (σ 0) / u (σ 1) - algebraMap K F c) < 1

namespace four_term_bound_of_local_hypotheses

theorem lex_le_iff_dim_or_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b ≤ secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem lex_lt_iff_dim_or_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b < secondaryOrder a) := by
  rw [← not_le, lex_le_iff_dim_or_order hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (size2 a) (size2 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem div_mem_bounded_products2 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F}
    (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem coord_mem_cone_generators {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u := by
  unfold ArithmeticCore.DiophantineExamples.comparisonList
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem quadratic_form_coord_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) : u a / u b ∈ extendedComparisonSet D δ q u :=
  div_mem_bounded_products2 (by norm_num) (List.mem_append_left _ (coord_mem_cone_generators D δ u a))
    (List.mem_append_left _ (coord_mem_cone_generators D δ u b)) (hu b)

theorem direction_dim_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) {g h : F} (H : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lex_lt_iff_dim_or_order (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.real2, S.real2]; exact lt_irrefl _)

theorem direction_order_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.projectedUnitValuation g ≤ S.projectedUnitValuation h :=
  not_lt.1 fun c => absurd H (not_le.2 (direction_dim_comparison S d c))

theorem transfer_cone_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem matched_solution_cone_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (s : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  exists_nondegenerate_index := have ⟨i, j, h⟩ := s.exists_nondegenerate_index; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem deriv_inv_ratio_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (h : D (b / a) = 0) : D (a / b) = 0 := by
  rw [← inv_div, Derivation.leibniz_inv, h]; simp

theorem global_bound_of_local_estimates (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hl : AuxiliaryValuesBelowRadius D w δ q u) (σ : Perm (Fin 4))
    (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) < pairMaxRatio w (u ∘ σ) ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) ∧
      (¬ LocalConfiguration D w (u ∘ σ) → pairMaxRatio w (u ∘ σ) < 1) := by
  have hPermutedSolution := matched_solution_cone_bound hSolution σ
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [differential_bound_perm]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w (u ∘ σ) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [differential_bound_perm] using h
  have hS := hG.1.2.1 K F D u hSolution w δ q hw hap hq
  have hActiveBounded2 : ArithmeticCore.DiophantineExamples.AuxiliaryValuesBelowRadius D w δ q (u ∘ σ) := fun σ' E h => by
    rw [hS.2.1 σ]
    exact hl (σ * σ') E h
  obtain ⟨h1, h2, -⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) hPermutedSolution w δ q hw hap hq hActiveBounded2 (by rw [hep]; exact hz)
  exact ⟨h1, fun hn => (h2 hn).1⟩

theorem permuted_solution_bound (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (w : Valuation F Γ)
    (hN : ¬ LocalConfiguration D w v → pairMaxRatio w v < 1) (h0 : w (v 0) = supCoordValuation w v) (h1 : w (v 1) = supCoordValuation w v) :
    ∃ c : K, w (v 0 / v 1 - algebraMap K F c) < 1 := by
  have hv1 : v 1 ≠ 0 := hSolution.ne 1
  have hA : supCoordValuation w v ≠ 0 := by rw [← h1]; exact (Valuation.ne_zero_iff w).2 hv1
  have key : w (v 0 + v 1) < w (v 1) := by
    by_cases hn : LocalConfiguration D w v
    · exact hn.2.1
    have hs := hN hn
    have hM : max (w (v 2)) (w (v 3)) < supCoordValuation w v := by
      by_contra hc
      rw [not_lt] at hc
      apply (lt_irrefl (1 : Γ))
      have : pairMaxRatio w v = 1 := by
        unfold pairMaxRatio
        rw [h0, h1, max_self, min_eq_left hc, div_self hA]
      rwa [this] at hs
    have hsum : v 0 + v 1 = -(v 2 + v 3) := by
      have := hSolution.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    rw [hsum, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add w _ _) hM
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, sub_neg_eq_add, div_add_one hv1, Valuation.map_div]
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hv1
  rw [div_lt_one₀ (zero_lt_iff.2 hw1)]
  exact key

theorem eq_one_of_dim_order_zero8 {a : Γ} (ha : a ≠ 0) (hl : size2 a = 0) (ho : secondaryOrder a = 0) :
    a = 1 := by
  have h1 : (1 : Γ) ≠ 0 := one_ne_zero
  have l1 : size2 (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [size2] <;> rfl
  have hOrderOne : secondaryOrder (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [secondaryOrder] <;> rfl
  apply le_antisymm
  · rw [lex_le_iff_dim_or_order ha h1]; exact .inr ⟨by rw [hl, l1], by rw [ho, hOrderOne]⟩
  · rw [lex_le_iff_dim_or_order h1 ha]; exact .inr ⟨by rw [hl, l1], by rw [ho, hOrderOne]⟩

theorem square_step_value_comparison2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hh : h ≠ 0) (he : S.projectedUnitValuation g = S.projectedUnitValuation h)
    (hc : ∃ c : K, S.projectedUnitValuation (g / h - algebraMap K F c) < 1) (d : S.Dir) : S.w d g = S.w d h := by
  obtain ⟨c, hc⟩ := hc
  have hValNe28 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hr : S.projectedUnitValuation (g / h) = 1 := by rw [Valuation.map_div, he, div_self hValNe28]
  have hc1 : S.projectedUnitValuation (algebraMap K F c) = 1 := by
    have e : algebraMap K F c = g / h - (g / h - algebraMap K F c) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hr]; exact hc), hr]
  have hcd : S.w d (algebraMap K F c) = 1 := by
    have hNonzero : algebraMap K F c ≠ 0 := by
      rw [← Valuation.ne_zero_iff S.projectedUnitValuation, hc1]; exact one_ne_zero
    refine eq_one_of_dim_order_zero8 ((Valuation.ne_zero_iff _).2 hNonzero) ?_ (S.const d c)
    rw [S.size, hc1, ← WithZero.coe_one]; simp [size2] <;> rfl
  have hWLtOne : S.w d (g / h - algebraMap K F c) < 1 := by
    have := direction_dim_comparison S d (g := g / h - algebraMap K F c) (h := 1)
      (by rw [map_one]; exact hc)
    rwa [map_one] at this
  have hrd : S.w d (g / h) = 1 := by
    have e : g / h = (g / h - algebraMap K F c) + algebraMap K F c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hcd]; exact hWLtOne), hcd]
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hh)] at hrd
  exact hrd

theorem square_step_dim_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.projectedUnitValuation g = S.projectedUnitValuation h → ∃ c : K, S.projectedUnitValuation (g / h - algebraMap K F c) < 1)
    (H : S.projectedUnitValuation g ≤ S.projectedUnitValuation h) (d : S.Dir) : S.w d g ≤ S.w d h :=
  H.lt_or_eq.elim (fun l => (direction_dim_comparison S d l).le)
    (fun e => (square_step_value_comparison2 S hh e (hc e) d).le)

theorem square_step_order_comparison2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.projectedUnitValuation g = S.projectedUnitValuation h → ∃ c : K, S.projectedUnitValuation (g / h - algebraMap K F c) < 1)
    (H : S.projectedUnitValuation h ≤ S.projectedUnitValuation g) (d : S.Dir) : S.w d h ≤ S.w d g :=
  H.lt_or_eq.elim (fun l => (direction_dim_comparison S d l).le)
    (fun e => (square_step_value_comparison2 S hh e.symm (hc e.symm) d).ge)

theorem solution_coord_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) {B : Set F}
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (i j : Fin 4) (e e' : Σ x, (C.S x).Dir)
    (he : C.Edge e e') (H : (C.S e.1).w e.2 (u i) ≤ (C.S e.1).w e.2 (u j)) :
    (C.S e'.1).w e'.2 (u i) ≤ (C.S e'.1).w e'.2 (u j) := by
  have hm := quadratic_form_coord_bound D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hSolution.ne i j
  obtain ⟨-, -, len, -, hg⟩ := C.edge e e' he
  have key := (hg (u i / u j) hm).2.2
  have h0 : ∀ (v : Valuation F Γ), 0 < v (u j) := fun v =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hSolution.ne j))
  rw [Valuation.map_div, Valuation.map_div, div_le_one₀ (h0 _), div_le_one₀ (h0 _)] at key
  exact key.1 H

theorem solution_ratio_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (B : Set F) (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    (a b : Fin 4)
    (hc : ∀ x, (C.S x).projectedUnitValuation (u a) = (C.S x).projectedUnitValuation (u b) →
      ∃ c : K, (C.S x).projectedUnitValuation (u a / u b - algebraMap K F c) < 1) :
    (∀ x d, (C.S x).w d (u a) ≤ (C.S x).w d (u b)) ∨ (∀ x d, (C.S x).w d (u b) ≤ (C.S x).w d (u a)) := by
  have hb : u b ≠ 0 := hSolution.ne b
  have ha : u a ≠ 0 := hSolution.ne a
  rcases le_total ((C.S C.root).projectedUnitValuation (u a)) ((C.S C.root).projectedUnitValuation (u b)) with h0 | h0
  · left
    have hP : ∀ x, (C.S x).projectedUnitValuation (u a) ≤ (C.S x).projectedUnitValuation (u b) := fun y =>
      transfer_cone_estimate C (fun x => (C.S x).projectedUnitValuation (u a) ≤ (C.S x).projectedUnitValuation (u b))
        (fun e e' he hx => direction_order_comparison (C.S e'.1) e'.2
          (solution_coord_nonzero u hSolution C a b e e' he
            (square_step_dim_comparison (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => square_step_dim_comparison (C.S x) hb (hc x) (hP x) d
  · right
    have hP : ∀ x, (C.S x).projectedUnitValuation (u b) ≤ (C.S x).projectedUnitValuation (u a) := fun y =>
      transfer_cone_estimate C (fun x => (C.S x).projectedUnitValuation (u b) ≤ (C.S x).projectedUnitValuation (u a))
        (fun e e' he hx => direction_order_comparison (C.S e'.1) e'.2
          (solution_coord_nonzero u hSolution C b a e e' he
            (square_step_order_comparison2 (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => square_step_order_comparison2 (C.S x) hb (hc x) (hP x) d

theorem solution_pair_derivative_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v)
    (hRatioDerivZero : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    D (v i / (v 0 + v 1)) = 0 := by
  have h1 : v 1 ≠ 0 := hSolution.ne 1
  have hSumNe8 : v 0 + v 1 ≠ 0 := hSolution.off 0 1 (by decide)
  have hA : D ((v 0 + v 1) / v 1) = 0 := by
    rw [add_div, div_self h1, map_add, hRatioDerivZero, Derivation.map_one_eq_zero, add_zero]
  have hA' : D (v 1 / (v 0 + v 1)) = 0 := deriv_inv_ratio_eq_zero D hA
  rcases hi with rfl | rfl
  · have e : v 0 / (v 0 + v 1) = v 0 / v 1 * (v 1 / (v 0 + v 1)) := by field_simp
    rw [e, Derivation.leibniz, hRatioDerivZero, hA']
    simp
  · exact hA'

theorem solution_pair_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v)
    (hRatioDerivZero : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    (v 0 + v 1) * logDeriv2 D (v i / v 3) = -(v 2 * logDeriv2 D (v 2 / v 3)) ∧
      (v 0 + v 1) * logDeriv2 D (v i / v 2) = v 3 * logDeriv2 D (v 2 / v 3) := by
  have hNonzero := hSolution.ne
  have hSumNe8 : v 0 + v 1 ≠ 0 := hSolution.off 0 1 (by decide)
  have hVINe : v i ≠ 0 := hNonzero i
  have h2 : v 2 ≠ 0 := hNonzero 2
  have h3 : v 3 ≠ 0 := hNonzero 3
  have hc := solution_pair_derivative_relation D v hSolution hRatioDerivZero i hi
  have hsum : v 0 + v 1 = -(v 2 + v 3) := by
    have := hSolution.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hD : ∀ j, v j ≠ 0 → D (v i / v j) = v i / (v 0 + v 1) * D ((v 0 + v 1) / v j) := by
    intro j hj
    have e : v i / v j = v i / (v 0 + v 1) * ((v 0 + v 1) / v j) := by field_simp
    rw [e, Derivation.leibniz, hc, smul_eq_mul, smul_eq_mul]
    ring
  have hDerivEq3 : D ((v 0 + v 1) / v 3) = -D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hDerivEq2 : D ((v 0 + v 1) / v 2) = (v 3 / v 2) ^ 2 * D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 2 = -(v 2 / v 3)⁻¹ - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_inv,
      smul_eq_mul, inv_div]
    ring
  unfold logDeriv2
  constructor
  · rw [hD 3 h3, hDerivEq3]
    field_simp
  · rw [hD 2 h2, hDerivEq2]
    field_simp

theorem scaled_product_comparison {s X Y Z O P A N : Γ} (hA : A ≠ 0) (hProductEq11 : A * O = Z * P)
    (hs1 : s ≤ 1) (hs : s * X ≤ A) (hDataZ : Z ≤ A) :
    s ^ 2 * (X * Y * O ^ 7 / N ^ 2) ≤ Y * Z * P ^ 7 / N ^ 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h7 : A ^ 7 ≠ 0 := pow_ne_zero 7 hA
  have hPow7Eq : A ^ 7 * O ^ 7 = Z ^ 7 * P ^ 7 := by rw [← mul_pow, ← mul_pow, hProductEq11]
  have hZPow : Z ^ 7 = Z ^ 6 * Z := pow_succ Z 6
  have hAPow : A ^ 7 = A * A ^ 6 := pow_succ' A 6
  have e1 : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by
    calc s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s ^ 2 * X * Y * (A ^ 7 * O ^ 7) := by ac_rfl
      _ = s ^ 2 * X * Y * (Z ^ 7 * P ^ 7) := by rw [hPow7Eq]
      _ = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by rw [hZPow, sq]; ac_rfl
  have hle : s * (s * X) * Z ^ 6 ≤ A ^ 7 := by
    rw [hAPow]
    calc s * (s * X) * Z ^ 6 ≤ 1 * A * A ^ 6 :=
          mul_le_mul' (mul_le_mul' hs1 hs) (pow_le_pow_left' hDataZ 6)
      _ = A * A ^ 6 := by rw [one_mul]
  have H : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 ≤ Y * Z * P ^ 7 * A ^ 7 := by
    rw [e1, mul_comm (Y * Z * P ^ 7)]
    exact mul_le_mul_left hle _
  calc s ^ 2 * (X * Y * O ^ 7) = s ^ 2 * (X * Y * O ^ 7) * A ^ 7 * (A ^ 7)⁻¹ :=
        (mul_inv_cancel_right₀ h7 _).symm
    _ ≤ Y * Z * P ^ 7 * A ^ 7 * (A ^ 7)⁻¹ := mul_le_mul_left H _
    _ = Y * Z * P ^ 7 := mul_inv_cancel_right₀ h7 _

theorem solution_scaled_product_bound (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (w : Valuation F Γ) (hRatioDerivZero : D (v 0 / v 1) = 0)
    (h3 : w (v 3) ≤ w (v 0 + v 1)) (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    pairMaxRatio w v ^ 2 * pp D w v i j ≤ pp D w v 2 3 := by
  have hNonzero := hSolution.ne
  have hSumNe8 : v 0 + v 1 ≠ 0 := hSolution.off 0 1 (by decide)
  have hValNeZero17 : w (v 0 + v 1) ≠ 0 := (map_ne_zero w).2 hSumNe8
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := hSolution.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h2 : w (v 2) ≤ w (v 0 + v 1) := by
    rw [hsum]
    exact (Valuation.map_sub w _ _).trans (max_le (by rw [Valuation.map_neg]) h3)
  have hnA : ∀ k, w (v k) ≤ supCoordValuation w v := fun k =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k)
  have hNormNe : supCoordValuation w v ≠ 0 := fun h =>
    (map_ne_zero w).2 (hNonzero 0) (le_antisymm (h ▸ hnA 0) zero_le)
  have hDegBound55 : pairMaxRatio w v ≤ 1 ∧ pairMaxRatio w v * w (v i) ≤ w (v 0 + v 1) := by
    unfold pairMaxRatio
    have hm1 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ supCoordValuation w v :=
      (min_le_left _ _).trans (max_le (hnA 0) (hnA 1))
    have hMinLe : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ w (v 0 + v 1) :=
      (min_le_right _ _).trans (max_le h2 h3)
    constructor
    · rw [div_eq_mul_inv, ← mul_inv_cancel₀ hNormNe]
      exact mul_le_mul_left hm1 _
    · rw [div_eq_mul_inv, mul_assoc]
      calc _ ≤ min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) *
            (supCoordValuation w v * (supCoordValuation w v)⁻¹) := by
            rw [mul_comm (supCoordValuation w v)⁻¹]
            exact mul_le_mul_right (mul_le_mul_left (hnA i) _) _
        _ ≤ w (v 0 + v 1) := by rw [mul_inv_cancel₀ hNormNe, mul_one]; exact hMinLe
  obtain ⟨hRatio1, hRatio2⟩ := solution_pair_ratio_identity D v hSolution hRatioDerivZero i hi
  unfold pp
  simp only [map_mul, map_pow]
  rcases hj with rfl | rfl
  · exact scaled_product_comparison hValNeZero17 (by rw [← map_mul, ← map_mul, hRatio2]) hDegBound55.1 hDegBound55.2 h3
  · rw [mul_comm (w (v 2)) (w (v 3))]
    exact scaled_product_comparison hValNeZero17 (by rw [← map_mul, ← map_mul, hRatio1, Valuation.map_neg])
      hDegBound55.1 hDegBound55.2 h2

theorem local_pair_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w v j i = ArithmeticCore.DiophantineExamples.pp D w v i j := by
  unfold ArithmeticCore.DiophantineExamples.pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  have hom : ArithmeticCore.DiophantineExamples.logDeriv2 D ((v i / v j)⁻¹) = - ArithmeticCore.DiophantineExamples.logDeriv2 D (v i / v j) := by
    unfold ArithmeticCore.DiophantineExamples.logDeriv2
    rw [Derivation.leibniz_inv, smul_eq_mul]
    by_cases hg : v i / v j = 0
    · simp [hg]
    · field_simp
  rw [h, hom, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j) (v i)]

theorem local_scaled_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (h : D (v i / v j) = 0) : ArithmeticCore.DiophantineExamples.pp D w v i j = 0 := by
  unfold ArithmeticCore.DiophantineExamples.pp ArithmeticCore.DiophantineExamples.logDeriv2
  simp [h]

theorem solution_pair_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (w : Valuation F Γ) (hRatioDerivZero : D (v 0 / v 1) = 0)
    (hCrossPairBound : w (v 3) ≤ w (v 0 + v 1) → ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      pairMaxRatio w v ^ 2 * pp D w v i j ≤ pp D w v 2 3)
    (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D w v < pairMaxRatio w v ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w v) :
    w (v 0 + v 1) < w (v 3) := by
  by_contra h
  push Not at h
  have hnA : ∀ i, w (v i) ≤ supCoordValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hDegBound55 : pairMaxRatio w v ^ 2 ≤ 1 := by
    apply pow_le_one₀ zero_le
    unfold pairMaxRatio
    have hpos : 0 < supCoordValuation w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hSolution.ne 0)) (hnA 0)
    rw [div_le_one₀ hpos]
    exact le_trans (min_le_left _ _) (max_le (hnA 0) (hnA 1))
  have h23 : ArithmeticCore.DiophantineExamples.pp D w v 2 3 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := le_max_right _ _
  have hDataZ : ∀ i j : Fin 4, (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      ArithmeticCore.DiophantineExamples.pp D w v i j = 0 := by
    intro i j hij
    apply local_scaled_ratio_bound
    rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self (hSolution.ne _)]; exact D.map_one_eq_zero
    · exact hRatioDerivZero
    · exact deriv_inv_ratio_eq_zero D hRatioDerivZero
  have hC : ∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) →
      pairMaxRatio w v ^ 2 * ArithmeticCore.DiophantineExamples.pp D w v i j ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact le_trans (hCrossPairBound h i j hi hj) h23
    · rw [local_pair_product_bound D w v j i]
      exact le_trans (hCrossPairBound h j i hj hi) h23
  have hT : ∀ i j : Fin 4, (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
      pairMaxRatio w v ^ 2 * ArithmeticCore.DiophantineExamples.pp D w v i j ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans (mul_le_of_le_one_left zero_le hDegBound55) h23
    · rw [local_pair_product_bound D w v 2 3]
      exact le_trans (mul_le_of_le_one_left zero_le hDegBound55) h23
  have key : ∀ i j : Fin 4, pairMaxRatio w v ^ 2 * ArithmeticCore.DiophantineExamples.pp D w v i j ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | (rw [hDataZ _ _ (by decide)]; simp)
        | exact hC _ _ (by decide)
        | exact hT _ _ (by decide)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w v c.1 c.2)
  have hle : pairMaxRatio w v ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w v ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    rw [hc]
    exact key _ _
  exact absurd hz (not_lt.2 hle)

theorem deriv_div_eq_zero_of_deriv_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : D x = 0) (hy : D y = 0) : D (x / y) = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]; simp

theorem solution_constant_ratio_case (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4))
    (h1 : D (u (σ 0) / u (σ 1)) = 0) (h2 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0) : False := by
  have hNonzero : ∀ k, u (σ k) ≠ 0 := fun k => hSolution.ne _
  have hoff : u (σ 0) + u (σ 1) ≠ 0 := hSolution.off _ _ (σ.injective.ne (by decide))
  have hn1 : u (σ 1) ≠ 0 := hNonzero 1
  have hsum : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have := (Equiv.sum_comp σ u).trans hSolution.eq
    simpa [Fin.sum_univ_four] using this
  have c1 : D (u (σ 1) / u (σ 1)) = 0 := by rw [div_self (hNonzero 1)]; exact D.map_one_eq_zero
  have hFixThree2 : u (σ 3) / u (σ 1) =
      (u (σ 3) / (u (σ 0) + u (σ 1))) * (u (σ 0) / u (σ 1) + 1) := by
    field_simp
  have hFineThree : D (u (σ 3) / u (σ 1)) = 0 := by
    rw [hFixThree2, Derivation.leibniz, map_add, h1, h2, D.map_one_eq_zero]; simp
  have e2 : u (σ 2) / u (σ 1) = -(u (σ 0) / u (σ 1) + 1 + u (σ 3) / u (σ 1)) := by
    have h : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hsum
    rw [h]; field_simp
  have c2 : D (u (σ 2) / u (σ 1)) = 0 := by
    rw [e2, map_neg, map_add, map_add, h1, hFineThree, D.map_one_eq_zero]; simp
  have call : ∀ m, D (u (σ m) / u (σ 1)) = 0 := by
    intro m; fin_cases m
    exacts [h1, c1, c2, hFineThree]
  have hAllRatioDerivZero : ∀ k, D (u k / u (σ 1)) = 0 := fun k => by simpa using call (σ.symm k)
  obtain ⟨i, j, hij⟩ := hSolution.exists_nondegenerate_index
  apply hij
  rw [← div_div_div_cancel_right₀ (hNonzero 1) (u i) (u j)]
  exact deriv_div_eq_zero_of_deriv_eq_zero D (hAllRatioDerivZero i) (hAllRatioDerivZero j)

end four_term_bound_of_local_hypotheses

theorem four_term_bound_of_local_hypotheses (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u) :
    ∃ x, permutedLocalCondition K (C.S x).projectedUnitValuation u σ := by
  by_contra hno
  have hNo : ∀ x, ¬ permutedLocalCondition K (C.S x).projectedUnitValuation u σ := fun x hx => hno ⟨x, hx⟩
  have hPermutedSolution := ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.matched_solution_cone_bound hSolution σ
  have hT : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) <
        pairMaxRatio (C.S x).projectedUnitValuation (u ∘ σ) ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation (u ∘ σ) ∧
      (¬ LocalConfiguration D (C.S x).projectedUnitValuation (u ∘ σ) → pairMaxRatio (C.S x).projectedUnitValuation (u ∘ σ) < 1) := fun x => by
    obtain ⟨q0, hq, hl⟩ := hActiveBounded2 x
    exact ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.global_bound_of_local_estimates hG K F D u hSolution (C.S x).projectedUnitValuation
      (C.S x).δ0 q0 (by simpa using (C.S x).small) (C.S x).generatorPencil2 hq hl σ (hz x)
  have hc : ∀ x, (C.S x).projectedUnitValuation (u (σ 0)) = (C.S x).projectedUnitValuation (u (σ 1)) →
      ∃ c : K, (C.S x).projectedUnitValuation (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun x he => by
    by_cases htop : (C.S x).projectedUnitValuation (u (σ 0)) = supCoordValuation (C.S x).projectedUnitValuation u
    · exact ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.permuted_solution_bound K F D (u ∘ σ) hPermutedSolution (C.S x).projectedUnitValuation
        (hT x).2 (by rw [coord_sup_perm]; exact htop) (by rw [coord_sup_perm]; exact he ▸ htop)
    · by_contra hNonzero
      push_neg at hNonzero
      refine hNo x ⟨he, lt_of_le_of_ne ?_ htop, fun c hc' => absurd hc' (not_lt.2 (hNonzero c))⟩
      exact Finset.le_sup (f := fun i => (C.S x).projectedUnitValuation (u i)) (Finset.mem_univ _)
  have hsub : ∀ i j : Fin 4, (∀ x d, (C.S x).w d (u i) ≤ (C.S x).w d (u j)) → D (u j / u i) = 0 :=
    fun i j h => by
      by_contra hD
      obtain ⟨x, d, hlt⟩ := C.full _ (hB (.inl ⟨j, rfl⟩)) _ (hB (.inl ⟨i, rfl⟩)) hD
      exact absurd (h x d) (not_le.2 hlt)
  have hRatioDerivZero : D (u (σ 0) / u (σ 1)) = 0 := by
    rcases ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.solution_ratio_estimate K F D u hSolution B C (σ 0) (σ 1) hc
      with h | h
    · exact ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.deriv_inv_ratio_eq_zero D (hsub _ _ h)
    · exact hsub _ _ h
  have hlt : ∀ x, (C.S x).projectedUnitValuation (u (σ 0) + u (σ 1)) < (C.S x).projectedUnitValuation (u (σ 3)) := fun x =>
    ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.solution_pair_estimate K F D (u ∘ σ) hPermutedSolution (C.S x).projectedUnitValuation hRatioDerivZero
      (fun h3 i j hi hj =>
        ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.solution_scaled_product_bound K F D (u ∘ σ) hPermutedSolution (C.S x).projectedUnitValuation hRatioDerivZero
          h3 i j hi hj) (hT x).1
  have h3 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0 := by
    by_contra hD
    obtain ⟨x, d, hl⟩ := C.full _ (hB (.inl ⟨σ 3, rfl⟩)) _ (hB (.inr ⟨σ 0, σ 1, rfl⟩)) hD
    exact lt_asymm hl (ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.direction_dim_comparison (C.S x) d (hlt x))
  exact ArithmeticCore.DiophantineExamples.four_term_reduction_of_local_bounds.four_term_bound_of_local_hypotheses.solution_constant_ratio_case K F D u hSolution σ hRatioDerivZero h3

theorem solution_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : permutedLocalCondition K w u σ) :
    w (u (σ 2)) = supCoordValuation w u ∧ w (u (σ 3)) = supCoordValuation w u ∧ w (u (σ 0) + u (σ 1)) = w (u (σ 0)) := by
  obtain ⟨hRatioDerivZero, hLtMax, hnc⟩ := hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := hSolution.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : supCoordValuation w u = w (u j) := hj
  have hLtNorm : w (u (σ 1)) < supCoordValuation w u := hRatioDerivZero ▸ hLtMax
  have hle : ∀ i, w (u i) ≤ supCoordValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hNotBoth : ¬ (w (u (σ 2)) < supCoordValuation w u ∧ w (u (σ 3)) < supCoordValuation w u) := by
    rintro ⟨h2, h3⟩
    have hAllRatioDerivZero : ∀ i, w (u (σ i)) < supCoordValuation w u := by
      intro i; fin_cases i
      · exact hLtMax
      · exact hLtNorm
      · exact h2
      · exact h3
    have := hAllRatioDerivZero (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hN] at this
    exact lt_irrefl _ this
  have h2 : w (u (σ 2)) = supCoordValuation w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h2 => hNotBoth ⟨h2, ?_⟩)
    have e : u (σ 3) = -(u (σ 0) + u (σ 1) + u (σ 2)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hLtMax hLtNorm) h2
  have h3 : w (u (σ 3)) = supCoordValuation w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h3 => hNotBoth ⟨?_, h3⟩)
    have e : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hLtMax hLtNorm) h3
  have hne1 : u (σ 1) ≠ 0 := hSolution.ne (σ 1)
  refine ⟨h2, h3, le_antisymm ?_ (not_lt.1 fun hlt => hnc (-1) ?_)⟩
  · exact (Valuation.map_add _ _ _).trans (max_le le_rfl hRatioDerivZero.ge)
  · have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; field_simp; ring
    rw [e, map_div₀, ← hRatioDerivZero]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hSolution.ne (σ 0))))).2 hlt

theorem solution_ratio_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : permutedLocalCondition K w u σ) (ratioScale2 : K)
    (hka : w ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1) :
    w (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3))) = 1 ∧
      ∀ a : K, ¬ w (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - algebraMap K F a) < 1 := by
  obtain ⟨h2, h3, hbe⟩ := solution_derivative_identity D u hSolution w σ hx
  obtain ⟨hRatioDerivZero, hLtMax, hnc⟩ := hx
  have hu0 : u (σ 0) ≠ 0 := hSolution.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := hSolution.ne (σ 1)
  have hw0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hSumNe2 : u (σ 0) + u (σ 1) ≠ 0 := hSolution.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hNormalizedRatio : w ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3))) = 1 := by
    have := Valuation.map_one_add_of_lt w hka
    rwa [add_sub_cancel] at this
  have hc0 : algebraMap K F ratioScale2 * u (σ 3) ≠ 0 := by
    intro h0; rw [h0, div_zero, Valuation.map_zero] at hNormalizedRatio; exact zero_ne_one hNormalizedRatio
  have hwc : w (u (σ 0) + u (σ 1)) = w (algebraMap K F ratioScale2 * u (σ 3)) := by
    rw [map_div₀] at hNormalizedRatio; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hc0)).1 hNormalizedRatio
  refine ⟨by rw [map_div₀, ← hwc, hbe, div_self hw0], fun a ha => ?_⟩
  obtain ⟨r, hrDef⟩ : ∃ r, r = u (σ 0) / (u (σ 0) + u (σ 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap K F a := ⟨_, rfl⟩
  rw [← hA] at ha
  have hr : w r = 1 := by rw [hrDef, map_div₀, hbe, div_self hw0]
  have hg : u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) =
      r * ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3))) := by
    rw [hrDef]; field_simp
  have hra : w (r - A) < 1 := by
    have e : r - A = (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - A) +
        -(r * ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1)) := by rw [hg]; ring
    rw [e]
    refine Valuation.map_add_lt _ ha ?_
    rw [Valuation.map_neg, Valuation.map_mul, hr, one_mul]
    exact hka
  have hr1 : w (1 - r) = 1 := by
    have e : 1 - r = u (σ 1) / (u (σ 0) + u (σ 1)) := by rw [hrDef]; field_simp; ring
    rw [e, map_div₀, ← hRatioDerivZero, hbe, div_self hw0]
  have hValNeZero17 : w A = 1 := by
    have hsub : w (A - r) < w r := by rw [hr, ← neg_sub, Valuation.map_neg]; exact hra
    rw [Valuation.map_eq_of_sub_lt w hsub, hr]
  have hOneSubVal : w (1 - A) = 1 := by
    refine le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [Valuation.map_one, hValNeZero17,
      max_self])) (not_lt.1 fun hlt => ?_)
    have e : 1 - r = (1 - A) - (r - A) := by ring
    have : w (1 - r) < 1 := by
      rw [e, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact hra)
    rw [hr1] at this; exact lt_irrefl _ this
  have hA1 : 1 - A ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hOneSubVal; exact zero_ne_one hOneSubVal
  have hOneSubNe : 1 - r ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hr1; exact zero_ne_one hr1
  apply hnc (a / (1 - a))
  have e : u (σ 0) / u (σ 1) - algebraMap K F (a / (1 - a)) = (r - A) / ((1 - r) * (1 - A)) := by
    have hRatioEq : u (σ 0) / u (σ 1) = r / (1 - r) := by
      rw [div_eq_div_iff hu1 hOneSubNe, hrDef]; field_simp; ring
    rw [map_div₀, map_sub, map_one (algebraMap K F), ← hA, hRatioEq]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_mul, hr1, hOneSubVal, mul_one, div_one]
  exact hra

namespace four_term_bound_of_multiplicity

theorem le_iff_dim_lt_or_eq_and_order_ge3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b ≤ secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem eq_of_dim_eq_of_valuation_order_eq6 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a = size2 b) (h' : secondaryOrder a = secondaryOrder b) : a = b :=
  le_antisymm ((le_iff_dim_lt_or_eq_and_order_ge3 ha hb).2 (.inr ⟨h, h'.ge⟩)) ((le_iff_dim_lt_or_eq_and_order_ge3 hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem lt_iff_dim_lt_or_eq_and_order_gt2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b < secondaryOrder a) := by
  rw [← not_le, le_iff_dim_lt_or_eq_and_order_ge3 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (size2 a) (size2 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem dim_mul27 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, size2, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem valuation_order_mul30 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem dim_one20 : size2 1 = 0 := by have := dim_mul27 one_ne_zero one_ne_zero; simp at this; exact this
theorem valuation_order_one5 : secondaryOrder 1 = 0 := by have := valuation_order_mul30 one_ne_zero one_ne_zero; simp at this; exact this

theorem mem_bounded_products_of_mem5 {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) :
    a ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem div_mem_bounded_products {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L)
    (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem coord_mem_cone_generators2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (u : Fin 4 → F) (i : Fin 4) : u i ∈ comparisonList D δ u := by
  unfold comparisonList
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem nonzero_coord_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) (δ q : F → F) : u i / u j ∈ extendedComparisonSet D δ q u := by
  unfold extendedComparisonSet
  exact div_mem_bounded_products (by norm_num) (List.mem_append_left _ (coord_mem_cone_generators2 D δ u i))
    (List.mem_append_left _ (coord_mem_cone_generators2 D δ u j)) (hu j)

theorem direction_lt_of_base_lt10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {p : ℕ}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) {g h : F} (H : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_dim_lt_or_eq_and_order_gt2 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.real2, S.real2]; exact lt_irrefl _)

theorem dvd_order_of_not_mem_reduction_defect2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (hEdgeOrDvd : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ secondaryOrder ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.excludedDirs x → P ⟨x, d⟩ → k ∣ secondaryOrder ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (hEdgeOrDvd _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : secondaryOrder ((C.S y).w d' g) = -secondaryOrder ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => secondaryOrder ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.excludedDirs y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

theorem dyadic_square_step_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (h : F) (h0 : h ≠ 0) (hd : ∀ d, secondaryOrder (S.w d h) = 0) :
    ∃ ratioScale2 : K, S.projectedUnitValuation (h / algebraMap K F ratioScale2 - 1) < 1 := by
  obtain ⟨c, hc⟩ := S.scale h
  have hc0 : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hc; exact h0 ((Valuation.zero_iff _).1 hc)
  have hw : S.projectedUnitValuation (h / algebraMap K F c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hle : ∀ d, S.w d (h / algebraMap K F c) ≤ 1 := by
    intro d
    have hn : S.w d (h / algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero h0 hc0)
    have hn1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have hOrderZero19 : secondaryOrder (S.w d (h / algebraMap K F c)) = 0 := by
      have := hd d
      rw [show h = h / algebraMap K F c * algebraMap K F c from (div_mul_cancel₀ _ hc0).symm,
        Valuation.map_mul, valuation_order_mul30 hn hn1, S.const] at this
      simpa using this
    have hlg : size2 (S.w d (h / algebraMap K F c)) = 0 := by rw [S.size, hw, dim_one20]
    exact le_of_eq (eq_of_dim_eq_of_valuation_order_eq6 hn one_ne_zero (by rw [hlg, dim_one20]) (by rw [hOrderZero19, valuation_order_one5]))
  obtain ⟨c', hc'⟩ := S.regular _ hle
  have hw' : S.projectedUnitValuation (algebraMap K F c') = 1 := by
    have := Valuation.map_eq_of_sub_lt S.projectedUnitValuation (show S.projectedUnitValuation (algebraMap K F c' - h / algebraMap K F c) <
      S.projectedUnitValuation (h / algebraMap K F c) by rw [hw, ← Valuation.map_neg, neg_sub]; exact hc')
    rw [this, hw]
  have hCNe : algebraMap K F c' ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hw'; exact zero_ne_one hw'
  refine ⟨c * c', ?_⟩
  have e : h / algebraMap K F (c * c') - 1 =
      (h / algebraMap K F c - algebraMap K F c') / algebraMap K F c' := by
    rw [map_mul]; field_simp
  rw [e, map_div₀, hw', div_one]; exact hc'

def ReachableByHeightDescent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (x : C.V) (d : (C.S x).Dir) :
    (Σ y, (C.S y).Dir) → Prop :=
  Relation.ReflTransGen (fun e f => ∃ e', C.Edge e e' ∧ C.height e'.1 < C.height e.1 ∧ f.1 = e'.1) ⟨x, d⟩

theorem matched_solution_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (π : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (π.injective.ne h)
  exists_nondegenerate_index := have ⟨i, j, h⟩ := s.exists_nondegenerate_index; ⟨π.symm i, π.symm j, by simpa using h⟩

theorem local_solution_order_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ π) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  simp only [differential_bound_perm]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using h


theorem order_bound_of_local_hypotheses (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (B : Set F) (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ) (d : (C.S x).Dir) :
    secondaryOrder ((C.S x).w d (logDeriv2 D (u (σ 1) / u (σ 3)) ^ 7 * ((u (σ 0) + u (σ 1)) / u (σ 3)) ^ 2)) = 0 := by
  have hS : RadiusProperties := hG.1.2.1
  have hDataZ : SubFlatOfStrictPairingGap := hG.2.2.2.2.1
  obtain ⟨q0, hq0, hl⟩ := hActiveBounded2 x
  obtain ⟨t, hb, -⟩ := C.localSpec x
  have hSmallCond := (hS K F D u hSolution (C.S x).projectedUnitValuation (C.S x).δ0 q0 (C.S x).small (C.S x).generatorPencil2 hq0).2.1
  have hDirTwoLtOne : ∀ d', (C.S x).w d' 2 < 1 := fun d' => by
    have := direction_lt_of_base_lt10 (C.S x) d' (show (C.S x).projectedUnitValuation 2 < (C.S x).projectedUnitValuation 1 by simpa using (C.S x).small)
    simpa using this
  have hBounded2 : AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 (u ∘ σ) := by
    intro π E hE
    rw [hSmallCond σ]
    exact hl (σ * π) E hE
  have hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation (u ∘ σ) := by
    rw [local_solution_order_bound]; exact hz x
  have hFlat : Flat (u ∘ σ) (C.S x) := by
    intro d'
    have h1 := (hT.2 x).1 d'
    unfold directionalRadiusOrder at h1 ⊢
    rw [(hS K F D u hSolution ((C.S x).w d') ((C.S x).δ d') (C.q x d') (hDirTwoLtOne d') ((C.S x).ap d')
      (C.frob x d')).2.1 σ]
    exact h1
  have H := hDataZ K F D (u ∘ σ) (matched_solution_valuation_bound hSolution σ) (C.S x) q0 (C.q x) ⟨t, hb⟩ hq0
    (C.frob x) hBounded2 hnn
  exact H.2 hFlat hx.1 (by rw [coord_sup_perm]; exact hx.2.1) hx.2.2 d

namespace four_term_permutation_bound

theorem eq_zero_of_nonneg_of_finsum_nonpos2 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ᶠ i, f i ≤ 0) (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

theorem transfer_nonnegative_orders {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem transfer_zero_order_case {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
    (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (size2 (val ⟨x, d⟩)) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ size2 (val ⟨x, d'⟩) = size2 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ secondaryOrder (val ⟨x, d'⟩)) → ∀ d', secondaryOrder (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      size2 (val e') = size2 (val e) - l * secondaryOrder (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (val e)) {e0} (n0 : val e0 ≠ 0) (hInitialDim : b (size2 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ secondaryOrder Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (size2 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then size2 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (size2 (val ⟨x, d⟩)) → m x = size2 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, valuation_second_log_deriv_diff_eq_one⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, hInitialDim⟩
  rw [hm x0 d0 n1 valuation_second_log_deriv_diff_eq_one] at hx
  set M := size2 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M ∧ secondaryOrder (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ valuation_second_log_deriv_diff_eq_one)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (secondaryOrder (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < size2 (val e') := by rw [el, (p d').2, c]; nlinarith
      have hBound := hb _ _ valuation_second_log_deriv_diff_eq_one lt.le
      exact absurd (hm e'.1 e'.2 n' hBound ▸ hx e'.1 ⟨e'.2, n', hBound⟩) (not_le.2 lt)
    · exact h
  have all := transfer_nonnegative_orders C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show secondaryOrder (val e) = 0 from o, show size2 (val e) = M from c]; simp⟩)
    ⟨d0, n1, rfl⟩
  have hTop := (top _ (all x0) d0).2.2
  exact ⟨_, n1, hTop, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; eq_of_dim_eq_of_valuation_order_eq6 n n1 c (o.trans hTop.symm)⟩

theorem transfer_order_divisibility {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) {u : Fin 4 → F} (s : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.exists_nondegenerate_index
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  transfer_nonnegative_orders C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem dim_inv10 {a : Γ} (ha : a ≠ 0) : size2 a⁻¹ = -size2 a := by
  have h := dim_mul27 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, dim_one20] at h; linarith

theorem valuation_order_inv7 {a : Γ} (ha : a ≠ 0) : secondaryOrder a⁻¹ = -secondaryOrder a := by
  have h := valuation_order_mul30 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuation_order_one5] at h; omega

theorem dim_pow7 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one20]
  | succ n ih => rw [pow_succ, dim_mul27 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_order_pow5 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [valuation_order_one5]
  | succ n ih => rw [pow_succ, valuation_order_mul30 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem coord_value_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) :
    pairMaxRatio w a ≠ 0 := by
  have h : ∀ k, w (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hA : supCoordValuation w a ≠ 0 := by
    intro h0; apply h 0; apply le_antisymm _ zero_le'
    rw [← h0]; exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
  unfold pairMaxRatio
  refine div_ne_zero ?_ hA
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with e | e <;> rw [e]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem pair_symbol_coord_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) : logDeriv2 D (u i / u j) ∈ extendedComparisonSet D δ q u := by
  unfold extendedComparisonSet
  refine mem_bounded_products_of_mem5 (by norm_num) (List.mem_append_left _ ?_)
  unfold ArithmeticCore.DiophantineExamples.comparisonList
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

def IsMaximalCrossPair {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (a : Fin 4 → F) (i j : Fin 4) : Prop :=
  (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ w (a 0) ≤ w (a i) ∧ w (a 1) ≤ w (a i) ∧ w (a 2) ≤ w (a j) ∧
    w (a 3) ≤ w (a j) ∧
    ∀ k l : Fin 4, w (a k * a l * logDeriv2 D (a k / a l) ^ 7) ≤ w (a i * a j * logDeriv2 D (a i / a j) ^ 7)

theorem local_growth_parameters_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (i j : Fin 4) (h : IsMaximalCrossPair D w a i j) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w a = pairMaxRatio w a * w (logDeriv2 D (a i / a j)) ^ 7 := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hc⟩ := h
  have hx : w (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha i)
  have hRatioDerivZero : max (w (a 0)) (w (a 1)) = w (a i) := by
    refine le_antisymm (max_le h0 h1) ?_
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : max (w (a 2)) (w (a 3)) = w (a j) := by
    refine le_antisymm (max_le h2 h3) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : supCoordValuation w a = max (w (a i)) (w (a j)) := by
    unfold supCoordValuation
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (max_le ?_ ?_)
    · fin_cases k
      · exact le_trans h0 (le_max_left _ _)
      · exact le_trans h1 (le_max_left _ _)
      · exact le_trans h2 (le_max_right _ _)
      · exact le_trans h3 (le_max_right _ _)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  have hm : max (w (a i)) (w (a j)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w a = pp D w a i j := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    refine le_antisymm (Finset.sup_le fun c _ => ?_)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2) (Finset.mem_univ (i, j)))
    unfold pp
    simpa only [div_eq_mul_inv] using mul_le_mul_left (hc c.1 c.2) (supCoordValuation w a ^ 2)⁻¹
  rw [hep]
  unfold pp pairMaxRatio
  rw [hRatioDerivZero, h23, hA, map_mul, map_mul, map_pow, ← min_mul_max (w (a i)) (w (a j)), eq_comm,
    div_mul_eq_mul_div, div_eq_div_iff hm (pow_ne_zero 2 hm), pow_two]
  ac_rfl

def boundedNonzeroProducts {F : Type} [Field F] (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ t, |e t| ≤ N) ∧ (∀ t, e t ≠ 0 → L.get t ≠ 0) ∧
    g = ∏ t, L.get t ^ e t}

theorem mem_bounded_nonzero_products_one {F : Type} [Field F] {L : List F} {a : F} (ha : a ∈ L)
    (h0 : a ≠ 0) : a ∈ boundedNonzeroProducts 1 L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, fun t ht => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at ht; split_ifs at ht with h
    · rw [h]; exact h0
    · exact absurd rfl ht
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem mul_mem_bounded_nonzero_products {F : Type} [Field F] {L : List F} {N M : ℕ} {g h : F}
    (hg : g ∈ boundedNonzeroProducts N L) (hh : h ∈ boundedNonzeroProducts M L) :
    g * h ∈ boundedNonzeroProducts (N + M) L := by
  obtain ⟨e, he, hOrderNonpos4, rfl⟩ := hg
  obtain ⟨f, hf, hfProp, rfl⟩ := hh
  refine ⟨fun t => e t + f t, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 := abs_le.1 (he t); have h2 := abs_le.1 (hf t)
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · by_cases h : e t = 0
    · exact hfProp t (by simpa [h] using ht)
    · exact hOrderNonpos4 t h
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ha : L.get t = 0
    · have h1 : e t = 0 := by by_contra h; exact hOrderNonpos4 t h ha
      have h2 : f t = 0 := by by_contra h; exact hfProp t h ha
      simp [h1, h2]
    · exact (zpow_add₀ ha _ _).symm

theorem inv_mem_bounded_nonzero_products {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ boundedNonzeroProducts N L) : g⁻¹ ∈ boundedNonzeroProducts N L := by
  obtain ⟨e, he, hOrderNonpos4, rfl⟩ := hg
  refine ⟨fun t => -e t, fun t => by simpa [abs_neg] using he t,
    fun t ht => hOrderNonpos4 t (by simpa using ht), ?_⟩
  simp [zpow_neg, Finset.prod_inv_distrib]

theorem pow_mem_bounded_nonzero_products {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ boundedNonzeroProducts N L) (n : ℕ) :
    g ^ n ∈ boundedNonzeroProducts (n * N) L := by
  induction n with
  | zero => exact ⟨0, fun t => by simp, fun t ht => absurd rfl ht, by simp⟩
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_bounded_nonzero_products ih hg

theorem bounded_nonzero_products_subset {F : Type} [Field F] {L : List F} {N M : ℕ} {g : F}
    (hg : g ∈ boundedNonzeroProducts N L) (hNM : N ≤ M) : g ∈ boundedLaurentProducts M L := by
  obtain ⟨e, he, -, rfl⟩ := hg
  exact ⟨e, fun t => (he t).trans (by exact_mod_cast hNM), rfl⟩

theorem coord_ratio_mem_bounded_products {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (δ q : F → F) (i j k l : Fin 4)
    (hij : logDeriv2 D (u i / u j) ≠ 0) (hBlockNe2 : logDeriv2 D (u k / u l) ≠ 0) :
    u k * u l * logDeriv2 D (u k / u l) ^ 7 / (u i * u j * logDeriv2 D (u i / u j) ^ 7) ∈ extendedComparisonSet D δ q u := by
  unfold extendedComparisonSet
  have mu : ∀ m, u m ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) :=
    fun m => List.mem_append_left _ (coord_mem_cone_generators2 D δ u m)
  have hMem : ∀ m n, logDeriv2 D (u m / u n) ∈ ArithmeticCore.DiophantineExamples.comparisonList D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)) := by
    intro m n
    refine List.mem_append_left _ ?_
    unfold ArithmeticCore.DiophantineExamples.comparisonList
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_finRange m, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩))
  rw [div_eq_mul_inv]
  refine bounded_nonzero_products_subset (mul_mem_bounded_nonzero_products
    (mul_mem_bounded_nonzero_products (mul_mem_bounded_nonzero_products
      (mem_bounded_nonzero_products_one (mu k) (hu k)) (mem_bounded_nonzero_products_one (mu l) (hu l)))
      (pow_mem_bounded_nonzero_products (mem_bounded_nonzero_products_one (hMem k l) hBlockNe2) 7))
    (inv_mem_bounded_nonzero_products (mul_mem_bounded_nonzero_products
      (mul_mem_bounded_nonzero_products (mem_bounded_nonzero_products_one (mu i) (hu i))
        (mem_bounded_nonzero_products_one (mu j) (hu j)))
      (pow_mem_bounded_nonzero_products (mem_bounded_nonzero_products_one (hMem i j) hij) 7)))) (by norm_num)

theorem val_le_iff_of_div_le_one_iff {F : Type} [Field F] (w w' : Valuation F Γ) {a b : F}
    (hb : b ≠ 0) (h : w (a / b) ≤ 1 ↔ w' (a / b) ≤ 1) : w a ≤ w b ↔ w' a ≤ w' b := by
  have key : ∀ x y : Γ, y ≠ 0 → (x ≤ y ↔ x / y ≤ 1) := by
    intro x y hy
    constructor
    · intro hxy
      calc x / y = x * y⁻¹ := div_eq_mul_inv _ _
        _ ≤ y * y⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hy
    · intro hxy
      calc x = x / y * y := (div_mul_cancel₀ x hy).symm
        _ ≤ 1 * y := by gcongr
        _ = y := one_mul y
  rw [key _ _ ((Valuation.ne_zero_iff _).2 hb), key _ _ ((Valuation.ne_zero_iff _).2 hb),
    ← map_div₀, ← map_div₀]
  exact h

theorem nonzero_coord_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {B : Set F} (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    (σ : Perm (Fin 4)) {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (i j : Fin 4)
    (h : IsMaximalCrossPair D ((C.S e.1).w e.2) (u ∘ σ) i j) (hom : logDeriv2 D (u (σ i) / u (σ j)) ≠ 0) :
    IsMaximalCrossPair D ((C.S e'.1).w e'.2) (u ∘ σ) i j := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hAllRatioDerivZero⟩ := h
  obtain ⟨-, -, len, -, hT⟩ := C.edge e e' he
  have tr : ∀ a b : F, b ≠ 0 → a / b ∈ extendedComparisonSet D ((C.S e.1).δ e.2) (C.q e.1 e.2) u →
      ((C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b ↔ (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b) :=
    fun a b hb hr => val_le_iff_of_div_le_one_iff _ _ hb (hT _ hr).2.2
  have exists_algebraicIndependent3 : ∀ m n : Fin 4, (C.S e.1).w e.2 (u (σ m)) ≤ (C.S e.1).w e.2 (u (σ n)) →
      (C.S e'.1).w e'.2 (u (σ m)) ≤ (C.S e'.1).w e'.2 (u (σ n)) :=
    fun m n => (tr _ _ (hu _) (nonzero_coord_log_deriv_identity D u hu _ _ _ _)).1
  refine ⟨hi, hj, exists_algebraicIndependent3 _ _ h0, exists_algebraicIndependent3 _ _ h1, exists_algebraicIndependent3 _ _ h2, exists_algebraicIndependent3 _ _ h3, fun k l => ?_⟩
  show (C.S e'.1).w e'.2 (u (σ k) * u (σ l) * logDeriv2 D (u (σ k) / u (σ l)) ^ 7) ≤
    (C.S e'.1).w e'.2 (u (σ i) * u (σ j) * logDeriv2 D (u (σ i) / u (σ j)) ^ 7)
  by_cases hBlockNe2 : logDeriv2 D (u (σ k) / u (σ l)) = 0
  · rw [hBlockNe2]; simp
  have hb : u (σ i) * u (σ j) * logDeriv2 D (u (σ i) / u (σ j)) ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (pow_ne_zero _ hom)
  exact (tr _ _ hb (coord_ratio_mem_bounded_products D u hu _ _ _ _ _ _ hom hBlockNe2)).1 (hAllRatioDerivZero k l)

theorem log_deriv_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem lt_of_scaled_seventh_power_lt {x y z t T c : Γ} (h : x * y * t ^ 7 < c * (x * z * T ^ 7))
    (hc : c * z ≤ y) : t < T := by
  have h1 : c * (x * z * T ^ 7) ≤ x * y * T ^ 7 := by
    calc c * (x * z * T ^ 7) = x * (c * z) * T ^ 7 := by ac_rfl
      _ ≤ x * y * T ^ 7 := mul_le_mul_left (mul_le_mul_right hc x) _
  have h3 : t ^ 7 < T ^ 7 := by
    by_contra hh
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 (mul_le_mul_right (not_lt.1 hh) _))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h3

theorem lt_of_weighted_seventh_power_le {s s' q T t : Γ} (hs : s < s') (hq : q ≠ 0) (hT : T ≠ 0)
    (h : s' * q * t ^ 7 ≤ s * q * T ^ 7) : t < T := by
  by_contra hh
  have hpos : 0 < q * T ^ 7 := zero_lt_iff.2 (mul_ne_zero hq (pow_ne_zero _ hT))
  have h1 : s * q * T ^ 7 < s' * q * T ^ 7 := by
    have := mul_lt_mul_of_pos_right hs hpos
    simpa only [mul_assoc] using this
  have h2 : s' * q * T ^ 7 ≤ s' * q * t ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' (not_lt.1 hh) 7) _
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 h)

theorem fin_four_eq_zero_or_one {k : Fin 4} (h : k.val < 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all

theorem fin_four_eq_two_or_three {k : Fin 4} (h : 2 ≤ k.val) : k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all

theorem eq_either_of_same_half {n x y : Fin 4} (hn : n.val < 2 ↔ x.val < 2)
    (hy : x.val < 2 ↔ y.val < 2) (hxy : x ≠ y) : n = x ∨ n = y := by
  rw [Ne, Fin.ext_iff] at hxy
  rw [Fin.ext_iff, Fin.ext_iff]
  have := n.isLt; have := x.isLt; have := y.isLt
  omega

theorem dyadic_coord_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (ht : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation a < pairMaxRatio S.projectedUnitValuation a ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation a) :
    ∃ g : F, g ≠ 0 ∧ ∀ d, ∃ i j, IsMaximalCrossPair D (S.w d) a i j ∧ S.w d (logDeriv2 D (a i / a j)) = S.w d g := by
  have hs0 : ∀ k, S.projectedUnitValuation (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hHomogeneousDeriv : ∀ k l, logDeriv2 D (a k / a l) = logDeriv2 D (a k) - logDeriv2 D (a l) := fun k l =>
    log_deriv_ratio_identity D (ha k) (ha l)
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → Γ, ∀ k l, X k l =
      S.projectedUnitValuation (a k) * S.projectedUnitValuation (a l) * S.projectedUnitValuation (logDeriv2 D (a k) - logDeriv2 D (a l)) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have hXSymm : ∀ k l, X k l = X l k := by
    intro k l
    rw [hX, hX, Valuation.map_sub_swap S.projectedUnitValuation (logDeriv2 D (a k)) (logDeriv2 D (a l)), mul_comm (S.projectedUnitValuation (a k))]
  have hDiagZero2 : ∀ k, X k k = 0 := by intro k; rw [hX, sub_self, map_zero]; simp
  have hnA : supCoordValuation S.projectedUnitValuation a ≠ 0 := by
    intro h0; apply hs0 0; apply le_antisymm _ zero_le
    rw [← h0]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
  have hNormSqPos : 0 < supCoordValuation S.projectedUnitValuation a ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hnA)
  have hXFormula : ∀ k l, X k l = ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation a k l * supCoordValuation S.projectedUnitValuation a ^ 2 := by
    intro k l
    rw [ArithmeticCore.DiophantineExamples.pp, div_mul_cancel₀ _ (pow_ne_zero _ hnA), map_mul, map_mul, map_pow, hHomogeneousDeriv, hX]
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation a c.1 c.2)
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation a = ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation a c0.1 c0.2 := hc0
  obtain ⟨E, hE⟩ : ∃ E, E = X c0.1 c0.2 := ⟨_, rfl⟩
  have hmax : ∀ k l, X k l ≤ E := by
    intro k l
    rw [hE, hXFormula, hXFormula, ← hep]
    exact mul_le_mul_left
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation a c.1 c.2)
        (Finset.mem_univ (k, l))) _
  have hlt : ∀ k l, ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation a k l < pairMaxRatio S.projectedUnitValuation a ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation a →
      X k l < pairMaxRatio S.projectedUnitValuation a ^ 2 * E := by
    intro k l h
    rw [hXFormula, hE, hXFormula, ← mul_assoc, ← hep]
    exact mul_lt_mul_of_pos_right h hNormSqPos
  have ht' : max (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation a 0 1) (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation a 2 3) <
      pairMaxRatio S.projectedUnitValuation a ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation a := ht
  have hRatioDerivZero := hlt 0 1 (lt_of_le_of_lt (le_max_left _ _) ht')
  have h23 := hlt 2 3 (lt_of_le_of_lt (le_max_right _ _) ht')
  have hENe : E ≠ 0 := by
    intro h0
    have h1 : ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation a = 0 := by
      rw [hep]
      have h2 := hXFormula c0.1 c0.2
      rw [← hE, h0] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero _ hnA)
    rw [h1, mul_zero] at ht'
    exact not_lt_zero ht'
  have hDegNe6 : pairMaxRatio S.projectedUnitValuation a ≠ 0 := coord_value_ne_zero S.projectedUnitValuation a ha
  have hLeMax3 : ∀ k, S.projectedUnitValuation (a k) ≤ supCoordValuation S.projectedUnitValuation a := fun k =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ k)
  have hDegLe : pairMaxRatio S.projectedUnitValuation a ≤ 1 := by
    unfold pairMaxRatio
    rw [div_le_one₀ (zero_lt_iff.2 hnA)]
    exact le_trans (min_le_left _ _) (max_le (hLeMax3 0) (hLeMax3 1))
  have hDegMul : pairMaxRatio S.projectedUnitValuation a * supCoordValuation S.projectedUnitValuation a =
      min (max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 1))) (max (S.projectedUnitValuation (a 2)) (S.projectedUnitValuation (a 3))) := by
    unfold pairMaxRatio; exact div_mul_cancel₀ _ hnA
  have hDegBound : ∀ q, pairMaxRatio S.projectedUnitValuation a ^ 2 * S.projectedUnitValuation (a q) ≤
      min (max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 1))) (max (S.projectedUnitValuation (a 2)) (S.projectedUnitValuation (a 3))) := by
    intro q
    rw [← hDegMul, sq, mul_assoc]
    exact mul_le_mul_right (le_trans (mul_le_of_le_one_left' hDegLe) (hLeMax3 q)) _
  have hP : ∀ q, pairMaxRatio S.projectedUnitValuation a ^ 2 * S.projectedUnitValuation (a q) ≤ max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 1)) := fun q =>
    (hDegBound q).trans (min_le_left _ _)
  have hQ : ∀ q, pairMaxRatio S.projectedUnitValuation a ^ 2 * S.projectedUnitValuation (a q) ≤ max (S.projectedUnitValuation (a 2)) (S.projectedUnitValuation (a 3)) := fun q =>
    (hDegBound q).trans (min_le_right _ _)
  have hPos : 0 < pairMaxRatio S.projectedUnitValuation a ^ 2 * E := zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ hDegNe6) hENe)
  have hScaleLe19 : pairMaxRatio S.projectedUnitValuation a ^ 2 * E ≤ E := mul_le_of_le_one_left' (pow_le_one' hDegLe 2)
  have hLtAll : ∀ k l : Fin 4, (k.val < 2 ↔ l.val < 2) → X k l < pairMaxRatio S.projectedUnitValuation a ^ 2 * E := by
    intro k l h
    rcases lt_or_ge k.val 2 with hk | hk
    · have hl : l.val < 2 := h.1 hk
      rcases fin_four_eq_zero_or_one hk with rfl | rfl <;>
        rcases fin_four_eq_zero_or_one hl with rfl | rfl
      · rw [hDiagZero2]; exact hPos
      · exact hRatioDerivZero
      · rw [hXSymm]; exact hRatioDerivZero
      · rw [hDiagZero2]; exact hPos
    · have hl : 2 ≤ l.val := by by_contra hl; exact absurd (h.2 (by omega)) (by omega)
      rcases fin_four_eq_two_or_three             hk with rfl | rfl <;>
        rcases fin_four_eq_two_or_three           hl with rfl | rfl
      · rw [hDiagZero2]; exact hPos
      · exact h23
      · rw [hXSymm]; exact h23
      · rw [hDiagZero2]; exact hPos
  obtain ⟨i0, rightIndex4, hi0Lt, hj0, hXEq⟩ : ∃ i0 rightIndex4 : Fin 4, i0.val < 2 ∧ 2 ≤ rightIndex4.val ∧ X i0 rightIndex4 = E := by
    by_cases h1 : c0.1.val < 2
    · by_cases h2 : c0.2.val < 2
      · exact absurd (lt_of_lt_of_le (hE ▸ hLtAll _ _ (iff_of_true h1 h2)) hScaleLe19) (lt_irrefl _)
      · exact ⟨c0.1, c0.2, h1, by omega, hE.symm⟩
    · by_cases h2 : c0.2.val < 2
      · exact ⟨c0.2, c0.1, h2, by omega, by rw [hXSymm]; exact hE.symm⟩
      · exact absurd (lt_of_lt_of_le (hE ▸ hLtAll _ _ (iff_of_false h1 h2)) hScaleLe19) (lt_irrefl _)
  have hgen : ∀ p p' q : Fin 4, (p.val < 2 ↔ p'.val < 2) → X p q = E →
      (S.projectedUnitValuation (a p) < S.projectedUnitValuation (a p') → pairMaxRatio S.projectedUnitValuation a ^ 2 * S.projectedUnitValuation (a q) ≤ S.projectedUnitValuation (a p')) →
      S.projectedUnitValuation (a p') ≤ S.projectedUnitValuation (a p) := by
    intro p p' q hpp' hpq hc
    by_contra hNegRatioLt
    have hlt' := not_le.1 hNegRatioLt
    have hT : S.projectedUnitValuation (logDeriv2 D (a p) - logDeriv2 D (a q)) ≠ 0 := by
      intro h0; apply hENe; rw [← hpq, hX, h0]; simp
    have h1 : S.projectedUnitValuation (logDeriv2 D (a p') - logDeriv2 D (a q)) < S.projectedUnitValuation (logDeriv2 D (a p) - logDeriv2 D (a q)) := by
      refine lt_of_weighted_seventh_power_le hlt' (hs0 q) hT ?_
      rw [← hX, ← hX, hpq]; exact hmax p' q
    have h2 : S.projectedUnitValuation (logDeriv2 D (a p) - logDeriv2 D (a p')) = S.projectedUnitValuation (logDeriv2 D (a p) - logDeriv2 D (a q)) := by
      have e : logDeriv2 D (a p) - logDeriv2 D (a p') =
          (logDeriv2 D (a p) - logDeriv2 D (a q)) - (logDeriv2 D (a p') - logDeriv2 D (a q)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ h1]
    have h3 := hLtAll p p' hpp'
    rw [hX, h2, ← hpq, hX] at h3
    exact lt_irrefl _ (lt_of_scaled_seventh_power_lt h3 (hc hlt'))
  have hCompare : ∀ m k q : Fin 4, (m.val < 2 ↔ k.val < 2) → S.projectedUnitValuation (a k) < S.projectedUnitValuation (a m) →
      pairMaxRatio S.projectedUnitValuation a ^ 2 * S.projectedUnitValuation (a q) ≤ S.projectedUnitValuation (a m) := by
    intro m k q hSameHalf hlt'
    have hMK : m ≠ k := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hn : ∀ n : Fin 4, (n.val < 2 ↔ m.val < 2) → S.projectedUnitValuation (a n) ≤ S.projectedUnitValuation (a m) := by
      intro n hn
      rcases eq_either_of_same_half hn hSameHalf hMK with rfl | rfl
      · exact le_rfl
      · exact hlt'.le
    by_cases hm : m.val < 2
    · exact (hP q).trans (max_le (hn 0 (iff_of_true (by decide) hm))
        (hn 1 (iff_of_true (by decide) hm)))
    · exact (hQ q).trans (max_le (hn 2 (iff_of_false (by decide) hm))
        (hn 3 (iff_of_false (by decide) hm)))
  have hc1 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      (∀ m : Fin 4, (m.val < 2 ↔ k.val < 2) → S.projectedUnitValuation (a m) ≤ S.projectedUnitValuation (a k)) ∧
      (∀ m : Fin 4, (m.val < 2 ↔ l.val < 2) → S.projectedUnitValuation (a m) ≤ S.projectedUnitValuation (a l)) := by
    intro k l hk hl hBlockNe2
    exact ⟨fun m hm => hgen k m l hm.symm hBlockNe2 (hCompare m k l hm),
      fun m hm => hgen l m k hm.symm (by rw [hXSymm]; exact hBlockNe2) (hCompare m l k hm)⟩
  have hMaxProp : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E → ∀ m : Fin 4,
      ((m.val < 2 ↔ k.val < 2) → S.projectedUnitValuation (a m) = S.projectedUnitValuation (a k) →
        S.projectedUnitValuation (logDeriv2 D (a m) - logDeriv2 D (a k)) < S.projectedUnitValuation (logDeriv2 D (a k) - logDeriv2 D (a l))) ∧
      ((m.val < 2 ↔ l.val < 2) → S.projectedUnitValuation (a m) = S.projectedUnitValuation (a l) →
        S.projectedUnitValuation (logDeriv2 D (a m) - logDeriv2 D (a l)) < S.projectedUnitValuation (logDeriv2 D (a k) - logDeriv2 D (a l))) := by
    intro k l hk hl hBlockNe2 m
    obtain ⟨hMaxLe8, hcSpec⟩ := hc1 k l hk hl hBlockNe2
    refine ⟨fun hm hBaseTwoLtOne2 => ?_, fun hm hBaseTwoLtOne2 => ?_⟩
    · have h := hLtAll m k hm
      rw [hX, hBaseTwoLtOne2, ← hBlockNe2, hX] at h
      exact lt_of_scaled_seventh_power_lt h ((hP l).trans (max_le (hMaxLe8 0 (iff_of_true (by decide) hk))
        (hMaxLe8 1 (iff_of_true (by decide) hk))))
    · have hl' : ¬ l.val < 2 := by omega
      have h := hLtAll m l hm
      rw [hX, hBaseTwoLtOne2, ← hBlockNe2, hX, mul_comm (S.projectedUnitValuation (a k)) (S.projectedUnitValuation (a l))] at h
      exact lt_of_scaled_seventh_power_lt                 h ((hQ k).trans (max_le (hcSpec 2 (iff_of_false (by decide) hl'))
        (hcSpec 3 (iff_of_false (by decide) hl'))))
  have hEqVal : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.projectedUnitValuation (a k) = S.projectedUnitValuation (a i0) →
      S.projectedUnitValuation (a l) = S.projectedUnitValuation (a rightIndex4) →
      S.projectedUnitValuation ((logDeriv2 D (a k) - logDeriv2 D (a i0)) - (logDeriv2 D (a l) - logDeriv2 D (a rightIndex4))) <
        S.projectedUnitValuation (logDeriv2 D (a i0) - logDeriv2 D (a rightIndex4)) := by
    intro k l hk hl hBaseValEq hls
    have h1 := (hMaxProp i0 rightIndex4 hi0Lt hj0 hXEq k).1 (iff_of_true hk hi0Lt) hBaseValEq
    have h2 := (hMaxProp i0 rightIndex4 hi0Lt hj0 hXEq l).2 (iff_of_false (by omega) (by omega)) hls
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hsplit : ∀ k l : Fin 4, logDeriv2 D (a k) - logDeriv2 D (a l) = (logDeriv2 D (a i0) - logDeriv2 D (a rightIndex4)) +
      ((logDeriv2 D (a k) - logDeriv2 D (a i0)) - (logDeriv2 D (a l) - logDeriv2 D (a rightIndex4))) := fun k l => by ring
  have hDiffNe : logDeriv2 D (a i0) - logDeriv2 D (a rightIndex4) ≠ 0 := by
    intro h0; apply hENe; rw [← hXEq, hX, h0]; simp
  refine ⟨logDeriv2 D (a i0) - logDeriv2 D (a rightIndex4), hDiffNe, fun d => ?_⟩
  have hMono : ∀ x y : F, S.w d x ≤ S.w d y → S.projectedUnitValuation x ≤ S.projectedUnitValuation y := fun x y h =>
    not_lt.1 fun h' => not_le.2 (four_term_bound_of_multiplicity.direction_lt_of_base_lt10 S d h') h
  have hEqVal2 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.projectedUnitValuation (a k) = S.projectedUnitValuation (a i0) →
      S.projectedUnitValuation (a l) = S.projectedUnitValuation (a rightIndex4) →
      S.projectedUnitValuation (logDeriv2 D (a k) - logDeriv2 D (a l)) = S.projectedUnitValuation (logDeriv2 D (a i0) - logDeriv2 D (a rightIndex4)) ∧
      S.w d (logDeriv2 D (a k) - logDeriv2 D (a l)) = S.w d (logDeriv2 D (a i0) - logDeriv2 D (a rightIndex4)) := by
    intro k l hk hl hBaseValEq hls
    have h := hEqVal k l hk hl hBaseValEq hls
    rw [hsplit k l]
    exact ⟨Valuation.map_add_eq_of_lt_left _ h,
      Valuation.map_add_eq_of_lt_left _ (four_term_bound_of_multiplicity.direction_lt_of_base_lt10 S d h)⟩
  obtain ⟨i, hi, hIZeroOne, hPivotNeZero, hIndex⟩ : ∃ i : Fin 4, i.val < 2 ∧ (i = 0 ∨ i = 1) ∧
      S.w d (a 0) ≤ S.w d (a i) ∧ S.w d (a 1) ≤ S.w d (a i) := by
    by_cases h : S.w d (a 1) ≤ S.w d (a 0)
    · exact ⟨0, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨1, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨j, hj, hjCases, hjProp, hjProp2⟩ : ∃ j : Fin 4, 2 ≤ j.val ∧ (j = 2 ∨ j = 3) ∧
      S.w d (a 2) ≤ S.w d (a j) ∧ S.w d (a 3) ≤ S.w d (a j) := by
    by_cases h : S.w d (a 3) ≤ S.w d (a 2)
    · exact ⟨2, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨3, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨hI1, hJ1⟩ := hc1 i0 rightIndex4 hi0Lt hj0 hXEq
  have hsi : S.projectedUnitValuation (a i) = S.projectedUnitValuation (a i0) := by
    refine le_antisymm (hI1 i (iff_of_true hi hi0Lt)) ?_
    rcases fin_four_eq_zero_or_one hi0Lt with h | h <;> rw [h]
    · exact hMono _ _ hPivotNeZero
    · exact hMono _ _ hIndex
  have hsj : S.projectedUnitValuation (a j) = S.projectedUnitValuation (a rightIndex4) := by
    refine le_antisymm (hJ1 j (iff_of_false (by omega) (by omega))) ?_
    rcases fin_four_eq_two_or_three hj0 with h | h <;> rw [h]
    · exact hMono _ _ hjProp
    · exact hMono _ _ hjProp2
  obtain ⟨hAgreeL2, hAgreeR⟩ := hEqVal2 i j hi hj hsi hsj
  have hXijE : X i j = E := by rw [hX, hsi, hsj, hAgreeL2, ← hX, hXEq]
  have htop : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      S.w d (a k) * S.w d (a l) * S.w d (logDeriv2 D (a k) - logDeriv2 D (a l)) ^ 7 ≤
        S.w d (a i) * S.w d (a j) * S.w d (logDeriv2 D (a i) - logDeriv2 D (a j)) ^ 7 := by
    intro k l hk hl hBlockNe2
    have hBaseValEq : S.projectedUnitValuation (a k) = S.projectedUnitValuation (a i0) :=
      le_antisymm (hI1 k (iff_of_true hk hi0Lt)) ((hc1 k l hk hl hBlockNe2).1 i0 (iff_of_true hi0Lt hk))
    have hls : S.projectedUnitValuation (a l) = S.projectedUnitValuation (a rightIndex4) :=
      le_antisymm (hJ1 l (iff_of_false (by omega) (by omega)))
        ((hc1 k l hk hl hBlockNe2).2 rightIndex4 (iff_of_false (by omega) (by omega)))
    rw [(hEqVal2 k l hk hl hBaseValEq hls).2, hAgreeR]
    refine mul_le_mul_left (mul_le_mul' ?_ ?_) _
    · rcases fin_four_eq_zero_or_one hk with h | h <;> rw [h]
      · exact hPivotNeZero
      · exact hIndex
    · rcases fin_four_eq_two_or_three hl with h | h <;> rw [h]
      · exact hjProp
      · exact hjProp2
  refine ⟨i, j, ⟨hIZeroOne, hjCases, hPivotNeZero, hIndex, hjProp, hjProp2, fun k l => ?_⟩, by rw [hHomogeneousDeriv]; exact hAgreeR⟩
  rw [map_mul, map_mul, map_pow, hHomogeneousDeriv, map_mul, map_mul, map_pow, hHomogeneousDeriv]
  rcases (hmax k l).lt_or_eq with hBlockNe2 | hBlockNe2
  · have h : S.projectedUnitValuation (a k * a l * (logDeriv2 D (a k) - logDeriv2 D (a l)) ^ 7) <
        S.projectedUnitValuation (a i * a j * (logDeriv2 D (a i) - logDeriv2 D (a j)) ^ 7) := by
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, ← hX, ← hX, hXijE]
      exact hBlockNe2
    have h' := four_term_bound_of_multiplicity.direction_lt_of_base_lt10 S d h
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at h'
    exact h'.le
  · by_cases hk : k.val < 2
    · by_cases hl : l.val < 2
      · exact absurd (lt_of_lt_of_le (hBlockNe2 ▸ hLtAll k l (iff_of_true hk hl)) hScaleLe19) (lt_irrefl _)
      · exact htop k l hk (by omega) hBlockNe2
    · by_cases hl : l.val < 2
      · rw [Valuation.map_sub_swap (S.w d) (logDeriv2 D (a k)) (logDeriv2 D (a l)),
          mul_comm (S.w d (a k)) (S.w d (a l))]
        exact htop l k hl (by omega) (by rw [hXSymm]; exact hBlockNe2)
      · exact absurd (lt_of_lt_of_le (hBlockNe2 ▸ hLtAll k l (iff_of_false hk hl)) hScaleLe19) (lt_irrefl _)

theorem matched_solution_pair_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  exists_nondegenerate_index := have ⟨i, j, h⟩ := s.exists_nondegenerate_index; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem local_seventh_power_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [differential_bound_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [differential_bound_perm] using h

theorem dyadic_bound_of_local_hypotheses (hG : LocalAndDirectionalHypotheses) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hl : AuxiliaryValuesBelowRadius D w δ q u) (σ : Perm (Fin 4)) (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D w u) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) < pairMaxRatio w (u ∘ σ) ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) := by
  have hs := matched_solution_pair_comparison hSolution σ
  have hR : pairingGrowth D w δ (u ∘ σ) = pairingGrowth D w δ u := (hG.1.2.1 K F D u hSolution w δ q hw hap hq).2.1 σ
  have hL : AuxiliaryValuesBelowRadius D w δ q (u ∘ σ) := fun τ E hE => by
    rw [hR]
    exact hl (σ * τ) E hE
  have he := local_seventh_power_comparison D w u σ
  exact (hG.1.2.2.2.2.2 K F D (u ∘ σ) hs w δ q hw hap hq hL (he ▸ hz)).1

theorem valuation_order_zero10 : secondaryOrder (0 : Γ) = 0 := by
  unfold secondaryOrder; rw [dif_pos rfl]

theorem order_mul_eq_zero4 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) :
    secondaryOrder (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact valuation_order_zero10
  rcases eq_or_ne b 0 with rfl | hNonneg6
  · rw [mul_zero]; exact valuation_order_zero10
  rw [valuation_order_mul30 ha0 hNonneg6, ha, hb, add_zero]

theorem order_div_eq_zero3 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) :
    secondaryOrder (a / b) = 0 := by
  rw [div_eq_mul_inv]
  refine order_mul_eq_zero4 ha ?_
  rcases eq_or_ne b 0 with rfl | hNonneg6
  · rw [inv_zero]; exact valuation_order_zero10
  rw [valuation_order_inv7 hNonneg6, hb, neg_zero]

theorem order_pow_eq_zero3 {a : Γ} (ha : secondaryOrder a = 0) (n : ℕ) : secondaryOrder (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact valuation_order_one5
  | succ n ih => rw [pow_succ]; exact order_mul_eq_zero4 ih ha

theorem order_max_eq_zero2 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) :
    secondaryOrder (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_eq_zero2 {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0) :
    secondaryOrder (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem order_finset_sup_eq_zero2 {ι : Type} (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, secondaryOrder (f i) = 0) :
    secondaryOrder (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun x => secondaryOrder x = 0) ?_
    (fun a ha b hb => order_max_eq_zero2 ha hb) (fun i _ => h i)
  show secondaryOrder (⊥ : Γ) = 0
  rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le']
  exact valuation_order_zero10

theorem local_order_zero_of_all_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (hw : ∀ g, secondaryOrder (w g) = 0) (δ : F → F)
    (u : Fin 4 → F) : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u) = 0 := by
  have hA : ∀ v : Fin 4 → F, secondaryOrder (supCoordValuation w v) = 0 := fun v =>
    order_finset_sup_eq_zero2 _ _ fun i => hw _
  have hp : ∀ (v : Fin 4 → F) i j, secondaryOrder (ArithmeticCore.DiophantineExamples.pp D w v i j) = 0 := fun v i j =>
    order_div_eq_zero3 (hw _) (order_pow_eq_zero3 (hA v) 2)
  have he : ∀ v : Fin 4 → F, secondaryOrder (ArithmeticCore.DiophantineExamples.pairValuationSup D w v) = 0 := fun v =>
    order_finset_sup_eq_zero2 _ _ fun c => hp v _ _
  have hn : ∀ v : Fin 4 → F, secondaryOrder (ArithmeticCore.DiophantineExamples.pairValuationMax D w v) = 0 := fun v =>
    order_max_eq_zero2 (hp v _ _) (hp v _ _)
  have hs : ∀ v : Fin 4 → F, secondaryOrder (pairMaxRatio w v) = 0 := fun v =>
    order_div_eq_zero3 (order_min_eq_zero2 (order_max_eq_zero2 (hw _)
      (hw _)) (order_max_eq_zero2 (hw _) (hw _))) (hA v)
  have hk : ∀ v : Fin 4 → F, secondaryOrder (ArithmeticCore.DiophantineExamples.normalizedRankWeight D w δ v) = 0 := fun v =>
    order_div_eq_zero3 (hw _) (order_pow_eq_zero3 (hA v) 4)
  have hj : ∀ v : Fin 4 → F, secondaryOrder (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ v) = 0 := by
    intro v
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    split_ifs
    · exact order_mul_eq_zero4 (hw _) (order_pow_eq_zero3 (hA v) 3)
    · exact hk v
    · exact hk _
  have hz : ∀ v : Fin 4 → F, secondaryOrder (ArithmeticCore.DiophantineExamples.localValuationBound D w δ v) = 0 := by
    intro v
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    refine order_max_eq_zero2 (order_max_eq_zero2 ?_ ?_)
      (order_max_eq_zero2 ?_ ?_)
    · exact order_pow_eq_zero3 (order_mul_eq_zero4 (he v) (hn v)) 7
    · refine order_pow_eq_zero3 (order_div_eq_zero3
        (order_mul_eq_zero4 ?_ (order_pow_eq_zero3 (he v) 2))
        (order_pow_eq_zero3 (hs v) 5)) 7
      exact order_pow_eq_zero3 (order_div_eq_zero3 (hw _) (hA v)) 7
    · exact order_mul_eq_zero4 (order_pow_eq_zero3
        (order_mul_eq_zero4 (hs v) (he v)) 6) (order_pow_eq_zero3 (hj v) 8)
    · exact order_pow_eq_zero3 (hj v) 14
  unfold ArithmeticCore.DiophantineExamples.pairingGrowth
  split_ifs
  · exact hz _
  · exact order_pow_eq_zero3 (order_max_eq_zero2 (he u)
      (order_finset_sup_eq_zero2 _ _ fun k => hk _)) 14

theorem nu_perm_expand {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    nu2 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold nu2
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem matched_solution_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  exists_nondegenerate_index := have ⟨i, j, h⟩ := s.exists_nondegenerate_index; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem zero_order_bound_of_local_hypotheses (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (B : Set F) (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (x : C.V)
    (d : (C.S x).Dir) :
    AuxiliaryValuesBelowRadius D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u := by
  obtain ⟨t, ht, -⟩ := C.localSpec x
  have hBaseTwoLtOne2 : (C.S x).projectedUnitValuation 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, hFrobWitness⟩ := hG.1.1.1 K F D u hSolution (C.S x).projectedUnitValuation (C.S x).δ0 t hBaseTwoLtOne2 (C.S x).generatorPencil2 ht.1
  have hDirTwoLtOne : (C.S x).w d 2 < 1 := by
    have := direction_lt_of_base_lt10 (C.S x) d (show (C.S x).projectedUnitValuation 2 < (C.S x).projectedUnitValuation 1 by rw [Valuation.map_one]; exact hBaseTwoLtOne2)
    rwa [Valuation.map_one] at this
  have hcont := hG.1.2.2.1 K F D u hSolution (C.S x) q0 (C.q x) ⟨t, ht⟩ hFrobWitness (C.frob x) d
  have hsy := hG.1.2.1 K F D u hSolution ((C.S x).w d) ((C.S x).δ d) (C.q x d) hDirTwoLtOne ((C.S x).ap d)
    (C.frob x d)
  have hRes2 := hG.1.2.1 K F D u hSolution (C.S x).projectedUnitValuation (C.S x).δ0 q0 hBaseTwoLtOne2 (C.S x).generatorPencil2 hFrobWitness
  have hOrderZero20 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u) = 0 := (hT.2 x).1 d
  have hRadiusInvariant : ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u =
      ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S x).projectedUnitValuation (C.S x).δ0 u :=
    eq_of_dim_eq_of_valuation_order_eq6 hsy.1 hRes2.1 hcont
      (by rw [hOrderZero20, local_order_zero_of_all_zero D (C.S x).projectedUnitValuation (C.S x).real2])
  intro σ E hE
  obtain ⟨Y, -, hY, hYWitness⟩ := ((hT.2 x).2 (σ 0) d).2 (by simp)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsAdmissibleAuxiliaryValue D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold to_absolute_value_apply at hY
  rw [dif_pos hex] at hY
  obtain ⟨hChoose, hτ⟩ := hex.choose_spec
  set τ := hex.choose.1
  set E' := hex.choose.2
  have hRes := (hG.1.2.2.2.1 K F D (u ∘ τ) (matched_solution_order_zero hSolution τ) ((C.S x).w d)
    ((C.S x).δ d) (C.q x d) hDirTwoLtOne ((C.S x).ap d) (C.frob x d)).2 E' hτ
  have hcomp : (u ∘ τ) ∘ ⇑(τ.symm * σ) = u ∘ σ := by
    ext i; simp
  have hdiff := hRes.2 (τ.symm * σ) E (by rw [Perm.mul_apply, ← hChoose]; simp)
    (by rw [hcomp]; exact hE)
  rw [(hG.1.2.1 K F D u hSolution ((C.S x).w d) ((C.S x).δ d) (C.q x d) hDirTwoLtOne ((C.S x).ap d)
    (C.frob x d)).2.1 τ, hRadiusInvariant] at hdiff
  rw [hRadiusInvariant]
  set R := ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S x).projectedUnitValuation (C.S x).δ0 u
  have hRadiusNeZero2 : R ≠ 0 := hRes2.1
  set w := (C.S x).w d
  rw [nu_perm_expand] at hY hdiff ⊢
  rw [hChoose] at hY hdiff
  set A := w ((∏ i, u i) ^ 2 / u (σ 0))
  have hShrink : w 2 ^ 49 * R < R := by
    have h1 : w 2 ^ 49 < 1 := pow_lt_one₀ zero_le' hDirTwoLtOne (by norm_num)
    calc w 2 ^ 49 * R < 1 * R := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hRadiusNeZero2)
      _ = R := one_mul R
  have hmono : ∀ a b : Γ, a ≤ b → (A * a ^ 7) ^ 7 ≤ (A * b ^ 7) ^ 7 := fun a b h =>
    pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) A) 7
  have hValE4 : w E ≤ max (w E') (w (E' - E)) := by
    have := Valuation.map_sub w E' (E' - E)
    rwa [sub_sub_cancel] at this
  calc (A * w E ^ 7) ^ 7 ≤ (A * max (w E') (w (E' - E)) ^ 7) ^ 7 := hmono _ _ hValE4
    _ = max ((A * w E' ^ 7) ^ 7) ((A * w (E' - E) ^ 7) ^ 7) := by
      rcases le_total (w E') (w (E' - E)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
      · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
    _ < R := max_lt (hY.trans_lt hYWitness) (hdiff.trans_lt hShrink)

theorem square_step_coord_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DirectionalValuationSystem p K F D) (u : Fin 4 → F) (a b c e : Fin 4)
    (h : pp D S.projectedUnitValuation u a b < pp D S.projectedUnitValuation u c e) (d : S.Dir) :
    pp D (S.w d) u a b < ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) u := by
  have h0 : S.projectedUnitValuation (u a * u b * logDeriv2 D (u a / u b) ^ 7) < S.projectedUnitValuation (u c * u e * logDeriv2 D (u c / u e) ^ 7) := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (supCoordValuation S.projectedUnitValuation u ^ 2)⁻¹
    simp only [pp] at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hm
    exact absurd h (not_lt.2 hm)
  have h1 := direction_lt_of_base_lt10 S d h0
  have hN : supCoordValuation (S.w d) u ≠ 0 := by
    intro hz
    have hc : S.w d (u c) ≤ 0 := Finset.sup_le_iff.1 (le_of_eq hz) c (Finset.mem_univ c)
    have hc0 : u c = 0 := (Valuation.zero_iff _).1 (le_antisymm hc zero_le')
    rw [hc0] at h1
    simp at h1
  have h2 : pp D (S.w d) u a b < pp D (S.w d) u c e := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (supCoordValuation (S.w d) u ^ 2)
    simp only [pp] at hm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at hm
    exact absurd h1 (not_lt.2 hm)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (c, e)))

theorem square_step_permuted_coord_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DirectionalValuationSystem p K F D) (u : Fin 4 → F) (σ : Perm (Fin 4))
    (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) (d : S.Dir) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D (S.w d) (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax at hz ⊢
  rw [differential_bound_perm, differential_bound_perm] at hz ⊢
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
  have hc' : ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u = pp D S.projectedUnitValuation u c.1 c.2 := hc
  rw [hc', max_lt_iff] at hz
  exact max_lt (square_step_coord_estimate S u _ _ _ _ hz.1 d)
    (square_step_coord_estimate S u _ _ _ _ hz.2 d)

theorem fin_four_perm_decomposition : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ a b c : Bool,
    σ = swap 1 i.succ * ((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1)) := by
  decide

theorem local_swap_first_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    pp D w a i j = pp D w a j i := by
  have h : logDeriv2 D (a j / a i) = -logDeriv2 D (a i / a j) := by
    rw [← inv_div]
    unfold logDeriv2
    rw [Derivation.leibniz_inv, smul_eq_mul]
    rcases eq_or_ne (a i / a j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold pp
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (a j) (a i)]

theorem local_swap_second_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (a ∘ π) = ArithmeticCore.DiophantineExamples.pairValuationSup D w a := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    show pp D w (a ∘ π) c.1 c.2 ≤ _
    rw [differential_bound_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [differential_bound_perm] using h

theorem local_pair_exchange_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (pairMaxRatio w (y ∘ swap 0 1) = pairMaxRatio w y ∧ ArithmeticCore.DiophantineExamples.pairValuationMax D w (y ∘ swap 0 1) = ArithmeticCore.DiophantineExamples.pairValuationMax D w y) ∧
    (pairMaxRatio w (y ∘ swap 2 3) = pairMaxRatio w y ∧ ArithmeticCore.DiophantineExamples.pairValuationMax D w (y ∘ swap 2 3) = ArithmeticCore.DiophantineExamples.pairValuationMax D w y) ∧
    (pairMaxRatio w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = pairMaxRatio w y ∧
      ArithmeticCore.DiophantineExamples.pairValuationMax D w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = ArithmeticCore.DiophantineExamples.pairValuationMax D w y) := by
  have a0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have a1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have a2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have a3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hInitialDim : (swap (2 : Fin 4) 3) 0 = 0 := by decide
  have valuation_second_log_deriv_diff_eq_one : (swap (2 : Fin 4) 3) 1 = 1 := by decide
  have hSwap2 : (swap (2 : Fin 4) 3) 2 = 3 := by decide
  have hSwap3 : (swap (2 : Fin 4) 3) 3 = 2 := by decide
  have c0 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have c1 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have c2 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have hFineThree : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold pairMaxRatio
    rw [coord_sup_perm]
    simp only [Function.comp_apply, a0, a1, a2, a3]
    rw [max_comm (w (y 1))]
  · unfold ArithmeticCore.DiophantineExamples.pairValuationMax
    rw [differential_bound_perm, differential_bound_perm, a0, a1, a2, a3, local_swap_first_pair_bound D w y 1 0]
  · unfold pairMaxRatio
    rw [coord_sup_perm]
    simp only [Function.comp_apply, hInitialDim, valuation_second_log_deriv_diff_eq_one, hSwap2, hSwap3]
    rw [max_comm (w (y 3))]
  · unfold ArithmeticCore.DiophantineExamples.pairValuationMax
    rw [differential_bound_perm, differential_bound_perm, hInitialDim, valuation_second_log_deriv_diff_eq_one, hSwap2, hSwap3, local_swap_first_pair_bound D w y 3 2]
  · unfold pairMaxRatio
    rw [coord_sup_perm]
    simp only [Function.comp_apply, c0, c1, c2, hFineThree]
    rw [min_comm]
  · unfold ArithmeticCore.DiophantineExamples.pairValuationMax
    rw [differential_bound_perm, differential_bound_perm, c0, c1, c2, hFineThree, max_comm]

theorem local_pair_symmetry_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) (a b c : Bool) :
    pairMaxRatio w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = pairMaxRatio w y ∧
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = ArithmeticCore.DiophantineExamples.pairValuationMax D w y := by
  have e : ∀ (g : Perm (Fin 4)) (t : Bool), (∀ z : Fin 4 → F, pairMaxRatio w (z ∘ g) = pairMaxRatio w z ∧
      ArithmeticCore.DiophantineExamples.pairValuationMax D w (z ∘ g) = ArithmeticCore.DiophantineExamples.pairValuationMax D w z) → ∀ z : Fin 4 → F,
      pairMaxRatio w (z ∘ ⇑(if t then g else 1)) = pairMaxRatio w z ∧
      ArithmeticCore.DiophantineExamples.pairValuationMax D w (z ∘ ⇑(if t then g else 1)) = ArithmeticCore.DiophantineExamples.pairValuationMax D w z := by
    intro g t h z
    cases t
    · simp
    · simpa using h z
  have g1 := e _ a fun z => (local_pair_exchange_bound D w z).1
  have g2 := e _ b fun z => (local_pair_exchange_bound D w z).2.1
  have hE2 := e _ c fun z => (local_pair_exchange_bound D w z).2.2
  rw [Perm.coe_mul, Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  exact ⟨((hE2 _).1.trans (g2 _).1).trans (g1 _).1, ((hE2 _).2.trans (g2 _).2).trans (g1 _).2⟩

theorem solution_permutation_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (π : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ π) where
  eq := by rw [← hSolution.eq]; exact Equiv.sum_comp π u
  ne k := hSolution.ne (π k)
  off k l h := hSolution.off (π k) (π l) (π.injective.ne h)
  exists_nondegenerate_index := by
    obtain ⟨k, l, h⟩ := hSolution.exists_nondegenerate_index
    exact ⟨π.symm k, π.symm l, by simpa using h⟩

theorem local_quadratic_correction_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hl : AuxiliaryValuesBelowRadius D w δ q u) (π : Perm (Fin 4)) (hR : pairingGrowth D w δ (u ∘ π) = pairingGrowth D w δ u) :
    AuxiliaryValuesBelowRadius D w δ q (u ∘ π) := by
  intro σ E hE
  rw [hR]
  exact hl (π * σ) E hE

theorem mul_generator_pow_mem_bounded_products {F : Type} [Field F] {N : ℕ} {L : List F} {g a : F}
    (hg : g ∈ boundedLaurentProducts N L) (ha : a ∈ L) (h0 : a ≠ 0) (n : ℤ) :
    g * a ^ n ∈ boundedLaurentProducts (N + n.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨t, rfl⟩ := List.get_of_mem ha
  refine ⟨(e + Pi.single t n : Fin L.length → ℤ), fun s => ?_, ?_⟩
  · have h1 := he s
    have h2 : |(Pi.single t n : Fin L.length → ℤ) s| ≤ |n| := by
      rw [Pi.single_apply]; split_ifs <;> simp
    rw [Pi.add_apply, Nat.cast_add, Int.natCast_natAbs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h3 : ∀ s, L.get s ^ ((e + Pi.single t n : Fin L.length → ℤ) s) =
        L.get s ^ e s * L.get s ^ (Pi.single t n : Fin L.length → ℤ) s := by
      intro s
      by_cases hs : s = t
      · subst hs; rw [Pi.add_apply, zpow_add₀ h0]
      · simp [hs]
    rw [Finset.prod_congr rfl fun s _ => h3 s, Finset.prod_mul_distrib,
      Finset.prod_eq_single (f := fun s => L.get s ^ (Pi.single t n : Fin L.length → ℤ) s) t
        (fun s _ hs => by simp [hs]) (by simp)]
    simp

theorem mem_bounded_products_of_le {F : Type} [Field F] {N M : ℕ} {L : List F} (h : N ≤ M)
    {g : F} (hg : g ∈ boundedLaurentProducts N L) : g ∈ boundedLaurentProducts M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun s => (he s).trans (by exact_mod_cast h), rfl⟩

theorem valuation_order_div9 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    secondaryOrder (a / b) = secondaryOrder a - secondaryOrder b := by
  rw [div_eq_mul_inv, four_term_bound_of_multiplicity.valuation_order_mul30 ha (inv_ne_zero hb), valuation_order_inv7 hb]; ring

theorem coord_expression_mem_bounded_products {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (w : Valuation F Γ) (δ q : F → F)
    (i : Fin 3)
    (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing i u) < ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u))
    (hRadiusNe : pairingGrowth D w δ (permutePairing i u) ≠ 0) (hOrderZero20 : secondaryOrder (pairingGrowth D w δ (permutePairing i u)) = 0)
    (hNN : ¬ LocalConfiguration D w (permutePairing i u) →
      pairingGrowth D w δ (permutePairing i u) = (pairMaxRatio w (permutePairing i u) * ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u)) ^ 14)
    (hRadiusEq6 : LocalConfiguration D w (permutePairing i u) →
      pairingGrowth D w δ (permutePairing i u) = (pairMaxRatio w (permutePairing i u) * ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u)) ^ 6 *
        ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (permutePairing i u) ^ 8 ∧
      ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (permutePairing i u) < pairMaxRatio w (permutePairing i u) * ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u))
    (hExistsSubalg : (∃ R : Subalgebra K F, (∀ g ∈ ArithmeticCore.DiophantineExamples.base_proof u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ secondaryOrder (w g)) ∨
      ∀ g ∈ extendedComparisonSet D δ q u, g ≠ 0 → w g ≤ 1 → 0 ≤ secondaryOrder (w g)) :
    0 ≤ secondaryOrder (pairMaxRatio w (permutePairing i u) / ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u)) := by
  have hu' : ∀ k, permutePairing i u k ≠ 0 := fun k => hu _
  have hw : ∀ k, w (permutePairing i u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (hu' k)
  have hNe : ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hz)
  have hDegNe6 : pairMaxRatio w (permutePairing i u) ≠ 0 := coord_value_ne_zero w _ hu'
  have hProdNe6 : pairMaxRatio w (permutePairing i u) * ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u) ≠ 0 := mul_ne_zero hDegNe6 hNe
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => w (permutePairing i u l))
  have hnA : supCoordValuation w (permutePairing i u) = w (permutePairing i u k) := hk
  obtain ⟨p, hp⟩ : ∃ p, min (max (w (permutePairing i u 0)) (w (permutePairing i u 1)))
      (max (w (permutePairing i u 2)) (w (permutePairing i u 3))) = w (permutePairing i u p) := by
    rcases min_choice (max (w (permutePairing i u 0)) (w (permutePairing i u 1)))
      (max (w (permutePairing i u 2)) (w (permutePairing i u 3))) with h | h <;> rw [h]
    · rcases max_choice (w (permutePairing i u 0)) (w (permutePairing i u 1)) with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases max_choice (w (permutePairing i u 2)) (w (permutePairing i u 3)) with h' | h' <;> rw [h']
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  have hScaleEq19 : pairMaxRatio w (permutePairing i u) = w (permutePairing i u p / permutePairing i u k) := by
    rw [pairMaxRatio, hp, hnA, map_div₀]
  have hRatioLe : w (permutePairing i u p / permutePairing i u k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (hw k)), ← hnA]
    exact Finset.le_sup (f := fun l => w (permutePairing i u l)) (Finset.mem_univ p)
  obtain ⟨⟨idxP, jIdx2⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w (permutePairing i u) c.1 c.2)
  have hFEq9 : ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u) = w (permutePairing i u idxP * permutePairing i u jIdx2 *
      logDeriv2 D (permutePairing i u idxP / permutePairing i u jIdx2) ^ 7 / permutePairing i u k ^ 2) := by
    have e : ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u) = pp D w (permutePairing i u) idxP jIdx2 := hij
    rw [e, pp, hnA, map_div₀, map_pow]
  have hom : logDeriv2 D (permutePairing i u idxP / permutePairing i u jIdx2) ≠ 0 := by
    intro h0; apply hNe; rw [hFEq9, h0]; simp
  have hDegBound55 : 0 ≤ secondaryOrder (pairMaxRatio w (permutePairing i u)) := by
    rw [hScaleEq19]
    rcases hExistsSubalg with ⟨R, hb, hc⟩ | hg
    · refine (hc _ ?_).2.2
      rw [div_eq_mul_inv]
      exact R.mul_mem (hb _ (Or.inl ⟨_, rfl⟩)).1 (hb _ (Or.inl ⟨_, rfl⟩)).2
    · exact hg _ (four_term_bound_of_multiplicity.nonzero_coord_log_deriv_identity D u hu _ _ δ q) (div_ne_zero (hu' p) (hu' k)) hRatioLe
  have hOrderNonpos4 : secondaryOrder (pairMaxRatio w (permutePairing i u) * ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u)) ≤ 0 := by
    by_cases hN : LocalConfiguration D w (permutePairing i u)
    · obtain ⟨hR, hlt⟩ := hRadiusEq6 hN
      have hSizeNe : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (permutePairing i u) ≠ 0 := by
        intro h0; apply hRadiusNe; rw [hR, h0]; simp
      rw [hR, four_term_bound_of_multiplicity.valuation_order_mul30 (pow_ne_zero _ hProdNe6) (pow_ne_zero _ hSizeNe), valuation_order_pow5 hProdNe6,
        valuation_order_pow5 hSizeNe] at hOrderZero20
      push_cast at hOrderZero20
      have hWEq12 : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (permutePairing i u) =
          w ((∏ l, permutePairing i u l) * ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ (permutePairing i u) ^ 7 * permutePairing i u k ^ 3) := by
        rw [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, if_pos hN, hnA, ← map_pow, ← Valuation.map_mul]
      have hSymNe : ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ (permutePairing i u) ≠ 0 := by
        intro h0; apply hSizeNe; rw [hWEq12, h0]; simp
      rcases hExistsSubalg with ⟨R, hb, hc⟩ | hg
      · have hU : ∀ l, permutePairing i u l ∈ R ∧ (permutePairing i u l)⁻¹ ∈ R := fun l => hb _ (Or.inl ⟨_, rfl⟩)
        have hS : permutePairing i u 0 + permutePairing i u 1 ∈ R ∧ (permutePairing i u 0 + permutePairing i u 1)⁻¹ ∈ R :=
          hb _ (Or.inr ⟨_, _, rfl⟩)
        have hDivMem7 : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb' => by
          rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
        have h2 : (2 : F)⁻¹ ∈ R := by
          have := R.algebraMap_mem ((2 : K)⁻¹); rwa [map_inv₀, map_ofNat] at this
        have hg1 : permutePairing i u 1 / permutePairing i u 3 ∈ R := hDivMem7 _ _ (hU 1).1 (hU 3).2
        have hInvMem : (permutePairing i u 1 / permutePairing i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact hDivMem7 _ _ (hU 3).1 (hU 1).2
        have hNormalizedRatio : (permutePairing i u 0 + permutePairing i u 1) / permutePairing i u 3 ∈ R := hDivMem7 _ _ hS.1 (hU 3).2
        have hSumInvMem : ((permutePairing i u 0 + permutePairing i u 1) / permutePairing i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact hDivMem7 _ _ (hU 3).1 hS.2
        have hSymMem : ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ (permutePairing i u) ∈ R := by
          unfold ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol ArithmeticCore.DiophantineExamples.halfSymbol ArithmeticCore.ValuationComplexes.symbol
          refine hDivMem7 _ _ (R.mul_mem hS.1 (hDivMem7 _ _ (hDivMem7 _ _ (R.sub_mem
            (R.mul_mem (hc _ hg1).2.1 (hc _ hNormalizedRatio).1) (R.mul_mem (hc _ hNormalizedRatio).2.1 (hc _ hg1).1)) ?_)
            h2)) ?_
          · rw [mul_inv]; exact R.mul_mem hInvMem hSumInvMem
          · rw [mul_inv]; exact R.mul_mem (hU 1).2 (hU 3).2
        have hj : 0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (permutePairing i u)) := by
          rw [hWEq12]
          exact (hc _ (R.mul_mem (R.mul_mem (R.prod_mem fun l _ => (hU l).1) (R.pow_mem hSymMem _))
            (R.pow_mem (hU k).1 _))).2.2
        omega
      · have hL : ∀ l, permutePairing i u l ∈
            (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => ArithmeticCore.DiophantineExamples.auxiliaryComparisonValues D δ q (u ∘ σ)) :=
          fun l => List.mem_append_left _ (four_term_bound_of_multiplicity.coord_mem_cone_generators2 D δ u _)
        have hSymMemList : ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ (permutePairing i u) ∈
            (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => ArithmeticCore.DiophantineExamples.auxiliaryComparisonValues D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold ArithmeticCore.DiophantineExamples.comparisonList
          exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        have hBlockMem : logDeriv2 D (permutePairing i u idxP / permutePairing i u jIdx2) ∈
            (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => ArithmeticCore.DiophantineExamples.auxiliaryComparisonValues D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold ArithmeticCore.DiophantineExamples.comparisonList
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨(swap 1 i.succ) idxP, List.mem_finRange _, ?_⟩))
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.2 ⟨(swap 1 i.succ) jIdx2, rfl⟩))
        have h1 : (1 : F) ∈ boundedLaurentProducts 0
            (ArithmeticCore.DiophantineExamples.comparisonList D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => ArithmeticCore.DiophantineExamples.auxiliaryComparisonValues D δ q (u ∘ σ)) :=
          ⟨0, fun s => by simp, by simp⟩
        have hm0 := mul_generator_pow_mem_bounded_products h1 (hL 0) (hu' 0) 1
        have hm1 := mul_generator_pow_mem_bounded_products hm0 (hL 1) (hu' 1) 1
        have hMaxDiv := mul_generator_pow_mem_bounded_products hm1 (hL 2) (hu' 2) 1
        have hMemStep1 := mul_generator_pow_mem_bounded_products hMaxDiv (hL 3) (hu' 3) 1
        have hBoundedProduct := mul_generator_pow_mem_bounded_products hMemStep1 hSymMemList hSymNe 7
        have hMemStep2 := mul_generator_pow_mem_bounded_products hBoundedProduct (hL k) (hu' k) 6
        have hMemStep3 := mul_generator_pow_mem_bounded_products hMemStep2 (hL p) (hu' p) (-1)
        have hMemStep4 := mul_generator_pow_mem_bounded_products hMemStep3 (hL idxP) (hu' idxP) (-1)
        have hMemStep5 := mul_generator_pow_mem_bounded_products hMemStep4 (hL jIdx2) (hu' jIdx2) (-1)
        have hm := mul_generator_pow_mem_bounded_products hMemStep5 hBlockMem hom (-7)
        have hBoundedProduct := mem_bounded_products_of_le (M := 400) (by norm_num) hm
        have heq : (1 : F) * permutePairing i u 0 ^ (1 : ℤ) * permutePairing i u 1 ^ (1 : ℤ) * permutePairing i u 2 ^ (1 : ℤ) *
            permutePairing i u 3 ^ (1 : ℤ) * ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ (permutePairing i u) ^ (7 : ℤ) *
            permutePairing i u k ^ (6 : ℤ) * permutePairing i u p ^ (-1 : ℤ) * permutePairing i u idxP ^ (-1 : ℤ) *
            permutePairing i u jIdx2 ^ (-1 : ℤ) * logDeriv2 D (permutePairing i u idxP / permutePairing i u jIdx2) ^ (-7 : ℤ) =
            ((∏ l, permutePairing i u l) * ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ (permutePairing i u) ^ 7 * permutePairing i u k ^ 3) /
            (permutePairing i u p / permutePairing i u k * (permutePairing i u idxP * permutePairing i u jIdx2 *
              logDeriv2 D (permutePairing i u idxP / permutePairing i u jIdx2) ^ 7 / permutePairing i u k ^ 2)) := by
          rw [Fin.prod_univ_four]
          have := hu' 0; have := hu' 1; have := hu' 2; have := hu' 3; have := hu' k
          have := hu' p; have := hu' idxP; have := hu' jIdx2
          simp only [zpow_neg, zpow_ofNat]
          field_simp
        have hValBound : w (((∏ l, permutePairing i u l) * ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ (permutePairing i u) ^ 7 * permutePairing i u k ^ 3) /
            (permutePairing i u p / permutePairing i u k * (permutePairing i u idxP * permutePairing i u jIdx2 *
              logDeriv2 D (permutePairing i u idxP / permutePairing i u jIdx2) ^ 7 / permutePairing i u k ^ 2))) =
            ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ (permutePairing i u) / (pairMaxRatio w (permutePairing i u) * ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i u)) := by
          rw [map_div₀, ← hWEq12, Valuation.map_mul, ← hScaleEq19, ← hFEq9]
        have hSumValLt := hlt
        rw [← div_lt_one₀ (zero_lt_iff.2 hProdNe6), ← hValBound] at hSumValLt
        have hg0 : ((∏ l, permutePairing i u l) * ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D δ (permutePairing i u) ^ 7 * permutePairing i u k ^ 3) /
            (permutePairing i u p / permutePairing i u k * (permutePairing i u idxP * permutePairing i u jIdx2 *
              logDeriv2 D (permutePairing i u idxP / permutePairing i u jIdx2) ^ 7 / permutePairing i u k ^ 2)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hValBound; exact div_ne_zero hSizeNe hProdNe6 hValBound.symm
        have hOrderZero19 := hg _ (by rw [← heq]; exact hBoundedProduct) hg0 hSumValLt.le
        rw [hValBound, valuation_order_div9 hSizeNe hProdNe6] at hOrderZero19
        omega
    · have hR := hNN hN
      rw [hR, valuation_order_pow5 hProdNe6] at hOrderZero20
      push_cast at hOrderZero20
      omega
  rw [valuation_order_div9 hDegNe6 hNe]
  rw [four_term_bound_of_multiplicity.valuation_order_mul30 hDegNe6 hNe] at hOrderNonpos4
  omega

theorem permutation_bound_of_local_hypotheses (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4)) (x : C.V)
    (d : (C.S x).Dir) (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e')
    (hActiveBounded2 : AuxiliaryValuesBelowRadius D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u)
    (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S x).w d) (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S x).w d) u) :
    0 ≤ secondaryOrder (pairMaxRatio ((C.S x).w d) (u ∘ σ) / ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S x).w d) (u ∘ σ)) := by
  obtain ⟨-, hGPart, -, -, -, hGlobalEstimate2⟩ := hG.1
  have hu : ∀ k, u k ≠ 0 := hSolution.ne
  have hDirTwoLtOne : (C.S x).w d 2 < 1 := by
    have h := four_term_bound_of_multiplicity.direction_lt_of_base_lt10 (C.S x) d (g := (2 : F)) (h := 1)
      (by simpa using (C.S x).small)
    simpa using h
  obtain ⟨i, a, b, c, hσ⟩ := fin_four_perm_decomposition σ
  obtain ⟨hBoundA3, hBoundB2⟩ := local_pair_symmetry_bound D ((C.S x).w d) (permutePairing i u) a b c
  have hcomp : u ∘ ⇑σ = permutePairing i u ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4)) := by
    rw [hσ, Perm.coe_mul]; rfl
  have hτ : permutePairing i u = u ∘ ⇑(swap 1 i.succ : Perm (Fin 4)) := rfl
  have hMatched : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (permutePairing i u) := by
    rw [hτ]; exact solution_permutation_relation hSolution _
  have hEqF : ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S x).w d) (permutePairing i u) = ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S x).w d) u := by
    rw [hτ]; exact local_swap_second_pair_bound D _ u _
  have hS := hGPart K F D u hSolution ((C.S x).w d) ((C.S x).δ d) (C.q x d) hDirTwoLtOne ((C.S x).ap d)
    (C.frob x d)
  have hRadiusInvariant : pairingGrowth D ((C.S x).w d) ((C.S x).δ d) (permutePairing i u) = pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u := by
    rw [hτ]; exact hS.2.1 _
  have hz' : ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S x).w d) (permutePairing i u) <
      ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S x).w d) (permutePairing i u) := by
    rw [hEqF, ← hBoundB2, ← hcomp]; exact hz
  have hBounded : AuxiliaryValuesBelowRadius D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (permutePairing i u) :=
    local_quadratic_correction_estimate hActiveBounded2 (swap 1 i.succ) (hS.2.1 _)
  obtain ⟨-, hNN, hRadiusEq6⟩ := hGlobalEstimate2 K F D (permutePairing i u) hMatched _ _ _ hDirTwoLtOne ((C.S x).ap d) (C.frob x d)
    hBounded hz'
  have hOrderZero20 : secondaryOrder (pairingGrowth D ((C.S x).w d) ((C.S x).δ d) (permutePairing i u)) = 0 := by
    rw [hRadiusInvariant]; exact (hT.2 x).1 d
  have hRadiusNe : pairingGrowth D ((C.S x).w d) ((C.S x).δ d) (permutePairing i u) ≠ 0 := by rw [hRadiusInvariant]; exact hS.1
  have hExistsSubalg : (∃ R : Subalgebra K F, (∀ g ∈ ArithmeticCore.DiophantineExamples.base_proof u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ d g ∈ R ∧ 0 ≤ secondaryOrder ((C.S x).w d g)) ∨
      ∀ g ∈ extendedComparisonSet D ((C.S x).δ d) (C.q x d) u, g ≠ 0 → (C.S x).w d g ≤ 1 →
        0 ≤ secondaryOrder ((C.S x).w d g) := by
    rcases C.kinds x d with hE | ⟨R, hb, hc⟩ | ⟨v, hWitness, -, -, -, hValuationBounds⟩
    · exact absurd hE hd
    · exact .inl ⟨R, fun g hg => hb g (hB hg),
        fun g hg => ⟨(hc g hg).1, (hc g hg).2.1, (hc g hg).2.2.2⟩⟩
    · refine .inr fun g hg hg0 hle => ?_
      obtain ⟨h1, h2⟩ := hValuationBounds g hg
      have hVGNe : v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
      have hv1 := h2 hle
      rw [h1]
      rw [four_term_bound_of_multiplicity.le_iff_dim_lt_or_eq_and_order_ge3 hVGNe one_ne_zero] at hv1
      rcases hv1 with h | ⟨-, h⟩
      · rw [hWitness.1 g, four_term_bound_of_multiplicity.dim_one20] at h; exact absurd h (lt_irrefl _)
      · rwa [four_term_bound_of_multiplicity.valuation_order_one5] at h
  have hRes5 := coord_expression_mem_bounded_products D u hu ((C.S x).w d) ((C.S x).δ d) (C.q x d) i hz'
    hRadiusNe hOrderZero20 (fun h => (hNN h).2) (fun h => ⟨(hRadiusEq6 h).1, (hRadiusEq6 h).2.1⟩) hExistsSubalg
  rw [hcomp, hBoundA3, local_swap_second_pair_bound]
  exact hRes5

theorem log_deriv_div_eq_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem local_coord_max_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (k l : Fin 4) :
    pp D v a k l = v (a k) * v (a l) * v (logDeriv2 D (a k) - logDeriv2 D (a l)) ^ 7 / supCoordValuation v a ^ 2 := by
  unfold pp
  rw [log_deriv_div_eq_sub D (ha k) (ha l), Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow]

theorem coord_sup_eq_max_four {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) :
    supCoordValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := by
  unfold supCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)

theorem local_first_pair_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (h1 : v (logDeriv2 D (a 2) - logDeriv2 D (a 3)) < v (logDeriv2 D (a 1) - logDeriv2 D (a 3)))
    (h2 : v (logDeriv2 D (a 0) - logDeriv2 D (a 1)) < v (logDeriv2 D (a 1) - logDeriv2 D (a 3)))
    (h3 : v (a 0 * a 1 * (logDeriv2 D (a 0) - logDeriv2 D (a 1)) ^ 7) <
      v (a 1 * a 3 * (logDeriv2 D (a 1) - logDeriv2 D (a 3)) ^ 7))
    (h4 : v (a 2 * a 3 * (logDeriv2 D (a 2) - logDeriv2 D (a 3)) ^ 7) <
      v (a 1 * a 3 * (logDeriv2 D (a 1) - logDeriv2 D (a 3)) ^ 7)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D v a = pairMaxRatio v a * v (logDeriv2 D (a 1) - logDeriv2 D (a 3)) ^ 7 := by
  obtain ⟨m, hm⟩ : ∃ m, v (logDeriv2 D (a 1) - logDeriv2 D (a 3)) = m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, max (v (a 0)) (v (a 1)) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, max (v (a 2)) (v (a 3)) = Q := ⟨_, rfl⟩
  have hN : supCoordValuation v a = max P Q := by rw [coord_sup_eq_max_four, hP, hQ]
  have hQNe : Q ≠ 0 := by
    rw [← hQ]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (ha 2)))
      (le_max_left _ _))
  have hMaxNe : max P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hQNe) (le_max_right _ _))
  have hMaxNe12 : supCoordValuation v a ≠ 0 := by rw [hN]; exact hMaxNe
  have hV12 : v (logDeriv2 D (a 1) - logDeriv2 D (a 2)) = m := by
    rw [show logDeriv2 D (a 1) - logDeriv2 D (a 2) = (logDeriv2 D (a 1) - logDeriv2 D (a 3)) - (logDeriv2 D (a 2) - logDeriv2 D (a 3))
      by ring, Valuation.map_sub_eq_of_lt_left v h1, hm]
  have hV03 : v (logDeriv2 D (a 0) - logDeriv2 D (a 3)) = m := by
    rw [show logDeriv2 D (a 0) - logDeriv2 D (a 3) = (logDeriv2 D (a 0) - logDeriv2 D (a 1)) + (logDeriv2 D (a 1) - logDeriv2 D (a 3))
      by ring, Valuation.map_add_eq_of_lt_right v h2, hm]
  have hV02 : v (logDeriv2 D (a 0) - logDeriv2 D (a 2)) = m := by
    rw [show logDeriv2 D (a 0) - logDeriv2 D (a 2) = (logDeriv2 D (a 0) - logDeriv2 D (a 1)) + (logDeriv2 D (a 1) - logDeriv2 D (a 2))
      by ring, Valuation.map_add_eq_of_lt_right v (by rw [hV12, ← hm]; exact h2), hV12]
  have hV20 : v (logDeriv2 D (a 2) - logDeriv2 D (a 0)) = m := by rw [Valuation.map_sub_swap, hV02]
  have hV30 : v (logDeriv2 D (a 3) - logDeriv2 D (a 0)) = m := by rw [Valuation.map_sub_swap, hV03]
  have hV21 : v (logDeriv2 D (a 2) - logDeriv2 D (a 1)) = m := by rw [Valuation.map_sub_swap, hV12]
  have hV31 : v (logDeriv2 D (a 3) - logDeriv2 D (a 1)) = m := by rw [Valuation.map_sub_swap, hm]
  have hV10 : v (logDeriv2 D (a 1) - logDeriv2 D (a 0)) = v (logDeriv2 D (a 0) - logDeriv2 D (a 1)) :=
    Valuation.map_sub_swap _ _ _
  have hV32 : v (logDeriv2 D (a 3) - logDeriv2 D (a 2)) = v (logDeriv2 D (a 2) - logDeriv2 D (a 3)) :=
    Valuation.map_sub_swap _ _ _
  simp only [Valuation.map_mul, Valuation.map_pow, hm] at h3 h4
  have p0 : v (a 0) ≤ P := hP ▸ le_max_left _ _
  have p1 : v (a 1) ≤ P := hP ▸ le_max_right _ _
  have hA2Le : v (a 2) ≤ Q := hQ ▸ le_max_left _ _
  have hA3Le : v (a 3) ≤ Q := hQ ▸ le_max_right _ _
  have h13 : v (a 1) * v (a 3) * m ^ 7 ≤ P * Q * m ^ 7 := mul_le_mul' (mul_le_mul' p1 hA3Le) le_rfl
  have hX : ∀ k l : Fin 4,
      v (a k) * v (a l) * v (logDeriv2 D (a k) - logDeriv2 D (a l)) ^ 7 ≤ P * Q * m ^ 7 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le)
      | exact (h3.trans_le h13).le
      | (rw [hV10, mul_comm (v (a 1))]; exact (h3.trans_le h13).le)
      | exact (h4.trans_le h13).le
      | (rw [hV32, mul_comm (v (a 3))]; exact (h4.trans_le h13).le)
      | (rw [hV02]; exact mul_le_mul' (mul_le_mul' p0 hA2Le) le_rfl)
      | (rw [hV03]; exact mul_le_mul' (mul_le_mul' p0 hA3Le) le_rfl)
      | (rw [hV12]; exact mul_le_mul' (mul_le_mul' p1 hA2Le) le_rfl)
      | (rw [hm]; exact h13)
      | (rw [hV20, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p0 hA2Le) le_rfl)
      | (rw [hV30, mul_comm (v (a 3))]; exact mul_le_mul' (mul_le_mul' p0 hA3Le) le_rfl)
      | (rw [hV21, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p1 hA2Le) le_rfl)
      | (rw [hV31, mul_comm (v (a 3))]; exact h13)
  have hDegBound55 : pairMaxRatio v a * m ^ 7 = P * Q * m ^ 7 / supCoordValuation v a ^ 2 := by
    unfold pairMaxRatio
    rw [hP, hQ, hN, ← min_mul_max P Q]
    field_simp
  rw [hm, hDegBound55]
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [local_coord_max_estimate D v a ha]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hMaxNe12))).2 (hX c.1 c.2)
  · rcases max_choice (v (a 0)) (v (a 1)) with hi | hi <;> rw [hP] at hi <;>
    rcases max_choice (v (a 2)) (v (a 3)) with hj | hj <;> rw [hQ] at hj
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 2
      rw [local_coord_max_estimate D v a ha, hV02, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 3
      rw [local_coord_max_estimate D v a ha, hV03, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 2
      rw [local_coord_max_estimate D v a ha, hV12, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 3
      rw [local_coord_max_estimate D v a ha, hm, ← hi, ← hj]

theorem local_second_pair_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (hRatioDerivZero : v (a 0) = v (a 1)) (hLtMax : v (a 0) < supCoordValuation v a) (h2 : v (a 2) = supCoordValuation v a)
    (h3 : v (a 3) = supCoordValuation v a)
    (ht : ArithmeticCore.DiophantineExamples.pairValuationMax D v a < pairMaxRatio v a ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D v a) :
    v (logDeriv2 D (a 2) - logDeriv2 D (a 3)) < v (logDeriv2 D (a 1) - logDeriv2 D (a 3)) ∧
    v (logDeriv2 D (a 0) - logDeriv2 D (a 1)) < v (logDeriv2 D (a 1) - logDeriv2 D (a 3)) ∧
    v (a 0 * a 1 * (logDeriv2 D (a 0) - logDeriv2 D (a 1)) ^ 7) <
      v (a 1 * a 3 * (logDeriv2 D (a 1) - logDeriv2 D (a 3)) ^ 7) ∧
    v (a 2 * a 3 * (logDeriv2 D (a 2) - logDeriv2 D (a 3)) ^ 7) <
      v (a 1 * a 3 * (logDeriv2 D (a 1) - logDeriv2 D (a 3)) ^ 7) := by
  have hpp := local_coord_max_estimate D v a ha
  obtain ⟨N, hN⟩ : ∃ N, supCoordValuation v a = N := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v (a 0) = s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, v (logDeriv2 D (a 1) - logDeriv2 D (a 3)) = B := ⟨_, rfl⟩
  obtain ⟨e01, hValE4⟩ : ∃ E, v (logDeriv2 D (a 0) - logDeriv2 D (a 1)) = E := ⟨_, rfl⟩
  obtain ⟨E2, hE23⟩ : ∃ E, v (logDeriv2 D (a 2) - logDeriv2 D (a 3)) = E := ⟨_, rfl⟩
  rw [hN] at hLtMax h2 h3 hpp
  rw [hs] at hRatioDerivZero hLtMax
  have hMaxNe12 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff v).2 (ha 2)
  have hs0 : s ≠ 0 := by rw [← hs]; exact (Valuation.ne_zero_iff v).2 (ha 0)
  have hNPos : 0 < N := zero_lt_iff.2 hMaxNe12
  have hDegBound55 : pairMaxRatio v a = s / N := by
    unfold pairMaxRatio
    rw [hs, ← hRatioDerivZero, h2, h3, max_self, max_self, min_eq_left hLtMax.le, hN]
  have hr1 : s / N ≤ 1 := (div_le_one₀ hNPos).2 hLtMax.le
  have hPP01 : pp D v a 0 1 = (s / N) ^ 2 * e01 ^ 7 := by
    rw [hpp, hs, ← hRatioDerivZero, hValE4]; field_simp
  have hPP10 : pp D v a 1 0 = pp D v a 0 1 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 1))]
  have hPP23 : pp D v a 2 3 = E2 ^ 7 := by
    rw [hpp, h2, h3, hE23]; field_simp
  have hPP32 : pp D v a 3 2 = pp D v a 2 3 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 3))]
  obtain ⟨μ, hμ⟩ : ∃ μ, max B (max e01 E2) = μ := ⟨_, rfl⟩
  have hBLe : B ≤ μ := hμ ▸ le_max_left _ _
  have hELe : e01 ≤ μ := hμ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hE2Le : E2 ≤ μ := hμ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hDiffMid : v (logDeriv2 D (a 1) - logDeriv2 D (a 2)) ≤ μ := by
    rw [show logDeriv2 D (a 1) - logDeriv2 D (a 2) = (logDeriv2 D (a 1) - logDeriv2 D (a 3)) - (logDeriv2 D (a 2) - logDeriv2 D (a 3))
      by ring]
    exact (Valuation.map_sub v _ _).trans (max_le (hB ▸ hBLe) (hE23 ▸ hE2Le))
  have hDiffOuter : v (logDeriv2 D (a 0) - logDeriv2 D (a 3)) ≤ μ := by
    rw [show logDeriv2 D (a 0) - logDeriv2 D (a 3) = (logDeriv2 D (a 0) - logDeriv2 D (a 1)) + (logDeriv2 D (a 1) - logDeriv2 D (a 3))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (hValE4 ▸ hELe) (hB ▸ hBLe))
  have hDiffEven : v (logDeriv2 D (a 0) - logDeriv2 D (a 2)) ≤ μ := by
    rw [show logDeriv2 D (a 0) - logDeriv2 D (a 2) = (logDeriv2 D (a 0) - logDeriv2 D (a 1)) + (logDeriv2 D (a 1) - logDeriv2 D (a 2))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (hValE4 ▸ hELe) hDiffMid)
  have hV13Le : v (logDeriv2 D (a 1) - logDeriv2 D (a 3)) ≤ μ := hB ▸ hBLe
  have cr : ∀ k l : Fin 4, v (a k) * v (a l) = s * N →
      pp D v a k l = s / N * v (logDeriv2 D (a k) - logDeriv2 D (a l)) ^ 7 := by
    intro k l e
    rw [hpp, e]; field_simp
  have hProdEq : ∀ k l : Fin 4, v (logDeriv2 D (a k) - logDeriv2 D (a l)) ≤ μ → v (a k) * v (a l) = s * N →
      pp D v a k l ≤ max (ArithmeticCore.DiophantineExamples.pairValuationMax D v a) (s / N * μ ^ 7) := by
    intro k l z e
    rw [cr k l e]
    exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left' z 7))
  have hPairLK : ∀ k l : Fin 4, v (logDeriv2 D (a l) - logDeriv2 D (a k)) ≤ μ → v (a l) * v (a k) = s * N →
      pp D v a k l ≤ max (ArithmeticCore.DiophantineExamples.pairValuationMax D v a) (s / N * μ ^ 7) := by
    intro k l z e
    exact hProdEq k l (by rw [Valuation.map_sub_swap]; exact z) (by rw [mul_comm]; exact e)
  have hProd02 : v (a 0) * v (a 2) = s * N := by rw [hs, h2]
  have hProd03 : v (a 0) * v (a 3) = s * N := by rw [hs, h3]
  have hProd12 : v (a 1) * v (a 2) = s * N := by rw [← hRatioDerivZero, h2]
  have hProd13 : v (a 1) * v (a 3) = s * N := by rw [← hRatioDerivZero, h3]
  have hep : ArithmeticCore.DiophantineExamples.pairValuationSup D v a ≤ max (ArithmeticCore.DiophantineExamples.pairValuationMax D v a) (s / N * μ ^ 7) := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨k, l⟩ := c
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [hpp, sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero, zero_div]
         exact zero_le)
      | exact le_max_of_le_left (le_max_left _ _)
      | (rw [hPP10]; exact le_max_of_le_left (le_max_left _ _))
      | exact le_max_of_le_left (le_max_right _ _)
      | (rw [hPP32]; exact le_max_of_le_left (le_max_right _ _))
      | exact hProdEq 0 2 hDiffEven hProd02
      | exact hProdEq 0 3 hDiffOuter hProd03
      | exact hProdEq 1 2 hDiffMid hProd12
      | exact hProdEq 1 3 hV13Le hProd13
      | exact hPairLK 2 0 hDiffEven hProd02
      | exact hPairLK 3 0 hDiffOuter hProd03
      | exact hPairLK 2 1 hDiffMid hProd12
      | exact hPairLK 3 1 hV13Le hProd13
  have hsq : (s / N) ^ 2 ≤ 1 := pow_le_one₀ zero_le hr1
  have hOLtF2 : ArithmeticCore.DiophantineExamples.pairValuationMax D v a < ArithmeticCore.DiophantineExamples.pairValuationSup D v a :=
    ht.trans_le (by rw [hDegBound55]; exact mul_le_of_le_one_left zero_le hsq)
  have hFLe : ArithmeticCore.DiophantineExamples.pairValuationSup D v a ≤ s / N * μ ^ 7 := by
    rcases le_max_iff.1 hep with h | h
    · exact absurd (hOLtF2.trans_le h) (lt_irrefl _)
    · exact h
  have hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D v a < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    calc ArithmeticCore.DiophantineExamples.pairValuationMax D v a < pairMaxRatio v a ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D v a := ht
      _ ≤ (s / N) ^ 2 * (s / N * μ ^ 7) := by rw [hDegBound55]; exact mul_le_mul' le_rfl hFLe
  have h23 : E2 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← hPP23]; exact (le_max_right _ _).trans_lt hnn
  have hLtMul : (s / N) ^ 2 * e01 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← hPP01]; exact (le_max_left _ _).trans_lt hnn
  have hE7Lt : e01 ^ 7 < s / N * μ ^ 7 := lt_of_mul_lt_mul_left' hLtMul
  have hE23Lt : E2 ^ 7 < s / N * μ ^ 7 :=
    h23.trans_le (mul_le_of_le_one_left zero_le hsq)
  have hEnvLt : e01 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (hE7Lt.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hE2Lt : E2 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (hE23Lt.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hμB : μ = B := by
    rcases le_total B (max e01 E2) with h | h
    · have hm : max e01 E2 < μ := max_lt hEnvLt hE2Lt
      rw [← hμ, max_eq_right h] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← hμ, max_eq_left h]
  rw [hμB] at hEnvLt hE2Lt hE23Lt
  refine ⟨by rw [hE23, hB]; exact hE2Lt, by rw [hValE4, hB]; exact hEnvLt, ?_, ?_⟩
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hs, ← hRatioDerivZero, hValE4, h3, hB]
    calc s * s * e01 ^ 7 < s * s * B ^ 7 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hEnvLt zero_le (by norm_num))
            (zero_lt_iff.2 (mul_ne_zero hs0 hs0))
      _ ≤ s * N * B ^ 7 := mul_le_mul' (mul_le_mul' le_rfl hLtMax.le) le_rfl
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hE23, h2, h3, ← hRatioDerivZero, hB]
    calc N * N * E2 ^ 7 < N * N * (s / N * B ^ 7) :=
          mul_lt_mul_of_pos_left hE23Lt (zero_lt_iff.2 (mul_ne_zero hMaxNe12 hMaxNe12))
      _ = s * N * B ^ 7 := by field_simp

theorem dyadic_square_step_coord_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4))
    (ht : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < pairMaxRatio S.projectedUnitValuation (u ∘ σ) ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation (u ∘ σ))
    (hx : permutedLocalCondition K S.projectedUnitValuation u σ) (d : S.Dir) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) (u ∘ σ) = pairMaxRatio (S.w d) (u ∘ σ) * S.w d (logDeriv2 D (u (σ 1) / u (σ 3))) ^ 7 := by
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hSolution.ne (σ k)
  obtain ⟨h2, h3, -⟩ := solution_derivative_identity D u hSolution S.projectedUnitValuation σ hx
  obtain ⟨hRatioDerivZero, hLtMax, -⟩ := hx
  have hn : supCoordValuation S.projectedUnitValuation (u ∘ σ) = supCoordValuation S.projectedUnitValuation u := coord_sup_perm S.projectedUnitValuation u σ
  obtain ⟨c1, c2, hFineThree, hc2⟩ := local_second_pair_max_bound D S.projectedUnitValuation (u ∘ σ) ha hRatioDerivZero
    (by rw [hn]; exact hLtMax) (by rw [hn]; exact h2) (by rw [hn]; exact h3) ht
  rw [log_deriv_div_eq_sub D (hSolution.ne (σ 1)) (hSolution.ne (σ 3))]
  exact local_first_pair_max_bound D (S.w d) (u ∘ σ) ha (direction_lt_of_base_lt10 S d c1) (direction_lt_of_base_lt10 S d c2)
    (direction_lt_of_base_lt10 S d hFineThree) (direction_lt_of_base_lt10 S d hc2)

end four_term_permutation_bound


theorem four_term_permutation_bound (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ) :
    ∀ d, secondaryOrder ((C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0 := by
  have hu : ∀ k, u k ≠ 0 := hSolution.ne
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hSolution.ne (σ k)
  have ht : ∀ y : C.V, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S y).projectedUnitValuation (u ∘ σ) <
      pairMaxRatio (C.S y).projectedUnitValuation (u ∘ σ) ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S y).projectedUnitValuation (u ∘ σ) := fun y => by
    obtain ⟨q0, hq, hl⟩ := hActiveBounded2 y
    exact four_term_permutation_bound.dyadic_bound_of_local_hypotheses hG u hSolution (C.S y).projectedUnitValuation (C.S y).δ0 q0
      (by simpa using (C.S y).small) (C.S y).generatorPencil2 hq hl σ (hz y)
  choose g hg0 hPairExists2 using fun y => four_term_permutation_bound.dyadic_coord_comparison (C.S y) (u ∘ σ) ha (ht y)
  have key : ∀ (w : Valuation F Γ) (i j : Fin 4), four_term_permutation_bound.IsMaximalCrossPair D w (u ∘ σ) i j →
      pairMaxRatio w (u ∘ σ) / ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) = w ((logDeriv2 D ((u ∘ σ) i / (u ∘ σ) j) ^ 7)⁻¹) := by
    intro w i j h
    rw [four_term_permutation_bound.local_growth_parameters_bound D w (u ∘ σ) ha i j h, map_inv₀, map_pow,
      div_mul_eq_div_div, div_self (four_term_permutation_bound.coord_value_ne_zero w _ ha), one_div]
  let val : (Σ y, (C.S y).Dir) → Γ := fun e =>
    pairMaxRatio ((C.S e.1).w e.2) (u ∘ σ) / ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S e.1).w e.2) (u ∘ σ)
  have hProdNe18 : ∀ y, (g y ^ 7)⁻¹ ≠ 0 := fun y => inv_ne_zero (pow_ne_zero _ (hg0 y))
  have hValEq2 : ∀ y d, val ⟨y, d⟩ = (C.S y).w d ((g y ^ 7)⁻¹) := by
    intro y d
    obtain ⟨i, j, hc, he⟩ := hPairExists2 y d
    show pairMaxRatio ((C.S y).w d) (u ∘ σ) / ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) (u ∘ σ) = _
    rw [key _ i j hc, map_inv₀, map_pow, he, map_inv₀, map_pow]
  have h1 : ∀ y d, val ⟨y, d⟩ ≠ 0 → (fun _ : ℝ => True) (size2 (val ⟨y, d⟩)) →
      (∀ d', val ⟨y, d'⟩ ≠ 0 ∧ size2 (val ⟨y, d'⟩) = size2 (val ⟨y, d⟩)) ∧
      ((∀ d', 0 ≤ secondaryOrder (val ⟨y, d'⟩)) → ∀ d', secondaryOrder (val ⟨y, d'⟩) = 0) := by
    intro y d _ _
    refine ⟨fun d' => ⟨?_, ?_⟩, fun hpos d' => ?_⟩
    · rw [hValEq2]; exact (Valuation.ne_zero_iff _).2 (hProdNe18 y)
    · rw [hValEq2, hValEq2, (C.S y).size, (C.S y).size]
    · rw [hValEq2]
      exact four_term_permutation_bound.eq_zero_of_nonneg_of_finsum_nonpos2 (f := fun d'' => secondaryOrder ((C.S y).w d'' ((g y ^ 7)⁻¹)))
        ((C.S y).fin _) (fun d'' => by have := hpos d''; rwa [hValEq2] at this)
        (le_of_eq ((C.S y).sum _)) d'
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      size2 (val e') = size2 (val e) - l * secondaryOrder (val e) := by
    intro e e' he _
    obtain ⟨i, j, hc, he1⟩ := hPairExists2 e.1 e.2
    have hom : logDeriv2 D (u (σ i) / u (σ j)) ≠ 0 := by
      intro h0
      apply hg0 e.1
      rw [← Valuation.zero_iff ((C.S e.1).w e.2), ← he1]
      show (C.S e.1).w e.2 (logDeriv2 D (u (σ i) / u (σ j))) = 0
      rw [h0, Valuation.map_zero]
    have hc' := four_term_permutation_bound.nonzero_coord_product_bound u hu C σ he i j hc hom
    have hValE : val e = (C.S e.1).w e.2 ((logDeriv2 D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc
    have ve' : val e' = (C.S e'.1).w e'.2 ((logDeriv2 D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc'
    obtain ⟨-, -, l, hl, hT'⟩ := C.edge e e' he
    have hlg := (hT' _ (four_term_permutation_bound.pair_symbol_coord_identity D u (σ i) (σ j) _ _)).2.1
    have n1 : (C.S e.1).w e.2 (logDeriv2 D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    have hTermNeZero : (C.S e'.1).w e'.2 (logDeriv2 D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    refine ⟨by rw [ve']; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero (pow_ne_zero _ hom)), l, hl, ?_⟩
    rw [hValE, ve', map_inv₀, map_inv₀, map_pow, map_pow, four_term_permutation_bound.dim_inv10 (pow_ne_zero _ n1),
      four_term_permutation_bound.dim_inv10 (pow_ne_zero _ hTermNeZero), four_term_permutation_bound.valuation_order_inv7 (pow_ne_zero _ n1),
      four_term_permutation_bound.dim_pow7 n1, four_term_permutation_bound.dim_pow7 hTermNeZero, four_term_permutation_bound.valuation_order_pow5 n1, hlg]
    push_cast; ring
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (val e) := by
    intro e
    by_cases hE : ∃ e', C.Edge e e'
    · exact .inl hE
    · exact .inr (four_term_permutation_bound.permutation_bound_of_local_hypotheses hG K F D u hSolution hPtolemyLe B hB C hT σ e.1 e.2 hE
        (four_term_permutation_bound.zero_order_bound_of_local_hypotheses hG K F D u hSolution B C hT e.1 e.2)
        (four_term_permutation_bound.square_step_permuted_coord_bound (C.S e.1) u σ (hz e.1) e.2))
  obtain ⟨d0⟩ := four_term_permutation_bound.transfer_order_divisibility C hSolution hB x
  obtain ⟨Y, hYNeZero7, hYProp, hY⟩ := four_term_permutation_bound.transfer_zero_order_case C val (fun _ => True) (fun _ _ _ _ => trivial)
    h1 h2 h3 (e0 := ⟨x, d0⟩) (by rw [hValEq2]; exact (Valuation.ne_zero_iff _).2 (hProdNe18 x)) trivial
  intro d
  have hH := four_term_permutation_bound.dyadic_square_step_coord_bound (C.S x) u hSolution σ (ht x) hx d
  have hValX : val ⟨x, d⟩ = ((C.S x).w d (logDeriv2 D (u (σ 1) / u (σ 3))) ^ 7)⁻¹ := by
    show pairMaxRatio ((C.S x).w d) (u ∘ σ) / ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S x).w d) (u ∘ σ) = _
    rw [hH, div_mul_eq_div_div, div_self (four_term_permutation_bound.coord_value_ne_zero _ _ ha), one_div]
  have hYx := hY ⟨x, d⟩
  rw [hValX] at hYx
  have ho : (C.S x).w d (logDeriv2 D (u (σ 1) / u (σ 3))) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), inv_zero] at hYx; exact hYNeZero7 hYx.symm
  have hOrderZero19 : secondaryOrder ((C.S x).w d (logDeriv2 D (u (σ 1) / u (σ 3)))) = 0 := by
    have := congrArg secondaryOrder hYx
    rw [hYProp, four_term_permutation_bound.valuation_order_inv7 (pow_ne_zero _ ho), four_term_permutation_bound.valuation_order_pow5 ho] at this
    omega
  have hWNe : (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hSolution.off _ _ (σ.injective.ne (by decide))) (hSolution.ne _))
  have hA := order_bound_of_local_hypotheses hG K F D u hSolution B C hT σ hz hActiveBounded2 x hx d
  rw [Valuation.map_mul, map_pow, map_pow, valuation_order_mul30 (pow_ne_zero _ ho) (pow_ne_zero _ hWNe),
    four_term_permutation_bound.valuation_order_pow5 ho, four_term_permutation_bound.valuation_order_pow5 hWNe, hOrderZero19] at hA
  omega

theorem solution_pair_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (σ : Perm (Fin 4))
    (hx : permutedLocalCondition K S.projectedUnitValuation u σ) (ratioScale2 : K)
    (hka : S.projectedUnitValuation ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1) (d : S.Dir) :
    secondaryOrder (S.w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - 1)) = secondaryOrder (S.w d (u (σ 1) / u (σ 3))) := by
  obtain ⟨hg1, -⟩ := solution_ratio_derivative_bound D u hSolution S.projectedUnitValuation σ hx ratioScale2 hka
  have haNe6 : ratioScale2 ≠ 0 := by
    rintro rfl
    rw [RingHom.map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hScaleMapNeZero : algebraMap K F ratioScale2 ≠ 0 := (_root_.map_ne_zero _).2 haNe6
  have hu3 : u (σ 3) ≠ 0 := hSolution.ne (σ 3)
  have hu0 : u (σ 0) ≠ 0 := hSolution.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := hSolution.ne (σ 1)
  have h1 : S.projectedUnitValuation (u (σ 1) / (algebraMap K F ratioScale2 * u (σ 3))) = 1 := by
    rw [map_div₀] at hg1 ⊢; rw [← hx.1]; exact hg1
  have e : u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - 1 =
      -(u (σ 1) / (algebraMap K F ratioScale2 * u (σ 3))) +
        ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) := by
    field_simp; ring
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) <
      S.w d (-(u (σ 1) / (algebraMap K F ratioScale2 * u (σ 3)))) := by
    refine direction_lt_of_base_lt10 S d ?_
    rw [Valuation.map_neg, h1]; exact hka
  have e2 : u (σ 1) / (algebraMap K F ratioScale2 * u (σ 3)) =
      u (σ 1) / u (σ 3) * algebraMap K F ratioScale2⁻¹ := by
    rw [map_inv₀]; field_simp
  have hn1 : S.w d (u (σ 1) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero hu1 hu3)
  have hn2 : S.w d (algebraMap K F ratioScale2⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (inv_ne_zero haNe6))
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, e2, Valuation.map_mul,
    valuation_order_mul30 hn1 hn2, S.const, add_zero]

theorem solution_pair_sum_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (σ : Perm (Fin 4))
    (hx : permutedLocalCondition K S.projectedUnitValuation u σ) (d : S.Dir) :
    secondaryOrder (S.w d (u (σ 0) / u (σ 2))) = secondaryOrder (S.w d (u (σ 0) / u (σ 3))) := by
  obtain ⟨h2, h3, hRatioDerivZero⟩ := solution_derivative_identity D u hSolution S.projectedUnitValuation σ hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := hSolution.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  have hTermNeZero : u (σ 2) ≠ 0 := hSolution.ne _
  have hU3Ne : u (σ 3) ≠ 0 := hSolution.ne _
  have e : u (σ 2) / u (σ 3) = -1 + -((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    field_simp
    linear_combination hs
  have hNegRatioLt : S.projectedUnitValuation (-((u (σ 0) + u (σ 1)) / u (σ 3))) < S.projectedUnitValuation (-1) := by
    rw [Valuation.map_neg, Valuation.map_neg, Valuation.map_one, map_div₀, hRatioDerivZero, h3]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hU3Ne) |>.trans_eq h3)).2 hx.2.1
  have hw : S.w d (u (σ 2) / u (σ 3)) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (direction_lt_of_base_lt10 S d hNegRatioLt), Valuation.map_neg,
      Valuation.map_one]
  have e2 : u (σ 0) / u (σ 2) = u (σ 0) / u (σ 3) / (u (σ 2) / u (σ 3)) := by
    field_simp
  rw [e2, map_div₀, hw, div_one]

theorem solution_pair_ratio_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (σ : Perm (Fin 4)) (ratioScale2 : K)
    (hka : S.projectedUnitValuation ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1) (d : S.Dir) :
    secondaryOrder (S.w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)))) = secondaryOrder (S.w d (u (σ 0) / u (σ 3))) := by
  have haNe6 : ratioScale2 ≠ 0 := by
    rintro rfl
    rw [(algebraMap K F).map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk : algebraMap K F ratioScale2 ≠ 0 := (_root_.map_ne_zero _).2 haNe6
  by_cases h0 : u (σ 0) = 0
  · simp [h0]
  by_cases h3 : u (σ 3) = 0
  · simp [h3]
  have e : u (σ 0) / u (σ 3) = u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) * algebraMap K F ratioScale2 := by
    field_simp
  rw [e, Valuation.map_mul, valuation_order_mul30, S.const d ratioScale2, add_zero]
  · exact (Valuation.ne_zero_iff _).2 (div_ne_zero h0 (mul_ne_zero hk h3))
  · exact (Valuation.ne_zero_iff _).2 hk

theorem order_val_div {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : secondaryOrder (w (a / b)) = secondaryOrder (w a) - secondaryOrder (w b) := by
  have h := valuation_order_mul30 ((Valuation.ne_zero_iff w).2 (div_ne_zero ha hb))
    ((Valuation.ne_zero_iff w).2 hb)
  rw [← Valuation.map_mul, div_mul_cancel₀ _ hb] at h
  omega

theorem solution_coord_order_relation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
  have h := hSolution.eq
  rw [← Equiv.sum_comp σ] at h
  simpa [Fin.sum_univ_four] using h

theorem solution_pair_order_relation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hSolution.eq
  ne i := hSolution.ne (σ i)
  off i j h := hSolution.off (σ i) (σ j) (σ.injective.ne h)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hSolution.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem local_solution_pair_order_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w u ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ σ) := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  refine Finset.sup_le fun c _ => ?_
  have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
    (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
  simpa [differential_bound_perm] using h

theorem coord_order_bound_of_local_hypotheses (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (S : DirectionalValuationSystem 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hl : AuxiliaryValuesBelowRadius D S.projectedUnitValuation S.δ0 q0 u) (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u)
    (hRatioDerivZero : S.projectedUnitValuation (u (σ 0)) ≤ S.projectedUnitValuation (u (σ 1)))
    (hs : S.projectedUnitValuation (u (σ 0) + u (σ 1)) = S.projectedUnitValuation (u (σ 1))) :
    S.projectedUnitValuation (u (σ 0) + u (σ 1)) < S.projectedUnitValuation (u (σ 3)) := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hRes7 := solution_pair_order_relation hSolution σ
  have hR := (hG.1.2.1 K F D u hSolution S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hf).2.1 σ
  have hLow2 : AuxiliaryValuesBelowRadius D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) := by
    intro τ E hE
    rw [hR]
    exact hl (σ * τ) E hE
  have hT := hG.1.2.2.2.2.2 K F D (u ∘ σ) hRes7 S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hf hLow2
    (lt_of_lt_of_le hz (local_solution_pair_order_bound D S.projectedUnitValuation u σ))
  have hNotProp : ¬ LocalConfiguration D S.projectedUnitValuation (u ∘ σ) := fun h => by
    have h' := h.2.1
    simp only [Function.comp_apply] at h'
    rw [hs] at h'
    exact lt_irrefl _ h'
  have hDegBound55 := (hT.2.1 hNotProp).1
  unfold ArithmeticCore.ValuationComplexes.pairMaxRatio at hDegBound55
  simp only [Function.comp_apply, coord_sup_perm] at hDegBound55
  have hN : 0 < supCoordValuation S.projectedUnitValuation u := lt_of_lt_of_le ((Valuation.pos_iff _).2 (hSolution.ne (σ 1)))
    (Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ _))
  rw [div_lt_one₀ hN] at hDegBound55
  have hsum := solution_coord_order_relation hSolution σ
  have e2 : u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) := by linear_combination hsum
  have hSumNeg2 : u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) := by linear_combination hsum
  by_contra hRatioLtOne2
  push_neg at hRatioLtOne2
  have a3 : S.projectedUnitValuation (u (σ 3)) ≤ S.projectedUnitValuation (u (σ 1)) := hs ▸ hRatioLtOne2
  have a2 : S.projectedUnitValuation (u (σ 2)) ≤ S.projectedUnitValuation (u (σ 1)) := by
    rw [e2]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg, hs]) a3
  have hAllRatioDerivZero : ∀ j, S.projectedUnitValuation (u (σ j)) ≤ S.projectedUnitValuation (u (σ 1)) := by
    intro j
    fin_cases j
    · exact hRatioDerivZero
    · exact le_rfl
    · exact a2
    · exact a3
  have hNormLe2 : supCoordValuation S.projectedUnitValuation u ≤ S.projectedUnitValuation (u (σ 1)) := Finset.sup_le fun i _ => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact hAllRatioDerivZero j
  rw [max_eq_right hRatioDerivZero, min_lt_iff] at hDegBound55
  rcases hDegBound55 with h | h
  · exact lt_irrefl _ (lt_of_lt_of_le h hNormLe2)
  · have h' : S.projectedUnitValuation (u (σ 2) + u (σ 3)) < S.projectedUnitValuation (u (σ 1)) :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (lt_of_lt_of_le h hNormLe2)
    rw [hSumNeg2, Valuation.map_neg, hs] at h'
    exact lt_irrefl _ h'

theorem pair_order_bound_of_local_hypotheses (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (S : DirectionalValuationSystem 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hl : AuxiliaryValuesBelowRadius D S.projectedUnitValuation S.δ0 q0 u) (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u)
    (h : S.projectedUnitValuation (u (σ 0)) < S.projectedUnitValuation (u (σ 1))) (d : S.Dir) :
    S.w d (u (σ 0)) < S.w d (u (σ 1)) ∧ S.w d (u (σ 0) + u (σ 1)) < S.w d (u (σ 3)) :=
  ⟨direction_lt_of_base_lt10 S d h, direction_lt_of_base_lt10 S d (coord_order_bound_of_local_hypotheses hG K F D u hSolution S σ q0 hf hl hz h.le
    (Valuation.map_add_eq_of_lt_right _ h))⟩

theorem ratio_order_bound_of_local_hypotheses (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (S : DirectionalValuationSystem 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hl : AuxiliaryValuesBelowRadius D S.projectedUnitValuation S.δ0 q0 u) (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u)
    (heq : S.projectedUnitValuation (u (σ 0)) = S.projectedUnitValuation (u (σ 1))) (e : S.Dir)
    (he : S.w e (u (σ 0)) < S.w e (u (σ 1))) : permutedLocalCondition K S.projectedUnitValuation u σ := by
  have h1 := hSolution.ne (σ 1)
  have hg1 : S.projectedUnitValuation (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 h1)]
  have hRatioLtOne2 : S.w e (u (σ 0) / u (σ 1)) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h1)]
    exact he
  have hnc : ∀ c : K, ¬ S.projectedUnitValuation (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
    intro c hc
    have hCOne : S.projectedUnitValuation (algebraMap K F c) = 1 := by
      have h' := Valuation.map_eq_of_sub_lt S.projectedUnitValuation (show S.projectedUnitValuation (algebraMap K F c - u (σ 0) / u (σ 1)) <
        S.projectedUnitValuation (u (σ 0) / u (σ 1)) by rw [Valuation.map_sub_swap, hg1]; exact hc)
      rw [h', hg1]
    have hc0 : algebraMap K F c ≠ 0 := fun z => by
      rw [z, Valuation.map_zero] at hCOne
      exact zero_ne_one hCOne
    have hWLt : S.w e (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
      have h' := direction_lt_of_base_lt10 S e (show S.projectedUnitValuation (u (σ 0) / u (σ 1) - algebraMap K F c) < S.projectedUnitValuation 1 by
        rw [Valuation.map_one]; exact hc)
      rwa [Valuation.map_one] at h'
    have hlt : S.w e (algebraMap K F c) < 1 := by
      have h' : algebraMap K F c = u (σ 0) / u (σ 1) - (u (σ 0) / u (σ 1) - algebraMap K F c) := by
        ring
      rw [h']
      exact Valuation.map_sub_lt _ hRatioLtOne2 hWLt
    have hWCOne : S.w e (algebraMap K F c) = 1 :=
      eq_of_dim_eq_of_valuation_order_eq6 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero
      (by rw [S.size, hCOne]) (by rw [S.const, valuation_order_one5])
    exact ne_of_lt hlt hWCOne
  have hsum : S.projectedUnitValuation (u (σ 0) + u (σ 1)) = S.projectedUnitValuation (u (σ 1)) := by
    have e1 : u (σ 0) + u (σ 1) = (u (σ 0) / u (σ 1) + 1) * u (σ 1) := by field_simp
    rw [e1, Valuation.map_mul]
    have h' : S.projectedUnitValuation (u (σ 0) / u (σ 1) + 1) = 1 := by
      apply le_antisymm
      · exact Valuation.map_add_le _ hg1.le (by rw [Valuation.map_one])
      · by_contra hlt
        push_neg at hlt
        apply hnc (-1)
        simpa [sub_eq_add_neg] using hlt
    rw [h', one_mul]
  have hlt := coord_order_bound_of_local_hypotheses hG K F D u hSolution S σ q0 hf hl hz heq.le hsum
  refine ⟨heq, ?_, hnc⟩
  rw [heq, ← hsum]
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ _))

theorem global_coord_order_estimate (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ) (d : (C.S x).Dir)
    (hpos : 0 < secondaryOrder ((C.S x).w d (u (σ 0) / u (σ 3)))) :
    (C.S x).w d (u (σ 0)) < (C.S x).w d (u (σ 1)) ∧
      (C.S x).w d (u (σ 0) + u (σ 1)) < (C.S x).w d (u (σ 3)) := by
  obtain ⟨-, hb2, hbe⟩ := solution_derivative_identity D u hSolution (C.S x).projectedUnitValuation σ hx
  have hRes8 := four_term_permutation_bound hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2 x hx d
  have h3 := hSolution.ne (σ 3)
  have hs0 : u (σ 0) + u (σ 1) ≠ 0 := hSolution.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  refine ⟨?_, direction_lt_of_base_lt10 (C.S x) d (by rw [hbe, hb2]; exact hx.2.1)⟩
  have hw0 : (C.S x).projectedUnitValuation (u (σ 0) / u (σ 3)) = (C.S x).projectedUnitValuation ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [map_div₀, map_div₀, hbe]
  have hab : (C.S x).w d (u (σ 0) / u (σ 3)) < (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [lt_iff_dim_lt_or_eq_and_order_gt2 ((Valuation.ne_zero_iff _).2 (div_ne_zero (hSolution.ne _) h3))
      ((Valuation.ne_zero_iff _).2 (div_ne_zero hs0 h3))]
    exact Or.inr ⟨by rw [(C.S x).size, (C.S x).size, hw0], by rw [hRes8]; exact hpos⟩
  rw [map_div₀, map_div₀, div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).2 h3)] at hab
  have e1 : (C.S x).w d (u (σ 1)) = (C.S x).w d (u (σ 0) + u (σ 1)) := by
    have h' := Valuation.map_sub_eq_of_lt_left _ hab
    rwa [add_sub_cancel_left] at h'
  rw [e1]
  exact hab

theorem global_pair_order_estimate (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (B : Set F) (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hHeightMinimal : ∀ y, permutedLocalCondition K (C.S y).projectedUnitValuation u σ → C.height x ≤ C.height y) (y z : C.V)
    (f : (C.S y).Dir) (e' : (C.S z).Dir) (hE : C.Edge ⟨y, f⟩ ⟨z, e'⟩)
    (hzy : C.height z < C.height y) (hyx : C.height y ≤ C.height x)
    (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1))) :
    (C.S z).projectedUnitValuation (u (σ 0)) < (C.S z).projectedUnitValuation (u (σ 1)) := by
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ hE
  have ht := (t _ (nonzero_coord_log_deriv_identity D u hSolution.ne (σ 1) (σ 0) ((C.S y).δ f) (C.q y f))).2.2
  have p0 := hSolution.ne (σ 0)
  have hLt : (C.S z).w e' (u (σ 0)) < (C.S z).w e' (u (σ 1)) := by
    by_contra hn
    push_neg at hn
    have h' : (C.S z).w e' (u (σ 1) / u (σ 0)) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)]
      exact hn
    have h'' := ht.2 h'
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)] at h''
    exact absurd h1 (not_lt.2 h'')
  rcases lt_trichotomy ((C.S z).projectedUnitValuation (u (σ 0))) ((C.S z).projectedUnitValuation (u (σ 1))) with h | h | h
  · exact h
  · exfalso
    obtain ⟨q0, hf, hl⟩ := hActiveBounded2 z
    have hb := ratio_order_bound_of_local_hypotheses hG K F D u hSolution (C.S z) σ q0 hf hl (hz z) h e' hLt
    have := hHeightMinimal z hb
    omega
  · exact absurd hLt (not_lt.2 (direction_lt_of_base_lt10 (C.S z) e' h).le)

theorem solution_log_deriv_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (k : Fin 4 → ℕ) (hDivMem7 : NormalizedOrdersDivisible u C k) (σ : Perm (Fin 4))
    (y : C.V) (f : (C.S y).Dir) (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1)))
    (h2 : (C.S y).w f (u (σ 0) + u (σ 1)) < (C.S y).w f (u (σ 3)))
    (hNoEdge : ¬ ∃ e', C.Edge ⟨y, f⟩ e') :
    (k (σ 0) : ℤ) ∣ secondaryOrder ((C.S y).w f (u (σ 0) / u (σ 3))) := by
  rw [order_val_div _ (hSolution.ne _) (hSolution.ne _)]
  rcases (C.kinds y f).resolve_left hNoEdge with hF | hE
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, secondaryOrder ((C.S y).w f (u i)) = 0 := by
      intro i
      have hm : u i ∈ B := hB (Or.inl ⟨i, rfl⟩)
      have a := (hR' _ (hR _ hm).1).2.2.2
      have b := (hR' _ (hR _ hm).2).2.2.2
      have c := valuation_order_mul30 ((Valuation.ne_zero_iff ((C.S y).w f)).2 (hSolution.ne i))
        ((Valuation.ne_zero_iff ((C.S y).w f)).2 (inv_ne_zero (hSolution.ne i)))
      rw [← Valuation.map_mul, mul_inv_cancel₀ (hSolution.ne i), Valuation.map_one, valuation_order_one5] at c
      omega
    rw [h0, h0]
    simp
  · have hd := hDivMem7 y f hE (σ 0)
    have e1 : (C.S y).w f (u (σ 0) + u (σ 1)) = (C.S y).w f (u (σ 1)) :=
      Valuation.map_add_eq_of_lt_right _ h1
    have a1 : (C.S y).w f (u (σ 1)) < (C.S y).w f (u (σ 3)) := lt_of_eq_of_lt e1.symm h2
    have a2 : (C.S y).w f (u (σ 2)) ≤ (C.S y).w f (u (σ 3)) := by
      rw [show u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) by
        linear_combination solution_coord_order_relation hSolution σ]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2.le) le_rfl
    have hAllRatioDerivZero : ∀ j, (C.S y).w f (u (σ j)) ≤ (C.S y).w f (u (σ 3)) := by
      intro j
      fin_cases j
      · exact (h1.trans a1).le
      · exact a1.le
      · exact a2
      · exact le_rfl
    have hN : supCoordValuation ((C.S y).w f) u = (C.S y).w f (u (σ 3)) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => (C.S y).w f (u i)) (Finset.mem_univ _))
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact hAllRatioDerivZero j
    unfold ArithmeticCore.DiophantineExamples.normalizedCoordOrder at hd
    rw [hN] at hd
    exact hd

theorem global_log_deriv_estimate (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hDivMem7 : NormalizedOrdersDivisible u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ)
    (hHeightMinimal : ∀ y, permutedLocalCondition K (C.S y).projectedUnitValuation u σ → C.height x ≤ C.height y) (ratioScale2 : K)
    (hka : (C.S x).projectedUnitValuation ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.excludedDirs x)
    (hpos : 0 < secondaryOrder ((C.S x).w d (u (σ 0) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : ReachableByHeightDescent C x d e)
    (hNoEdge : ¬ ∃ e', C.Edge e e') :
    (k (σ 0) : ℤ) ∣ secondaryOrder ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) := by
  have key : ∀ e, ReachableByHeightDescent C x d e → ((C.S e.1).w e.2 (u (σ 0)) < (C.S e.1).w e.2 (u (σ 1)) ∧
      (C.S e.1).w e.2 (u (σ 0) + u (σ 1)) < (C.S e.1).w e.2 (u (σ 3))) ∧
      C.height e.1 ≤ C.height x := by
    intro e he
    induction he with
    | refl =>
      exact ⟨global_coord_order_estimate hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2 x hx d hpos, le_rfl⟩
    | @tail b c _ hr ih =>
      obtain ⟨⟨z, e'⟩, hE, hlt, hc⟩ := hr
      obtain ⟨y, f⟩ := b
      obtain ⟨z', g⟩ := c
      obtain rfl : z = z' := hc.symm
      obtain ⟨⟨h1, -⟩, hyx⟩ := ih
      have hWitness := global_pair_order_estimate hG K F D u hSolution B C σ hz hActiveBounded2 x hHeightMinimal y z f e' hE hlt hyx h1
      obtain ⟨q0, hf, hl⟩ := hActiveBounded2 z
      exact ⟨pair_order_bound_of_local_hypotheses hG K F D u hSolution (C.S z) σ q0 hf hl (hz z) hWitness g,
        (lt_of_lt_of_le hlt hyx).le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := key e he
  obtain ⟨y, f⟩ := e
  exact solution_log_deriv_comparison D u hSolution B hB C k hDivMem7 σ y f h1 h2 hNoEdge

theorem log_deriv_inv6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem local_log_deriv_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div],
    log_deriv_inv6 D _ (div_ne_zero (hu i) (hu j)),
    show u j * u i * (-logDeriv2 D (u i / u j)) ^ 7 = -(u i * u j * logDeriv2 D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem local_log_deriv_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ ((σ * swap 0 1 : Perm (Fin 4)) : Fin 4 → Fin 4)) =
      ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax
  rw [differential_bound_perm, differential_bound_perm, differential_bound_perm, differential_bound_perm]
  have h0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [Perm.coe_mul, Function.comp_apply, h0, h1, h2, h3]
  rw [local_log_deriv_ratio_bound D w u hu (σ 1) (σ 0)]

theorem permuted_local_condition_iff {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hx : permutedLocalCondition K w u σ) :
    permutedLocalCondition K w u (σ * swap 0 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  refine ⟨by rw [e0, e1, h1], by rw [e0, ← h1]; exact h2, fun c hc => ?_⟩
  rw [e0, e1] at hc
  have n1 : u (σ 1) ≠ 0 := fun z => h3 0 (by simp [z])
  have n0 : u (σ 0) ≠ 0 := fun z => h3 0 (by simp [z])
  have hr : w (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hr' : w (u (σ 1) / u (σ 0)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hConstValOne : w (algebraMap K F c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := u (σ 1) / u (σ 0)) (by
      rw [Valuation.map_sub_swap, hr']; exact hc), hr']
  have ac : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hConstValOne; exact zero_ne_one hConstValOne
  apply h3 c⁻¹
  have key : u (σ 0) / u (σ 1) - algebraMap K F c⁻¹ =
      -(u (σ 0) / u (σ 1) * (algebraMap K F c)⁻¹ *
        (u (σ 1) / u (σ 0) - algebraMap K F c)) := by
    rw [map_inv₀]; field_simp; ring
  rw [key, Valuation.map_neg, map_mul, map_mul, hr, map_inv₀, hConstValOne]
  simpa using hc

theorem global_permuted_local_condition (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hDivMem7 : NormalizedOrdersDivisible u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ)
    (hHeightMinimal : ∀ y, permutedLocalCondition K (C.S y).projectedUnitValuation u σ → C.height x ≤ C.height y) (ratioScale2 : K)
    (hka : (C.S x).projectedUnitValuation ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.excludedDirs x)
    (hpos : 0 < secondaryOrder ((C.S x).w d (u (σ 1) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : ReachableByHeightDescent C x d e)
    (hNoEdge : ¬ ∃ e', C.Edge e e') :
    (k (σ 1) : ℤ) ∣ secondaryOrder ((C.S e.1).w e.2 (u (σ 1) / u (σ 3))) := by
  have hu : ∀ i, u i ≠ 0 := hSolution.ne
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  have hFixThree2 : (σ * swap 0 1 : Perm (Fin 4)) 3 = σ 3 := by
    simp only [Perm.mul_apply]; rw [show (swap (0 : Fin 4) 1) 3 = 3 by decide]
  have h := global_log_deriv_estimate hG K F D u hSolution hPtolemyLe B hB C hT k hodd hDivMem7 (σ * swap 0 1)
    (fun y => by rw [local_log_deriv_pair_bound D _ u hu σ]; exact hz y) hActiveBounded2 x
    (permuted_local_condition_iff _ u σ hx)
    (fun y hy => hHeightMinimal y (by
      have := permuted_local_condition_iff _ u _ hy
      rwa [mul_assoc, swap_mul_self, mul_one] at this)) ratioScale2
    (by rw [e0, e1, hFixThree2, add_comm]; exact hka) d hd (by rw [e0, hFixThree2]; exact hpos) e he hNoEdge
  rw [e0, hFixThree2] at h
  exact h

theorem valuation_order_map_div {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : secondaryOrder (w (a / b)) = secondaryOrder (w a) - secondaryOrder (w b) := by
  have hab : w (a / b) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero ha hb)
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have h := valuation_order_mul30 hab hb'
  rw [← Valuation.map_mul, div_mul_cancel₀ a hb] at h
  omega

theorem solution_divisibility_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (σ : Perm (Fin 4)) (hx : permutedLocalCondition K S.projectedUnitValuation u σ) (d : S.Dir)
    (hb : secondaryOrder (S.w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0)
    (hneg : secondaryOrder (S.w d (u (σ 0) / u (σ 3))) < 0) : S.w d (u (σ 0)) = S.w d (u (σ 1)) := by
  obtain ⟨-, -, hbe⟩ := solution_derivative_identity D u hSolution S.projectedUnitValuation σ hx
  have h0 := hSolution.ne (σ 0)
  have h3 := hSolution.ne (σ 3)
  have hs := hSolution.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hr0 : (u (σ 0) + u (σ 1)) / u (σ 0) ≠ 0 := div_ne_zero hs h0
  have hlg : size2 (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) = 0 := by
    rw [S.size, map_div₀, hbe, div_self ((Valuation.ne_zero_iff _).2 h0), dim_one20]
  have hOrderZero19 : 0 < secondaryOrder (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    have e : (u (σ 0) + u (σ 1)) / u (σ 0) =
        ((u (σ 0) + u (σ 1)) / u (σ 3)) / (u (σ 0) / u (σ 3)) := by
      field_simp
    rw [e, valuation_order_map_div _ (div_ne_zero hs h3) (div_ne_zero h0 h3), hb]
    omega
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / u (σ 0)) < 1 := by
    rw [lt_iff_dim_lt_or_eq_and_order_gt2 ((Valuation.ne_zero_iff _).2 hr0) one_ne_zero, dim_one20, valuation_order_one5]
    exact .inr ⟨hlg, hOrderZero19⟩
  have e1 : u (σ 1) / u (σ 0) = -(1 + -((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    field_simp; ring
  have hw : S.w d (u (σ 1) / u (σ 0)) = 1 := by
    rw [e1, Valuation.map_neg]
    exact Valuation.map_one_add_of_lt _ (by rw [Valuation.map_neg]; exact hlt)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h0)] at hw
  exact hw.symm

theorem dyadic_square_step_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : S.projectedUnitValuation a = S.projectedUnitValuation b) (c : K) (hc : S.projectedUnitValuation (a / b - algebraMap K F c) < 1) (d : S.Dir) :
    S.w d a = S.w d b := by
  have hwb : S.projectedUnitValuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : S.projectedUnitValuation (a / b) = 1 := by rw [map_div₀, hab, div_self hwb]
  have hConstValOne : S.projectedUnitValuation (algebraMap K F c) = 1 := by
    have hsub : S.projectedUnitValuation (algebraMap K F c - a / b) < S.projectedUnitValuation (a / b) := by
      rw [h1, ← Valuation.map_neg, neg_sub]; exact hc
    rw [Valuation.map_eq_of_sub_lt _ hsub, h1]
  have hc0 : algebraMap K F c ≠ 0 := fun z => by
    rw [z, Valuation.map_zero] at hConstValOne; exact zero_ne_one hConstValOne
  have hcd : S.w d (algebraMap K F c) = 1 := by
    refine eq_of_dim_eq_of_valuation_order_eq6 ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero ?_ ?_
    · rw [S.size, hConstValOne]
    · rw [S.const, valuation_order_one5]
  have hlt : S.w d (a / b - algebraMap K F c) < 1 := by
    have := direction_lt_of_base_lt10 S d (show S.projectedUnitValuation (a / b - algebraMap K F c) < S.projectedUnitValuation 1 by rwa [Valuation.map_one])
    rwa [Valuation.map_one] at this
  have hq : S.w d (a / b) = 1 := by
    have hsub : S.w d (a / b - algebraMap K F c) < S.w d (algebraMap K F c) := by
      rw [hcd]; exact hlt
    have := Valuation.map_eq_of_sub_lt _ hsub
    rwa [hcd] at this
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)] at hq
  exact hq

theorem local_ratio_divisibility_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ π) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [four_term_reduction_of_local_bounds.differential_bound_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [four_term_reduction_of_local_bounds.differential_bound_perm] using h

theorem global_ratio_divisibility (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (S : DirectionalValuationSystem 2 K F D) (σ : Perm (Fin 4))
    (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) (q0 : F → F)
    (hfr : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hActiveBounded2 : AuxiliaryValuesBelowRadius D S.projectedUnitValuation S.δ0 q0 u) (hnb : ¬ permutedLocalCondition K S.projectedUnitValuation u σ)
    (heq : S.projectedUnitValuation (u (σ 0)) = S.projectedUnitValuation (u (σ 1))) :
    ∃ c : K, S.projectedUnitValuation (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
  by_contra hno
  have hnc : ∀ c : K, ¬ S.projectedUnitValuation (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun c h => hno ⟨c, h⟩
  have hu := hSolution.ne
  have hle : ∀ i, S.projectedUnitValuation (u i) ≤ supCoordValuation S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have h0 : S.projectedUnitValuation (u (σ 0)) = supCoordValuation S.projectedUnitValuation u :=
    le_antisymm (hle _) (not_lt.1 fun h => hnb ⟨heq, h, hnc⟩)
  have hProductEq11 : ¬ S.projectedUnitValuation (u (σ 0) + u (σ 1)) < S.projectedUnitValuation (u (σ 1)) := fun h => by
    apply hnc (-1)
    have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; have := hu (σ 1); field_simp; ring
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))).2 h
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := hSolution.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  by_cases hA : max (S.projectedUnitValuation (u (σ 2))) (S.projectedUnitValuation (u (σ 3))) < supCoordValuation S.projectedUnitValuation u
  · apply hProductEq11
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg, ← heq, h0]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) hA
  · have hB' : max (S.projectedUnitValuation (u (σ 2))) (S.projectedUnitValuation (u (σ 3))) = supCoordValuation S.projectedUnitValuation u :=
      le_antisymm (max_le (hle _) (hle _)) (not_lt.1 hA)
    have hMaxNe12 : supCoordValuation S.projectedUnitValuation u ≠ 0 := by
      rw [← h0]; exact (Valuation.ne_zero_iff _).2 (hu _)
    have hDegBound55 : pairMaxRatio S.projectedUnitValuation (u ∘ σ) = 1 := by
      unfold pairMaxRatio
      rw [four_term_reduction_of_local_bounds.coord_sup_perm]
      simp only [Function.comp_apply]
      rw [hB', ← heq, max_self, h0, min_self, div_self hMaxNe12]
    have hMatchedSigma : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) :=
      { eq := (Equiv.sum_comp σ u).trans hSolution.eq
        ne := fun _ => hSolution.ne _
        off := fun _ _ h => hSolution.off _ _ (σ.injective.ne h)
        exists_nondegenerate_index := have ⟨i, j, h⟩ := hSolution.exists_nondegenerate_index; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
    have hBaseTwoLtOne2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
    have hRadiusInvariant := (hG.1.2.1 K F D u hSolution S.projectedUnitValuation S.δ0 q0 hBaseTwoLtOne2 S.generatorPencil2 hfr).2.1 σ
    have hActiveSigma : AuxiliaryValuesBelowRadius D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) := by
      intro σ' E hE
      rw [hRadiusInvariant]
      exact hActiveBounded2 (σ * σ') E hE
    have hPermutedStrictBound : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation (u ∘ σ) := by
      rw [local_ratio_divisibility_bound]; exact hz
    obtain ⟨-, hnN, hN⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) hMatchedSigma S.projectedUnitValuation S.δ0 q0 hBaseTwoLtOne2 S.generatorPencil2 hfr hActiveSigma hPermutedStrictBound
    by_cases hn : LocalConfiguration D S.projectedUnitValuation (u ∘ σ)
    · exact hProductEq11 hn.2.1
    · have := (hnN hn).1
      rw [hDegBound55] at this
      exact lt_irrefl _ this

theorem order_pow_of_ne_zero {γ : Γ} (h : γ ≠ 0) (n : ℕ) : secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  induction n with
  | zero => simp [valuation_order_one5]
  | succ n ih => rw [pow_succ, valuation_order_mul30 (pow_ne_zero _ h) h, ih]; push_cast; ring

namespace four_term_place_bound

theorem global_power_order_bound (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (B : Set F)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u = ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S y).projectedUnitValuation (C.S y).δ0 u := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := direction_lt_of_base_lt10 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hTwoLt : (C.S y).projectedUnitValuation 2 < 1 := by simpa using (C.S y).small
  obtain ⟨q0, hq0_2, -⟩ := hActiveBounded2 y
  have hPairMaxEq2 := (hG.1.2.1 K F D u hSolution _ _ _ hTwoLt (C.S y).generatorPencil2 hq0_2).1
  have hnd := (hG.1.2.1 K F D u hSolution _ _ _ h2 ((C.S y).ap d) (C.frob y d)).1
  obtain ⟨t, ht, -⟩ := C.localSpec y
  have hlg := hG.1.2.2.1 K F D u hSolution (C.S y) q0 (C.q y) ⟨t, ht⟩ hq0_2 (C.frob y) d
  obtain ⟨g, -, hg, -⟩ := (hG.2.2.2.2.2.2.2.2.2 K F D u hSolution (C.S y).projectedUnitValuation (C.S y).projectedUnitValuation
    (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
  have hOrderZero20 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  refine eq_of_dim_eq_of_valuation_order_eq6 hnd hPairMaxEq2 hlg ?_
  rw [hOrderZero20, hg, (C.S y).real2]

theorem nu_mono_of_val_le {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {E E' : F} (h : w E ≤ w E') : nu2 w v E ≤ nu2 w v E' := by
  unfold nu2
  refine pow_le_pow_left' ?_ 7
  simp only [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl

theorem nu_perm_eq_of_zero_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {π π' : Perm (Fin 4)} (h : π 0 = π' 0) (E : F) : nu2 w (u ∘ π) E = nu2 w (u ∘ π') E := by
  have hp : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  unfold nu2
  rw [hp π, hp π', Function.comp_apply, Function.comp_apply, h]

theorem global_nu_comparison (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (B : Set F)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    AuxiliaryValuesBelowRadius D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u := by
  intro σ E hE
  have h2 : (C.S y).w d 2 < 1 := by
    have h := direction_lt_of_base_lt10 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  obtain ⟨hRNeZero, hGrowthSpec, -⟩ := hG.1.2.1 K F D u hSolution _ _ _ h2 hap hfr
  have hA := global_power_order_bound hG K F D u hSolution B C hT hActiveBounded2 y d
  obtain ⟨Y, -, hY, hYWitness⟩ := ((hT.2 y).2 (σ 0) d).2 (Set.notMem_empty _)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsAdmissibleAuxiliaryValue D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold to_absolute_value_apply at hY
  rw [dif_pos hex] at hY
  have hc := hex.choose_spec
  generalize hex.choose = ch at hY hc
  have hMatched2 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ ch.1) :=
    { eq := (Equiv.sum_comp ch.1 u).trans hSolution.eq
      ne := fun _ => hSolution.ne _
      off := fun _ _ h => hSolution.off _ _ (ch.1.injective.ne h)
      exists_nondegenerate_index := have ⟨i, j, h⟩ := hSolution.exists_nondegenerate_index
        ⟨ch.1.symm i, ch.1.symm j, by simpa using h⟩ }
  have hRes3 := (hG.1.2.2.2.1 K F D (u ∘ ch.1) hMatched2 _ _ _ h2 hap hfr).2 _ hc.2
  have hdiff := hRes3.2 (ch.1⁻¹ * σ) E
    (by rw [Perm.mul_apply, ← hc.1]; simp)
    (by
      have e : (u ∘ ch.1) ∘ (ch.1⁻¹ * σ) = u ∘ σ := by
        funext i; simp [Perm.mul_apply]
      rw [e]; exact hE)
  rw [hGrowthSpec] at hdiff
  rw [nu_perm_eq_of_zero_eq _ u hc.1] at hY hdiff
  have hWLe : (C.S y).w d E ≤ max ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) := by
    have := Valuation.map_sub ((C.S y).w d) ch.2 (ch.2 - E)
    rwa [sub_sub_cancel] at this
  have hRadiusNeZero2 : (0 : Γ) < ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.2 hRNeZero
  have hBaseTwoLtOne2 : (C.S y).w d 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u <
      ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u :=
    mul_lt_of_lt_one_left hRadiusNeZero2 (pow_lt_one' h2 (by norm_num))
  rcases le_total ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) with hm | hm
  · rw [max_eq_right hm] at hWLe
    exact lt_of_le_of_lt (nu_mono_of_val_le _ _ hWLe) (lt_of_le_of_lt hdiff hBaseTwoLtOne2)
  · rw [max_eq_left hm] at hWLe
    exact lt_of_le_of_lt (nu_mono_of_val_le _ _ hWLe) (lt_of_le_of_lt hY (hA ▸ hYWitness))

theorem local_nu_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : u 0 ≠ 0) (i j k l : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w u i j < ArithmeticCore.DiophantineExamples.pp D w u k l ↔
      w (u i * u j * logDeriv2 D (u i / u j) ^ 7) < w (u k * u l * logDeriv2 D (u k / u l) ^ 7) := by
  have h0 : 0 < supCoordValuation w u := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold ArithmeticCore.DiophantineExamples.pp
  exact div_lt_div_iff_of_pos_right (pow_pos h0 2)

theorem normalized_coord_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : u 0 ≠ 0) (S : DirectionalValuationSystem 2 K F D) (i j : Fin 4)
    (h : ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u i j < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) (d : S.Dir) :
    ArithmeticCore.DiophantineExamples.pp D (S.w d) u i j < ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2
  have h1 : ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u i j < ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2 := by
    rw [← hc]; exact h
  rw [local_nu_estimate D _ u hu] at h1
  have h2 := (local_nu_estimate D (S.w d) u hu i j c.1 c.2).2 (direction_lt_of_base_lt10 S d h1)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem solution_normalization_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (σ : Perm (Fin 4)) (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) (d : S.Dir) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D (S.w d) (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) u := by
  have hu := hSolution.ne 0
  have key : ∀ w : Valuation F Γ, ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) =
      max (ArithmeticCore.DiophantineExamples.pp D w u (σ 0) (σ 1)) (ArithmeticCore.DiophantineExamples.pp D w u (σ 2) (σ 3)) := fun w => by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax; rw [differential_bound_perm, differential_bound_perm]
  rw [key] at hz ⊢
  exact max_lt (normalized_coord_identity D u hu S _ _ (lt_of_le_of_lt (le_max_left _ _) hz) d)
    (normalized_coord_identity D u hu S _ _ (lt_of_le_of_lt (le_max_right _ _) hz) d)

theorem solution_normalized_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (B : Set F)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (σ : Perm (Fin 4)) (y : C.V) (d : (C.S y).Dir)
    (hE : HasCompatibleBoundaryPlace (C.S y) (C.q y d) (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ secondaryOrder (pairMaxRatio ((C.S y).w d) (u ∘ σ)) := by
  have hu : ∀ i, u i ≠ 0 := hSolution.ne
  obtain ⟨v, hWitness, -, -, -, hSumBound4⟩ := hE
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun i => (C.S y).w d ((u ∘ σ) i))
  have hk : ∃ k, min (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) = (C.S y).w d ((u ∘ σ) k) := by
    rcases min_choice (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) with h | h <;> rw [h]
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  have hDegBound55 : pairMaxRatio ((C.S y).w d) (u ∘ σ) = (C.S y).w d (u (σ k) / u (σ m)) := by
    unfold pairMaxRatio supCoordValuation
    rw [hk, hm, Valuation.map_div]
    rfl
  have hmem := four_term_bound_of_multiplicity.nonzero_coord_log_deriv_identity D u hu (σ k) (σ m) ((C.S y).δ d) (C.q y d)
  obtain ⟨hOrderZero19, hle⟩ := hSumBound4 _ hmem
  have hw1 : (C.S y).w d (u (σ k) / u (σ m)) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))]
    have h := Finset.le_sup (f := fun i => (C.S y).w d ((u ∘ σ) i)) (Finset.mem_univ k)
    rw [hm] at h
    simpa using h
  have hv1 := hle hw1
  have hNonzero : v (u (σ k) / u (σ m)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hu _) (hu _))
  rw [four_term_bound_of_multiplicity.le_iff_dim_lt_or_eq_and_order_ge3 hNonzero one_ne_zero, hWitness.1, four_term_bound_of_multiplicity.dim_one20,
    four_term_bound_of_multiplicity.valuation_order_one5] at hv1
  rw [hDegBound55, hOrderZero19]
  rcases hv1 with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

theorem pair_symbol_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) :
    logDeriv2 D (u i / u j) ∈ extendedComparisonSet D δ q u := by
  unfold extendedComparisonSet
  refine mem_bounded_products_of_mem5 (by norm_num) (List.mem_append_left _ ?_)
  unfold comparisonList
  refine List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem order_gap_seven_estimate (leftOrder rightOrder e : ℤ) (hi : leftOrder = 0 ∨ 7 ≤ leftOrder) (hj : rightOrder = 0 ∨ 7 ≤ rightOrder)
    (h0 : leftOrder = rightOrder → 0 ≤ e) (h1 : -1 ≤ e) : 0 ≤ leftOrder + rightOrder + 7 * e := by
  by_cases h : leftOrder = rightOrder
  · have := h0 h
    omega
  · omega

theorem solution_order_gap_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (y : C.V) (d : (C.S y).Dir)
    (hE : HasCompatibleBoundaryPlace (C.S y) (C.q y d) (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) u) := by
  obtain ⟨v, hP, ht, hProp, -, hSumBound4⟩ := hE
  set w := (C.S y).w d with hw
  have hu := hSolution.ne
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  rw [hc]
  obtain ⟨i, j⟩ := c
  dsimp only
  by_cases h0 : pp D w u i j = 0
  · rw [h0]; simp [secondaryOrder]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => w (u k)
  have hnA : supCoordValuation w u = w (u m) := hm
  have hom : logDeriv2 D (u i / u j) ≠ 0 := by
    intro h
    apply h0
    simp [pp, h]
  have hWNe2 : w (u m) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu m)
  have hX : u i * u j * logDeriv2 D (u i / u j) ^ 7 =
      (u i / u m) * (u j / u m) * logDeriv2 D (u i / u j) ^ 7 * u m ^ 2 := by
    field_simp [hu m]
  have hpp : pp D w u i j = w ((u i / u m) * (u j / u m) * logDeriv2 D (u i / u j) ^ 7) := by
    unfold pp
    rw [hnA, hX, Valuation.map_mul (v := w) _ (u m ^ 2), Valuation.map_pow (v := w) (u m),
      mul_div_cancel_right₀ _ (pow_ne_zero _ hWNe2)]
  have hNonzero : ∀ a b : F, a ≠ 0 → b ≠ 0 → w a ≠ 0 ∧ w b ≠ 0 := fun a b ha hb =>
    ⟨(Valuation.ne_zero_iff _).2 ha, (Valuation.ne_zero_iff _).2 hb⟩
  have hImNe := div_ne_zero (hu i) (hu m)
  have hjm := div_ne_zero (hu j) (hu m)
  rw [hpp, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    valuation_order_mul30 (mul_ne_zero (hNonzero _ _ hImNe hjm).1 (hNonzero _ _ hImNe hjm).2)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hom)),
    valuation_order_mul30 (hNonzero _ _ hImNe hjm).1 (hNonzero _ _ hImNe hjm).2,
    order_pow_of_ne_zero ((Valuation.ne_zero_iff _).2 hom)]
  have hT := fun a b => nonzero_coord_log_deriv_identity D u hu a b ((C.S y).δ d) (C.q y d)
  rw [(hSumBound4 _ (hT i m)).1, (hSumBound4 _ (hT j m)).1,
    (hSumBound4 _ (pair_symbol_ratio_identity D u i j _ _)).1]
  have hMax : ∀ k, v (u k) ≤ v (u m) := by
    intro k
    have h1 : w (u k / u m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hWNe2), ← hnA]
      exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
    have h2 := (hSumBound4 _ (hT k m)).2 h1
    have e : u k = u k / u m * u m := by field_simp [hu m]
    rw [e, Valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  have hNormEq : supCoordValuation v u = v (u m) := le_antisymm (Finset.sup_le fun k _ => hMax k)
    (Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ m))
  have hOrderEq : ∀ k, secondaryOrder (v (u k / u m)) = normalizedCoordOrder v u k := by
    intro k
    unfold normalizedCoordOrder
    rw [hNormEq, valuation_order_map_div v (hu k) (hu m)]
  rw [hOrderEq i, hOrderEq j]
  have hg := div_ne_zero (hu i) (hu j)
  have hDNe : D (u i / u j) ≠ 0 := by
    intro h; apply hom; simp [logDeriv2, h]
  obtain ⟨hOrd1, hOrd2⟩ := hProp _ hDNe
  have hOrdBlock : secondaryOrder (v (logDeriv2 D (u i / u j))) = secondaryOrder (v (D (u i / u j))) - secondaryOrder (v (u i / u j)) := by
    unfold logDeriv2
    exact valuation_order_map_div v hDNe hg
  have hOrderDiff : secondaryOrder (v (u i / u j)) = normalizedCoordOrder v u i - normalizedCoordOrder v u j := by
    rw [← hOrderEq i, ← hOrderEq j, valuation_order_map_div v (hu i) (hu j),
      valuation_order_map_div v (hu i) (hu m), valuation_order_map_div v (hu j) (hu m)]
    ring
  have key := order_gap_seven_estimate (normalizedCoordOrder v u i) (normalizedCoordOrder v u j) (secondaryOrder (v (logDeriv2 D (u i / u j))))
    (hPtolemyLe v hP ht i) (hPtolemyLe v hP ht j)
    (fun e => by rw [hOrdBlock]; have := hOrd1 (by rw [hOrderDiff, e, sub_self]); omega)
    (by rw [hOrdBlock]; omega)
  push_cast
  linarith

def pairSymmetries : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3],
  ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0]]

theorem perm_reduce_by_pair_symmetry : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ n : Fin 8,
    ∀ k, Equiv.swap (1 : Fin 4) i.succ k = σ (pairSymmetries n k) := by
  decide

theorem log_deriv_neg4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  have h := D.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  show D g⁻¹ / g⁻¹ = -(D g / g)
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination -h

theorem local_pair_symmetry_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : ArithmeticCore.DiophantineExamples.pp D w u i j = ArithmeticCore.DiophantineExamples.pp D w u j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [e, log_deriv_neg4 D (div_ne_zero (hu i) (hu j)),
    Odd.neg_pow (by decide : Odd 7), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem coord_reindex_pair_symmetry {F : Type} [Field F] (u : Fin 4 → F) (σ π : Perm (Fin 4))
    (n : Fin 8) (hπ : ∀ k, π k = σ (pairSymmetries n k)) :
    u (π 0) + u (π 1) = u (σ 0) + u (σ 1) ∨ u (π 0) + u (π 1) = u (σ 2) + u (σ 3) := by
  simp only [hπ]
  fin_cases n <;> simp [pairSymmetries, add_comm]

theorem valuation_reindex_pair_symmetry {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (pairSymmetries n k))
    (hRatioDerivZero : w (u (σ 0)) = w (u (σ 1))) (h23 : w (u (σ 2)) = w (u (σ 3))) :
    w (u (π 0)) = w (u (π 1)) ∧ w (u (π 2)) = w (u (π 3)) := by
  simp only [hπ]
  fin_cases n <;> simp [pairSymmetries, hRatioDerivZero, h23]

theorem differential_reindex_pair_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (pairSymmetries n k)) :
    ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ π) = ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ σ) := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax
  simp only [four_term_reduction_of_local_bounds.differential_bound_perm, hπ]
  have h10 := local_pair_symmetry_estimate D w u hu (σ 1) (σ 0)
  have h32 := local_pair_symmetry_estimate D w u hu (σ 3) (σ 2)
  fin_cases n <;> simp [pairSymmetries, h10, h32, max_comm]

theorem nu_reindex_pair_symmetry {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (pairSymmetries n k)) :
    pairMaxRatio w (u ∘ π) = pairMaxRatio w (u ∘ σ) := by
  unfold pairMaxRatio
  rw [four_term_reduction_of_local_bounds.coord_sup_perm, four_term_reduction_of_local_bounds.coord_sup_perm]
  simp only [Function.comp_apply, hπ]
  fin_cases n <;> simp [pairSymmetries, max_comm, min_comm]

theorem place_value_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (hWitness : IsGeometricValuation K v) {x : F} (hx : x ≠ 0) : v x ≤ 1 ↔ 0 ≤ secondaryOrder (v x) := by
  rw [le_iff_dim_lt_or_eq_and_order_ge3 ((Valuation.ne_zero_iff v).2 hx) one_ne_zero, hWitness.1 x, dim_one20, valuation_order_one5]
  simp

theorem place_ratio_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (hWitness : IsGeometricValuation K v) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ secondaryOrder (v y) ≤ secondaryOrder (v x) := by
  rw [le_iff_dim_lt_or_eq_and_order_ge3 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy), hWitness.1 x, hWitness.1 y]
  simp

theorem valuation_order_map_mul3 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : secondaryOrder (w (x * y)) = secondaryOrder (w x) + secondaryOrder (w y) := by
  rw [Valuation.map_mul, valuation_order_mul30 ((Valuation.ne_zero_iff w).2 hx) ((Valuation.ne_zero_iff w).2 hy)]

theorem place_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {v : Valuation F Γ} (hWitness : IsGeometricValuation K v) {t : F}
    (ht : secondaryOrder (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hX : halfSymbol D δ g h ≠ 0) :
    -1 ≤ secondaryOrder (v (halfSymbol D δ g h)) ∧ (secondaryOrder (v g) = 0 → secondaryOrder (v h) = 0 → 0 ≤ secondaryOrder (v (halfSymbol D δ g h))) := by
  have hTNe : t ≠ 0 := by rintro rfl; simp [secondaryOrder] at ht
  have h2 : (2 : F) ≠ 0 := by intro h2; apply hX; simp [halfSymbol, h2]
  have hTwoOne : v (2 : F) = 1 := by
    refine eq_of_dim_eq_of_valuation_order_eq6 ((Valuation.ne_zero_iff v).2 h2) one_ne_zero (by rw [hWitness.1, dim_one20]) ?_
    rw [valuation_order_one5, show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm, hWitness.2]
  have e : halfSymbol D δ g h = (δ g / g * (D h / h) - δ h / h * (D g / g)) / 2 := by
    simp only [halfSymbol, symbol]; field_simp
  have hA : ∀ x, x ≠ 0 → v (δ x / x) ≤ 1 := fun x hx => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hδ x) zero_le'
  have hB : ∀ x, x ≠ 0 → v (D x / x * t) ≤ 1 := fun x hx => by
    by_cases hxNeZero : D x = 0
    · simp [hxNeZero]
    rw [place_value_of_nonzero hWitness (mul_ne_zero (div_ne_zero hxNeZero hx) hTNe),
      valuation_order_map_mul3 v (div_ne_zero hxNeZero hx) hTNe, valuation_order_map_div v hxNeZero hx, ht]
    have := (hD x hxNeZero).2; omega
  have hB0 : ∀ x, x ≠ 0 → secondaryOrder (v x) = 0 → v (D x / x) ≤ 1 := fun x hx h0 => by
    by_cases hxNeZero : D x = 0
    · simp [hxNeZero]
    rw [place_value_of_nonzero hWitness (div_ne_zero hxNeZero hx), valuation_order_map_div v hxNeZero hx, h0]
    have := (hD x hxNeZero).1 (le_of_eq h0.symm); omega
  constructor
  · have hle : v (halfSymbol D δ g h * t) ≤ 1 := by
      have e' : halfSymbol D δ g h * t = (δ g / g * (D h / h * t) - δ h / h * (D g / g * t)) / 2 := by
        rw [e]; ring
      rw [e', map_div₀, hTwoOne, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB h hh)
      · exact mul_le_one' (hA h hh) (hB g hg)
    rw [place_value_of_nonzero hWitness (mul_ne_zero hX hTNe), valuation_order_map_mul3 v hX hTNe,
      ht] at hle
    omega
  · intro hg0 hValNe28
    have hle : v (halfSymbol D δ g h) ≤ 1 := by
      rw [e, map_div₀, hTwoOne, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB0 h hh hValNe28)
      · exact mul_le_one' (hA h hh) (hB0 g hg hg0)
    exact (place_value_of_nonzero hWitness hX).1 hle

theorem coord_pair_symbol_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (a b : Fin 4) :
    u a + u b ∈ comparisonList D δ u := by
  unfold comparisonList
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨a, List.mem_finRange a,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨b, rfl⟩))⟩))

theorem coord_generator_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 3) :
    scaledPairSumHalfSymbol D δ (permutePairing i u) ∈ comparisonList D δ u := by
  unfold comparisonList
  exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem solution_place_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (S : DirectionalValuationSystem 2 K F D) (q : F → F) (d : S.Dir)
    (hE : HasCompatibleBoundaryPlace S q (extendedComparisonSet D (S.δ d) q u) d) (i : Fin 3)
    (hN : LocalConfiguration D (S.w d) (permutePairing i u))
    (hRatioDerivZero : S.w d (permutePairing i u 0) = S.w d (permutePairing i u 1))
    (h23 : S.w d (permutePairing i u 2) = S.w d (permutePairing i u 3))
    (hj : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D (S.w d) (S.δ d) (permutePairing i u) ≠ 0) :
    0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D (S.w d) (S.δ d) (permutePairing i u)) := by
  obtain ⟨v, hv, ⟨t, ht⟩, hD, hGProp, hValuationBounds⟩ := hE
  have hu := hSolution.ne
  set π := Equiv.swap (1 : Fin 4) i.succ with hπ
  have hc : permutePairing i u = u ∘ π := rfl
  set c := permutePairing i u with hcEq
  set w := S.w d with hwDef
  set δ := S.δ d with hDeltaDef
  have hcEq2 : ∀ k, c k = u (π k) := fun k => by rw [hc]; rfl
  have hc0 : ∀ k, c k ≠ 0 := fun k => by rw [hcEq2]; exact hu _
  have hmem : ∀ g ∈ comparisonList D δ u, g ∈ extendedComparisonSet D δ q u := fun g hg =>
    mem_bounded_products_of_mem5 (by norm_num) (List.mem_append_left _ hg)
  have hOrdEq3 : ∀ k, secondaryOrder (w (c k)) = secondaryOrder (v (c k)) := fun k =>
    (hValuationBounds _ (hmem _ (by rw [hcEq2]; exact coord_mem_cone_generators2 D δ u _))).1
  have hSumNe : c 0 + c 1 ≠ 0 := by
    rw [hcEq2, hcEq2]; exact hSolution.off _ _ (π.injective.ne (by decide))
  have hOrdEq : secondaryOrder (w (c 0 + c 1)) = secondaryOrder (v (c 0 + c 1)) :=
    (hValuationBounds _ (hmem _ (by rw [hcEq2, hcEq2]; exact coord_pair_symbol_bound D δ u _ _))).1
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ c = w ((∏ k, c k) * scaledPairSumHalfSymbol D δ c ^ 7) * supCoordValuation w c ^ 3 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize; rw [if_pos hN]
  rw [hjs] at hj ⊢
  have hMaxNe12 : supCoordValuation w c ≠ 0 := right_ne_zero_of_mul hj |> fun h => by
    intro h'; exact h (by rw [h']; simp)
  have hProdNe18 : w ((∏ k, c k) * scaledPairSumHalfSymbol D δ c ^ 7) ≠ 0 := left_ne_zero_of_mul hj
  have hSymNe2 : scaledPairSumHalfSymbol D δ c ≠ 0 := fun h => hProdNe18 (by simp [h])
  have hSymbolDef2 : scaledPairSumHalfSymbol D δ c = (c 0 + c 1) * halfSymbol D δ (c 1 / c 3) ((c 0 + c 1) / c 3) / (c 1 * c 3) := rfl
  have hDiagZero2 : halfSymbol D δ (c 1 / c 3) ((c 0 + c 1) / c 3) ≠ 0 := fun h => hSymNe2 (by rw [hSymbolDef2, h]; simp)
  have hOrdSymbol : secondaryOrder (w (scaledPairSumHalfSymbol D δ c)) = secondaryOrder (v (scaledPairSumHalfSymbol D δ c)) :=
    (hValuationBounds _ (hmem _ (coord_generator_bound D δ u i))).1
  obtain ⟨rightIndex4, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => v (u k))
  have hNormEqJ : supCoordValuation v u = v (u rightIndex4) := hj0
  have hM : ∀ k, secondaryOrder (v (u rightIndex4)) ≤ secondaryOrder (v (u k)) := fun k =>
    (place_ratio_comparison hv (hu k) (hu rightIndex4)).1 (by
      rw [← hNormEqJ]; exact Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ k))
  have hA : ∀ k, secondaryOrder (v (c k)) - secondaryOrder (v (u rightIndex4)) = 0 ∨ 7 ≤ secondaryOrder (v (c k)) - secondaryOrder (v (u rightIndex4)) := by
    intro k
    have := hPtolemyLe v hv ⟨t, ht⟩ (π k)
    simp only [ArithmeticCore.DiophantineExamples.normalizedCoordOrder, hNormEqJ] at this
    rw [hcEq2]; exact this
  have hHeightMinimal : ∃ k, secondaryOrder (v (c k)) = secondaryOrder (v (u rightIndex4)) :=
    ⟨π rightIndex4, by rw [hcEq2, hπ, Equiv.swap_apply_self]⟩
  have hRatioLtOne2 : ∀ k, secondaryOrder (v (u rightIndex4)) ≤ secondaryOrder (v (c k)) := fun k => by rw [hcEq2]; exact hM _
  have hVal01 : secondaryOrder (v (c 0)) = secondaryOrder (v (c 1)) := by rw [← hOrdEq3, ← hOrdEq3, hRatioDerivZero]
  have hOrd23 : secondaryOrder (v (c 2)) = secondaryOrder (v (c 3)) := by rw [← hOrdEq3, ← hOrdEq3, h23]
  have hOrdInj : ∀ a b : Fin 4, secondaryOrder (v (c a)) = secondaryOrder (v (c b)) → v (c a) = v (c b) := fun a b h =>
    eq_of_dim_eq_of_valuation_order_eq6 ((Valuation.ne_zero_iff v).2 (hc0 a)) ((Valuation.ne_zero_iff v).2 (hc0 b))
      (by rw [hv.1, hv.1]) h
  have hSumNeg : c 0 + c 1 = -(c 2 + c 3) := by
    have h := hSolution.eq
    rw [← Equiv.sum_comp π] at h
    simp only [Fin.sum_univ_four] at h
    rw [hcEq2, hcEq2, hcEq2, hcEq2]; linear_combination h
  have hs1 : secondaryOrder (v (c 0)) ≤ secondaryOrder (v (c 0 + c 1)) := by
    refine (place_ratio_comparison hv hSumNe (hc0 0)).1 ?_
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (hOrdInj 0 1 hVal01).ge)
  have hOrdLe : secondaryOrder (v (c 2)) ≤ secondaryOrder (v (c 0 + c 1)) := by
    refine (place_ratio_comparison hv hSumNe (hc0 2)).1 ?_
    rw [hSumNeg, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (hOrdInj 2 3 hOrd23).ge)
  have h13 : c 1 / c 3 ≠ 0 := div_ne_zero (hc0 1) (hc0 3)
  have hRatioNe : (c 0 + c 1) / c 3 ≠ 0 := div_ne_zero hSumNe (hc0 3)
  obtain ⟨hX1, hX2⟩ := place_differential_bound D δ hv ht hD (fun g => (hGProp g).1) h13 hRatioNe hDiagZero2
  rw [valuation_order_map_div v (hc0 1) (hc0 3), valuation_order_map_div v hSumNe (hc0 3)]
    at hX2
  have hOrdSymbolSum : secondaryOrder (v (scaledPairSumHalfSymbol D δ c)) = secondaryOrder (v (c 0 + c 1)) +
      secondaryOrder (v (halfSymbol D δ (c 1 / c 3) ((c 0 + c 1) / c 3))) - secondaryOrder (v (c 1)) - secondaryOrder (v (c 3)) := by
    rw [hSymbolDef2, valuation_order_map_div v (mul_ne_zero hSumNe hDiagZero2) (mul_ne_zero (hc0 1) (hc0 3)),
      valuation_order_map_mul3 v hSumNe hDiagZero2, valuation_order_map_mul3 v (hc0 1) (hc0 3)]
    ring
  obtain ⟨jIdx2, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (u k))
  have hMinC : supCoordValuation w c = w (u jIdx2) := by rw [hc, four_term_reduction_of_local_bounds.coord_sup_perm]; exact hj1
  have hNormOrd : secondaryOrder (supCoordValuation w c) = secondaryOrder (v (u jIdx2)) := by
    rw [hMinC]; exact (hValuationBounds _ (hmem _ (coord_mem_cone_generators2 D δ u jIdx2))).1
  have hP0 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).2 (hc0 k)
  have hProd4 : ∏ k, c k = c 0 * c 1 * c 2 * c 3 := Fin.prod_univ_four _
  have hOrdProd : secondaryOrder (w (∏ k, c k)) = secondaryOrder (v (c 0)) + secondaryOrder (v (c 1)) + secondaryOrder (v (c 2)) + secondaryOrder (v (c 3)) := by
    rw [hProd4,
      valuation_order_map_mul3 w (mul_ne_zero (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2)) (hc0 3),
      valuation_order_map_mul3 w (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2),
      valuation_order_map_mul3 w (hc0 0) (hc0 1), hOrdEq3, hOrdEq3, hOrdEq3, hOrdEq3]
  have hProdNe : (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  rw [valuation_order_mul30 hProdNe18 (pow_ne_zero _ hMaxNe12), order_pow_of_ne_zero hMaxNe12,
    valuation_order_map_mul3 w hProdNe (pow_ne_zero _ hSymNe2), Valuation.map_pow,
    order_pow_of_ne_zero ((Valuation.ne_zero_iff w).2 hSymNe2), hOrdProd, hOrdSymbol, hOrdSymbolSum, hNormOrd]
  have hMFirst := hM jIdx2
  obtain ⟨hRes1, hScaleMapNeZero⟩ := hHeightMinimal
  have e0 := hRatioLtOne2 0; have e1 := hRatioLtOne2 1; have e2 := hRatioLtOne2 2; have hFixThree2 := hRatioLtOne2 3
  have a0 := hA 0; have a2 := hA 2
  have hk : secondaryOrder (v (c 0)) = secondaryOrder (v (u rightIndex4)) ∨ secondaryOrder (v (c 2)) = secondaryOrder (v (u rightIndex4)) := by
    fin_cases hRes1
    · exact .inl hScaleMapNeZero
    · exact .inl (hVal01.trans hScaleMapNeZero)
    · exact .inr hScaleMapNeZero
    · exact .inr (hOrd23.trans hScaleMapNeZero)
  push_cast
  rcases hk with hk | hk
  · rcases a2 with a2 | a2
    · by_cases hs : secondaryOrder (v (c 0 + c 1)) = secondaryOrder (v (u rightIndex4))
      · have := hX2 (by omega) (by omega); omega
      · omega
    · omega
  · rcases a0 with a0 | a0
    · by_cases hs : secondaryOrder (v (c 0 + c 1)) = secondaryOrder (v (u rightIndex4))
      · have := hX2 (by omega) (by omega); omega
      · omega
    · omega

theorem global_place_order_bound (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : HasCompatibleBoundaryPlace (C.S y) (C.q y d) (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1)))
    (hn : LocalConfiguration D ((C.S y).w d) (u ∘ σ)) :
    secondaryOrder (pairMaxRatio ((C.S y).w d) (u ∘ σ)) = 0 := by
  obtain ⟨i, n, hπ⟩ := perm_reduce_by_pair_symmetry σ
  set π := Equiv.swap (1 : Fin 4) i.succ with hPermDef
  have hc : permutePairing i u = u ∘ π := rfl
  have hu := hSolution.ne
  have h2 : (C.S y).w d 2 < 1 := by
    have h := direction_lt_of_base_lt10 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hMatchedPi : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ π) :=
    { eq := (Equiv.sum_comp π u).trans hSolution.eq
      ne := fun _ => hSolution.ne _
      off := fun _ _ h => hSolution.off _ _ (π.injective.ne h)
      exists_nondegenerate_index := have ⟨i, j, h⟩ := hSolution.exists_nondegenerate_index; ⟨π.symm i, π.symm j, by simpa using h⟩ }
  obtain ⟨hRNeZero, hGrowthSpec, -⟩ := hG.1.2.1 K F D u hSolution _ _ _ h2 hap hfr
  have hLocalEstimate16 := global_nu_comparison hG K F D u hSolution B C hT hActiveBounded2 y d
  have hActivePi : AuxiliaryValuesBelowRadius D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ π) := by
    intro σ' E hSplit35
    rw [hGrowthSpec]
    exact hLocalEstimate16 (π * σ') E hSplit35
  set w := (C.S y).w d with hwDef
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := hSolution.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨hnn, hSumValLt, hLt2⟩ := hn
  have hSumLtSecond : w (u (σ 0) + u (σ 1)) < w (u (σ 1)) := hSumValLt
  have hSumLtFourth : w (u (σ 0) + u (σ 1)) < w (u (σ 3)) := hLt2
  have h23 : w (u (σ 2)) = w (u (σ 3)) := by
    by_contra hNonzero
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    have := Valuation.map_add_of_distinct_val w hNonzero
    rw [e, Valuation.map_neg, this] at hSumLtFourth
    exact absurd hSumLtFourth (not_lt.2 (le_max_right _ _))
  have hlt : ∀ k, w (u (σ 0) + u (σ 1)) < w (u (σ k)) := by
    intro k
    fin_cases k
    · simpa [hph] using hSumLtSecond
    · exact hSumLtSecond
    · simpa [h23] using hSumLtFourth
    · exact hSumLtFourth
  have hSumEq : w (u (π 0) + u (π 1)) = w (u (σ 0) + u (σ 1)) := by
    rcases coord_reindex_pair_symmetry u σ π n hπ with e | e
    · rw [e]
    · rw [e, show u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) by linear_combination hs,
        Valuation.map_neg]
  have hOLtFPi : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ π) < ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ π) := by
    rw [differential_reindex_pair_symmetry D w u hu σ π n hπ, local_ratio_divisibility_bound,
      ← local_ratio_divisibility_bound D w u σ]
    exact hnn
  have hProp2 : LocalConfiguration D w (u ∘ π) := by
    refine ⟨hOLtFPi, ?_, ?_⟩
    · show w (u (π 0) + u (π 1)) < w (u (π 1))
      rw [hSumEq, hπ]; exact hlt _
    · show w (u (π 0) + u (π 1)) < w (u (π 3))
      rw [hSumEq, hπ]; exact hlt _
  obtain ⟨hPerm1, hPerm2⟩ := valuation_reindex_pair_symmetry w u σ π n hπ hph h23
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ π) hMatchedPi _ _ _ h2 hap hfr hActivePi hOLtFPi
  obtain ⟨hR, -⟩ := hti.2.2 hProp2
  have hOrderZero20 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have hDegBound55 : 0 ≤ secondaryOrder (pairMaxRatio w (u ∘ σ)) := solution_normalized_ratio_bound D u hSolution B C σ y d hE
  have hep : 0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.pairValuationSup D w u) := solution_order_gap_bound D u hSolution hPtolemyLe B C y d hE
  rw [← hGrowthSpec π, hR, nu_reindex_pair_symmetry w u σ π n hπ, local_ratio_divisibility_bound]
    at hOrderZero20 hRNeZero
  have hSizeNe : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w ((C.S y).δ d) (u ∘ π) ≠ 0 := fun h => hRNeZero (by rw [h]; simp)
  have hjs : 0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w ((C.S y).δ d) (u ∘ π)) :=
    solution_place_estimate D u hSolution hPtolemyLe (C.S y) (C.q y d) d hE i hProp2 hPerm1 hPerm2 hSizeNe
  have hsep : pairMaxRatio w (u ∘ σ) * ArithmeticCore.DiophantineExamples.pairValuationSup D w u ≠ 0 := fun h => hRNeZero (by rw [h]; simp)
  rw [valuation_order_mul30 (pow_ne_zero _ hsep) (pow_ne_zero _ hSizeNe), order_pow_of_ne_zero hsep,
    order_pow_of_ne_zero hSizeNe, valuation_order_mul30 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at hOrderZero20
  push_cast at hOrderZero20
  omega

end four_term_place_bound

theorem global_place_divisibility (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : HasCompatibleBoundaryPlace (C.S y) (C.q y d) (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    secondaryOrder (pairMaxRatio ((C.S y).w d) (u ∘ σ)) = 0 := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := direction_lt_of_base_lt10 (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hMatchedSigma : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) :=
    { eq := (Equiv.sum_comp σ u).trans hSolution.eq
      ne := fun _ => hSolution.ne _
      off := fun _ _ h => hSolution.off _ _ (σ.injective.ne h)
      exists_nondegenerate_index := have ⟨i, j, h⟩ := hSolution.exists_nondegenerate_index; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
  obtain ⟨hRNeZero, hGrowthSpec, -⟩ := hG.1.2.1 K F D u hSolution _ _ _ h2 hap hfr
  have hLocalEstimate16 := four_term_place_bound.global_nu_comparison hG K F D u hSolution B C hT hActiveBounded2 y d
  have hActiveSigma : AuxiliaryValuesBelowRadius D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
    intro σ' E hSplit35
    rw [hGrowthSpec]
    exact hLocalEstimate16 (σ * σ') E hSplit35
  have hPermutedStrictBound : ArithmeticCore.DiophantineExamples.pairValuationMax D ((C.S y).w d) (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) (u ∘ σ) := by
    rw [local_ratio_divisibility_bound]
    exact four_term_place_bound.solution_normalization_relation D u hSolution (C.S y) σ (hz y) d
  by_cases hn : LocalConfiguration D ((C.S y).w d) (u ∘ σ)
  · exact four_term_place_bound.global_place_order_bound hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2 y d hE
      hph hn
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ σ) hMatchedSigma _ _ _ h2 hap hfr hActiveSigma hPermutedStrictBound
  obtain ⟨-, hR⟩ := hti.2.1 hn
  have hOrderZero20 : secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have hDegBound55 := four_term_place_bound.solution_normalized_ratio_bound D u hSolution B C σ y d hE
  have hep := four_term_place_bound.solution_order_gap_bound D u hSolution hPtolemyLe B C y d hE
  rw [← local_ratio_divisibility_bound D _ u σ] at hep
  rw [← hGrowthSpec σ, hR] at hOrderZero20 hRNeZero
  have hsep : pairMaxRatio ((C.S y).w d) (u ∘ σ) * ArithmeticCore.DiophantineExamples.pairValuationSup D ((C.S y).w d) (u ∘ σ) ≠ 0 :=
    fun h => hRNeZero (by rw [h]; simp)
  rw [order_pow_of_ne_zero hsep, valuation_order_mul30 (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at hOrderZero20
  push_cast at hOrderZero20
  omega

theorem global_place_ratio_estimate (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : HasCompatibleBoundaryPlace (C.S y) (C.q y d) (extendedComparisonSet D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    normalizedCoordOrder ((C.S y).w d) u (σ 0) = 0 := by
  have hDegBound55 := global_place_divisibility hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2 y d hE hph
  set w := (C.S y).w d with hwDef
  have hu := hSolution.ne
  have hle : ∀ i, w (u i) ≤ supCoordValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hMaxNe12 : supCoordValuation w u ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu (σ 0)))) (hle _))
  simp only [ArithmeticCore.DiophantineExamples.normalizedCoordOrder]
  rcases (hle (σ 0)).lt_or_eq with hlt | heq
  · have hB' : max (w (u (σ 2))) (w (u (σ 3))) = supCoordValuation w u := by
      refine le_antisymm (max_le (hle _) (hle _)) (not_lt.1 fun h => ?_)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => w (u i))
      have hAllRatioDerivZero : ∀ i, w (u (σ i)) < supCoordValuation w u := by
        intro i; fin_cases i
        · exact hlt
        · simpa [← hph] using hlt
        · exact lt_of_le_of_lt (le_max_left _ _) h
        · exact lt_of_le_of_lt (le_max_right _ _) h
      have := hAllRatioDerivZero (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      have hN : supCoordValuation w u = w (u j) := hj
      rw [← hN] at this
      exact lt_irrefl _ this
    have hs : pairMaxRatio w (u ∘ σ) = w (u (σ 0)) / supCoordValuation w u := by
      unfold pairMaxRatio
      rw [four_term_reduction_of_local_bounds.coord_sup_perm]
      simp only [Function.comp_apply]
      rw [hB', ← hph, max_self, min_eq_left hlt.le]
    rw [hs] at hDegBound55
    have h0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu _)
    have hm := valuation_order_mul30 (div_ne_zero h0 hMaxNe12) hMaxNe12
    rw [div_mul_cancel₀ _ hMaxNe12] at hm
    omega
  · rw [heq]; simp

theorem four_term_place_bound (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hDivMem7 : NormalizedOrdersDivisible u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ)
    (hHeightMinimal : ∀ y, permutedLocalCondition K (C.S y).projectedUnitValuation u σ → C.height x ≤ C.height y) (ratioScale2 : K)
    (hka : (C.S x).projectedUnitValuation ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.excludedDirs x)
    (hneg : secondaryOrder ((C.S x).w d (u (σ 0) / u (σ 3))) < 0) (e : Σ y, (C.S y).Dir) (he : ReachableByHeightDescent C x d e)
    (hNoEdge : ¬ ∃ e', C.Edge e e') :
    (k (σ 3) : ℤ) ∣ secondaryOrder ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) ∧
      (k (σ 2) : ℤ) ∣ secondaryOrder ((C.S e.1).w e.2 (u (σ 0) / u (σ 2))) := by
  have hu := hSolution.ne
  have hph : ∀ f, ReachableByHeightDescent C x d f → C.height f.1 ≤ C.height x ∧
      (C.S f.1).w f.2 (u (σ 0)) = (C.S f.1).w f.2 (u (σ 1)) := by
    intro f hf
    induction hf with
    | refl =>
      exact ⟨le_rfl, solution_divisibility_relation D u hSolution (C.S x) σ hx d
        (four_term_permutation_bound hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2 x hx d) hneg⟩
    | @tail e f _ hst ih =>
      obtain ⟨hh, hw⟩ := ih
      obtain ⟨⟨y, d'⟩, hfx, hlt, hf1⟩ := hst
      obtain ⟨f1, f2⟩ := f
      dsimp only at hf1 ⊢
      subst hf1
      have hg := nonzero_coord_log_deriv_identity D u hu (σ 1) (σ 0) ((C.S e.1).δ e.2) (C.q e.1 e.2)
      obtain ⟨-, -, len, -, ht⟩ := C.edge _ _ hfx
      obtain ⟨ho, hl, -⟩ := ht _ hg
      have hg0 : u (σ 1) / u (σ 0) ≠ 0 := div_ne_zero (hu _) (hu _)
      have h1 : (C.S e.1).w e.2 (u (σ 1) / u (σ 0)) = 1 := by
        rw [map_div₀, hw, div_self ((Valuation.ne_zero_iff _).2 (hu _))]
      rw [h1, valuation_order_one5] at ho
      rw [h1, valuation_order_one5, dim_one20] at hl
      have hy : (C.S f1).projectedUnitValuation (u (σ 1) / u (σ 0)) = 1 := by
        refine eq_of_dim_eq_of_valuation_order_eq6 ((Valuation.ne_zero_iff _).2 hg0) one_ne_zero ?_ ?_
        · rw [← (C.S f1).size d', hl, dim_one20]; simp
        · rw [(C.S f1).real2, valuation_order_one5]
      have heq : (C.S f1).projectedUnitValuation (u (σ 0)) = (C.S f1).projectedUnitValuation (u (σ 1)) := by
        rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (hu _))] at hy
        exact hy.symm
      have hnb : ¬ permutedLocalCondition K (C.S f1).projectedUnitValuation u σ := fun hb => by
        have := hHeightMinimal f1 hb; simp only at hlt; omega
      obtain ⟨q0, hfr, hlo⟩ := hActiveBounded2 f1
      obtain ⟨c, hc⟩ :=
        global_ratio_divisibility hG K F D u hSolution (C.S f1) σ (hz f1) q0 hfr hlo hnb heq
      refine ⟨by simp only at hlt ⊢; omega, ?_⟩
      exact dyadic_square_step_ratio_bound (C.S f1) (hu _) (hu _) heq c hc f2
  obtain ⟨-, hw⟩ := hph e he
  have hOrdRatio : ∀ i, secondaryOrder ((C.S e.1).w e.2 (u (σ 0) / u i)) =
      normalizedCoordOrder ((C.S e.1).w e.2) u (σ 0) - normalizedCoordOrder ((C.S e.1).w e.2) u i := by
    intro i
    rw [valuation_order_map_div _ (hu _) (hu _)]
    simp only [ArithmeticCore.DiophantineExamples.normalizedCoordOrder]
    omega
  rcases C.kinds e.1 e.2 with hed | hF | hE
  · exact absurd hed hNoEdge
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, secondaryOrder ((C.S e.1).w e.2 (u i)) = 0 := by
      intro i
      obtain ⟨hi, hi'⟩ := hR (u i) (hB (Or.inl ⟨i, rfl⟩))
      have a := (hR' _ hi).2.2.2
      have b := (hR' _ hi').2.2.2
      rw [← one_div, valuation_order_map_div _ one_ne_zero (hu _), Valuation.map_one,
        valuation_order_one5] at b
      omega
    refine ⟨?_, ?_⟩
    · rw [valuation_order_map_div _ (hu _) (hu _), h0, h0]; simp
    · rw [valuation_order_map_div _ (hu _) (hu _), h0, h0]; simp
  · have h0 := global_place_ratio_estimate hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2 e.1 e.2 hE hw
    refine ⟨?_, ?_⟩
    · rw [hOrdRatio, h0, zero_sub, Int.dvd_neg]; exact hDivMem7 e.1 e.2 hE (σ 3)
    · rw [hOrdRatio, h0, zero_sub, Int.dvd_neg]; exact hDivMem7 e.1 e.2 hE (σ 2)

theorem nonzero_coord_ratio_relation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u)
    (x : C.V) (d : (C.S x).Dir) (hd : d ∉ C.excludedDirs x) (i j : Fin 4) (m : ℤ)
    (hNoEdge : ∀ e, ReachableByHeightDescent C x d e → (¬ ∃ e', C.Edge e e') → m ∣ secondaryOrder ((C.S e.1).w e.2 (u i / u j))) :
    m ∣ secondaryOrder ((C.S x).w d (u i / u j)) :=
  dvd_order_of_not_mem_reduction_defect2 C _ (nonzero_coord_log_deriv_identity D u hu i j) m (ReachableByHeightDescent C x d)
    (fun _ e' he hlt hP _ => Relation.ReflTransGen.tail hP ⟨e', he, hlt, rfl⟩)
    (fun e hP => (Classical.em (∃ e', C.Edge e e')).imp id (hNoEdge e hP)) x d hd Relation.ReflTransGen.refl

end four_term_bound_of_multiplicity

theorem global_coord_ratio_bound (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ) :
    ∃ ratioScale2 : K, (C.S x).projectedUnitValuation ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1 := by
  have hNonzero : (u (σ 0) + u (σ 1)) / u (σ 3) ≠ 0 :=
    div_ne_zero (hSolution.off (σ 0) (σ 1) (σ.injective.ne (by decide))) (hSolution.ne (σ 3))
  obtain ⟨ratioScale2, hk⟩ := four_term_bound_of_multiplicity.dyadic_square_step_bound (C.S x) _ hNonzero
    (four_term_bound_of_multiplicity.four_term_permutation_bound hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2 x hx)
  exact ⟨ratioScale2, by rw [div_mul_eq_div_div_swap]; exact hk⟩

theorem global_direction_order_bound (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hDivMem7 : NormalizedOrdersDivisible u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ)
    (hHeightMinimal : ∀ y, permutedLocalCondition K (C.S y).projectedUnitValuation u σ → C.height x ≤ C.height y) (ratioScale2 : K)
    (hka : (C.S x).projectedUnitValuation ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.excludedDirs x)
    (hneg : secondaryOrder ((C.S x).w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)))) < 0) :
    (Nat.lcm (k (σ 2)) (k (σ 3)) : ℤ) ∣
      secondaryOrder ((C.S x).w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)))) := by
  rw [four_term_bound_of_multiplicity.solution_pair_ratio_relation D u hSolution (C.S x) σ ratioScale2 hka d] at hneg ⊢
  have h3 : (k (σ 3) : ℤ) ∣ secondaryOrder ((C.S x).w d (u (σ 0) / u (σ 3))) :=
    four_term_bound_of_multiplicity.nonzero_coord_ratio_relation hSolution.ne C x d hd _ _ _ fun e he hNoEdge =>
      (four_term_bound_of_multiplicity.four_term_place_bound hG K F D u hSolution hPtolemyLe B hB C hT k hodd hDivMem7 σ hz hActiveBounded2 x hx hHeightMinimal ratioScale2
        hka d hd hneg e he hNoEdge).1
  have h2 : (k (σ 2) : ℤ) ∣ secondaryOrder ((C.S x).w d (u (σ 0) / u (σ 2))) :=
    four_term_bound_of_multiplicity.nonzero_coord_ratio_relation hSolution.ne C x d hd _ _ _ fun e he hNoEdge =>
      (four_term_bound_of_multiplicity.four_term_place_bound hG K F D u hSolution hPtolemyLe B hB C hT k hodd hDivMem7 σ hz hActiveBounded2 x hx hHeightMinimal ratioScale2
        hka d hd hneg e he hNoEdge).2
  rw [four_term_bound_of_multiplicity.solution_pair_sum_nonzero D u hSolution (C.S x) σ hx d] at h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h2) (Int.natCast_dvd.1 h3))

theorem global_multiplicity_estimate (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hDivMem7 : NormalizedOrdersDivisible u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ)
    (hHeightMinimal : ∀ y, permutedLocalCondition K (C.S y).projectedUnitValuation u σ → C.height x ≤ C.height y) (ratioScale2 : K)
    (hka : (C.S x).projectedUnitValuation ((u (σ 0) + u (σ 1)) / (algebraMap K F ratioScale2 * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.excludedDirs x) (i : Fin 2)
    (hpos : 0 < secondaryOrder ((C.S x).w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) -
      algebraMap K F (![0, 1] i)))) :
    (k (σ (Fin.castLE (by norm_num) i)) : ℤ) ∣
      secondaryOrder ((C.S x).w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - algebraMap K F (![0, 1] i))) := by
  fin_cases i
  · change 0 < secondaryOrder ((C.S x).w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - algebraMap K F 0)) at hpos
    change (k (σ 0) : ℤ) ∣ secondaryOrder ((C.S x).w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - algebraMap K F 0))
    rw [(algebraMap K F).map_zero, sub_zero, four_term_bound_of_multiplicity.solution_pair_ratio_relation D u hSolution (C.S x) σ ratioScale2 hka d] at hpos ⊢
    exact four_term_bound_of_multiplicity.nonzero_coord_ratio_relation hSolution.ne C x d hd _ _ _ fun e he hNoEdge =>
      four_term_bound_of_multiplicity.global_log_deriv_estimate hG K F D u hSolution hPtolemyLe B hB C hT k hodd hDivMem7 σ hz hActiveBounded2 x hx hHeightMinimal ratioScale2
        hka d hd hpos e he hNoEdge
  · change 0 < secondaryOrder ((C.S x).w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - algebraMap K F 1)) at hpos
    change (k (σ 1) : ℤ) ∣ secondaryOrder ((C.S x).w d (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3)) - algebraMap K F 1))
    rw [(algebraMap K F).map_one, four_term_bound_of_multiplicity.solution_pair_sum_identity D u hSolution (C.S x) σ hx ratioScale2 hka d] at hpos ⊢
    exact four_term_bound_of_multiplicity.nonzero_coord_ratio_relation hSolution.ne C x d hd _ _ _ fun e he hNoEdge =>
      four_term_bound_of_multiplicity.global_permuted_local_condition hG K F D u hSolution hPtolemyLe B hB C hT k hodd hDivMem7 σ hz hActiveBounded2 x hx hHeightMinimal ratioScale2
        hka d hd hpos e he hNoEdge

theorem four_term_bound_of_multiplicity (hM : OddRamificationReciprocalBound) (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hDivMem7 : NormalizedOrdersDivisible u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u)
    (hActiveBounded2 : ∀ x, ∃ q0, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧ AuxiliaryValuesBelowRadius D (C.S x).projectedUnitValuation (C.S x).δ0 q0 u) (x : C.V) (hx : permutedLocalCondition K (C.S x).projectedUnitValuation u σ)
    (hHeightMinimal : ∀ y, permutedLocalCondition K (C.S y).projectedUnitValuation u σ → C.height x ≤ C.height y) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  obtain ⟨ratioScale2, hka⟩ := global_coord_ratio_bound hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2 x hx
  obtain ⟨hg1, hPairExists2⟩ := solution_ratio_derivative_bound D u hSolution (C.S x).projectedUnitValuation σ hx ratioScale2 hka
  have hl : Odd (Nat.lcm (k (σ 2)) (k (σ 3))) :=
    Odd.of_dvd_nat ((hodd _).mul (hodd _)) (Nat.lcm_dvd_mul _ _)
  have hc : ∀ i : Fin 2, (C.S x).projectedUnitValuation (algebraMap K F (![(0 : K), 1] i)) ≤ 1 ∧ ∀ j, i ≠ j →
      (C.S x).projectedUnitValuation (algebraMap K F (![(0 : K), 1] i - ![(0 : K), 1] j)) = 1 := by
    intro i
    fin_cases i
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · simp
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · simp
      · exact absurd rfl hj
  have hk : ∀ i, Odd (![k (σ 0), k (σ 1)] i) := by
    intro i; fin_cases i <;> simp [hodd]
  have key := hM K F D u hSolution (C.S x) (C.excludedDirs x) (u (σ 0) / (algebraMap K F ratioScale2 * u (σ 3))) 2
    ![0, 1] ![k (σ 0), k (σ 1)] (Nat.lcm (k (σ 2)) (k (σ 3))) (C.localSpec x) hg1 hPairExists2 hk hl hc
    (by norm_num) (fun d hd => ⟨fun hneg => global_direction_order_bound hG K F D u hSolution hPtolemyLe B hB C hT k
      hodd hDivMem7 σ hz hActiveBounded2 x hx hHeightMinimal ratioScale2 hka d hd hneg, fun i hpos => by
        have := global_multiplicity_estimate hG K F D u hSolution hPtolemyLe B hB C hT k hodd hDivMem7 σ hz hActiveBounded2 x hx hHeightMinimal
          ratioScale2 hka d hd i hpos
        fin_cases i <;> simpa using this⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  push_cast at key ⊢
  linarith

theorem one_le_reciprocal_sum_with_lcm (hM : OddRamificationReciprocalBound) (hG : LocalAndDirectionalHypotheses) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hPtolemyLe : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : ArithmeticCore.DiophantineExamples.base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (hT : UniformRadiusAndActiveSet u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (hDivMem7 : NormalizedOrdersDivisible u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ σ) < ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  have hActiveBounded2 := local_bounds_of_general_hypotheses hG K F D u hSolution hPtolemyLe B hB C hT
  obtain ⟨x0, hx0⟩ := four_term_bound_of_local_hypotheses hG K F D u hSolution hPtolemyLe B hB C hT σ hz hActiveBounded2
  have hex : ∃ n, ∃ x, permutedLocalCondition K (C.S x).projectedUnitValuation u σ ∧ C.height x = n := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  exact four_term_bound_of_multiplicity hM hG K F D u hSolution hPtolemyLe B hB C hT k hodd hDivMem7 σ hz hActiveBounded2 x hx
    (fun y hy => hxn ▸ Nat.find_min' hex ⟨y, hy, rfl⟩)

end four_term_reduction_of_local_bounds

open four_term_reduction_of_local_bounds in
theorem four_term_reduction_of_local_bounds : AllHavePairingExclusionReduction := by
  intro hG hM K F _ _ _ _ _ D u hSolution hPtolemyLe B hB C hT hDataZ k hk hDivMem7
  obtain ⟨i, hi⟩ := solution_differential_estimate K F D u hSolution B C
    (fun w i j => four_term_local_estimate K F D u hSolution w i j) hDataZ
  have hLt : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation (u ∘ (swap 1 i.succ : Perm (Fin 4))) <
      ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u := hi
  have hz2 : ∀ x, ArithmeticCore.DiophantineExamples.pairValuationMax D (C.S x).projectedUnitValuation
      (u ∘ (((swap 1 i.succ : Perm (Fin 4)) * swapPairs : Perm (Fin 4)) : Fin 4 → Fin 4)) <
      ArithmeticCore.DiophantineExamples.pairValuationSup D (C.S x).projectedUnitValuation u :=
    fun x => by rw [differential_bound_swap_pairs]; exact hLt x
  have h1 := one_le_reciprocal_sum_with_lcm hM hG K F D u hSolution hPtolemyLe B hB C hT k hk.1 hDivMem7 _ hLt
  have h2 := one_le_reciprocal_sum_with_lcm hM hG K F D u hSolution hPtolemyLe B hB C hT k hk.1 hDivMem7 _ hz2
  simp only [Perm.coe_mul, Function.comp_apply, swap_pairs_zero2, swap_pairs_one, swap_pairs_two2, swap_pairs_three2] at h2
  rcases hk.2.2 (swap 1 i.succ) with h | h <;> linarith

end ArithmeticCore.DiophantineExamples
