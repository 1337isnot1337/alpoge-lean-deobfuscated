/- Reading edition
Studies sums of tensors glued along a common label on a vertex subset, bounding valuations
of such partial diagonal sums by restricted growth times the logarithm of the label count.
-/

module

public import P.Auxiliary.P.PolynomialDegenerationColorBounds
import P.Auxiliary.L.LagrangeBasisAtIntegerNodes

@[expose] public section

open Finset

namespace AuxiliaryTheory.ImportedChain

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : TensorValuation P)

noncomputable def restrictedGrade (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem restricted_grade_univ (y : V → P) : restrictedGrade F y univ = F.g y :=
  F.g_eq_of_range_eq (Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩)

def partialDiagonalSum (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem partial_diagonal_sum_of_constant {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ)
    {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : partialDiagonalSum S T z = T m fun v => (z v).1 := by
  obtain ⟨u₀, huZeroMem⟩ := hS
  have e : ∀ m', (∀ u ∈ S, (z u).2 = m') ↔ m = m' := fun m' =>
    ⟨fun h' => (h u₀ huZeroMem).symm.trans (h' u₀ huZeroMem), fun e u hu => e ▸ h u hu⟩
  simp [partialDiagonalSum, e]

theorem partial_diagonal_sum_of_ne {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V}
    (hu : u ∈ S) (hWitness : v ∈ S) (h : (z u).2 ≠ (z v).2) : partialDiagonalSum S T z = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h' => h ((h' u hu).trans (h' v hWitness).symm)

theorem val_partial_sum_insert_le (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (q : V) :
    F.val (mkLabeled (partialDiagonalSum (insert q S) T) y) ≤
      F.val (mkLabeled (partialDiagonalSum S T) y) +
        (restrictedGrade F y (insert q S) - restrictedGrade F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ x, partialDiagonalSum S T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 :=
    fun x hx u hu v hWitness => by_contra fun h => hx (partial_diagonal_sum_of_ne T hu hWitness h)
  refine le_trans ?_ (F.val_colorConstraint_le (partialDiagonalSum S T) y S hS (fun _ a => a.2) hc q)
  refine F.upper_companion (RatRestricts.sub' (fun _ a => (a, a.2)) fun x => ?_) y
  dsimp only
  split_ifs with hq
  · unfold partialDiagonalSum
    refine sum_congr rfl fun m _ => if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu),
      fun h u hu => ?_⟩ rfl rfl
    obtain rfl | hu := mem_insert.1 hu
    · obtain ⟨u₀, h₀⟩ := hS
      exact (hq u₀ h₀).symm.trans (h u₀ h₀)
    · exact h u hu
  · exact sum_eq_zero fun _ _ => if_neg fun h => hq fun u hu =>
      (h u (mem_insert_of_mem hu)).trans (h q (mem_insert_self q S)).symm

theorem val_partial_sum_union_le (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (B : Finset V) :
    F.val (mkLabeled (partialDiagonalSum (B ∪ S) T) y) ≤
      F.val (mkLabeled (partialDiagonalSum S T) y) +
        (restrictedGrade F y (B ∪ S) - restrictedGrade F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    rw [insert_union]
    have := val_partial_sum_insert_le F T y (S := B ∪ S) (hS.mono subset_union_right) q
    linarith

theorem perm_diagonal_restricts_sum_power [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    RatRestricts (tensor2 (diagonalIndicator (A := Equiv.Perm M) univ) (bigTensor (X := fun _ : M => X) T))
      (bigTensor (X := fun (_ : M) v => X v × M) fun _ => partialDiagonalSum univ T) := by
  refine RatRestricts.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  dsimp only [tensor2, bigTensor, diagonalIndicator]
  split_ifs with h
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [one_mul, ← Equiv.prod_comp (z v₀).1 fun m => T m fun v => (z v).2 m]
    refine prod_congr rfl fun i _ => ?_
    rw [partial_diagonal_sum_of_constant univ_nonempty T (z := fun v => ((z v).2 ((z v).1 i), (z v).1 i))
      (m := (z v₀).1 i) fun u _ => by rw [h u (mem_univ _) v₀ (mem_univ _)]]
    exact congrArg _ (funext fun v => by dsimp only; rw [h v (mem_univ _) v₀ (mem_univ _)])
  · push_neg at h
    obtain ⟨u, -, v, -, huv⟩ := h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 huv
    rw [zero_mul]
    refine Eq.symm (prod_eq_zero (mem_univ i) (partial_diagonal_sum_of_ne T (mem_univ u) (mem_univ v) ?_))
    exact hi

theorem mul_log_sub_le_log_factorial (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h := Real.log_le_log (div_pos hp hf) (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N)
  rw [Real.log_div hp.ne' hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem val_full_sum_lower_bound_sub_one [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mkLabeled (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (mkLabeled (partialDiagonalSum univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (hT m)
  have hs : partialDiagonalSum univ T ≠ 0 := fun h0 => hx (by
    simpa [h0] using (partial_diagonal_sum_of_constant univ_nonempty T (z := fun v => (x v, m)) fun _ _ => rfl).symm)
  have key := F.upper_companion (perm_diagonal_restricts_sum_power T) y
  rw [F.mul _ _ y (diagonal_ne_zero _) (bigTensor_ne_zero hT), F.val_uniform, F.bigTensor _ hT,
    F.bigTensor _ fun _ => hs, Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul,
    show (F.g fun v : (univ : Finset V) => y v) = F.g y from restricted_grade_univ F y] at key
  have hsum : (Fintype.card M : ℝ) * s ≤ ∑ m, F.val (mkLabeled (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (mkLabeled (T m) y)) s fun m _ => (h m).2
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hM
  linarith [mul_le_mul_of_nonneg_left (mul_log_sub_le_log_factorial (Fintype.card M)) (F.g_nonneg2 y)]

theorem word_sum_restricts_full_sum_power [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    RatRestricts (partialDiagonalSum univ fun w : Fin n → M => bigTensor (X := fun _ : Fin n => X) fun i => T (w i))
      (scale2 n (partialDiagonalSum univ T)) := by
  refine RatRestricts.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z v₀).2
  · rw [partial_diagonal_sum_of_constant univ_nonempty _ fun u _ => h u]
    dsimp only [bigTensor, scale2]
    exact prod_congr rfl fun i _ =>
      (partial_diagonal_sum_of_constant univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) (m := (z v₀).2 i)
        fun u _ => congrFun (h u) i).symm
  · push_neg at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [partial_diagonal_sum_of_ne _ (mem_univ u) (mem_univ v₀) hu]
    dsimp only [scale2]
    refine Eq.symm (prod_eq_zero (mem_univ i) (partial_diagonal_sum_of_ne T (mem_univ u) (mem_univ v₀) ?_))
    exact hi

theorem val_full_sum_lower_bound [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mkLabeled (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (mkLabeled (partialDiagonalSum univ T) y) := by
  refine Interpolation2.le_of_linear_const_bound (c := F.g y) fun n => ?_
  have hw : ∀ w : Fin n → M, bigTensor (X := fun _ : Fin n => X) (fun i => T (w i)) ≠ 0 ∧
      n * s ≤ F.val (mkLabeled (bigTensor (X := fun _ : Fin n => X) fun i => T (w i)) y) := fun w => by
    refine ⟨bigTensor_ne_zero fun i => (h (w i)).1, ?_⟩
    rw [F.bigTensor _ fun i => (h (w i)).1]
    simpa using card_nsmul_le_sum univ (fun i => F.val (mkLabeled (T (w i)) y)) s fun i _ => (h (w i)).2
  have h1 := val_full_sum_lower_bound_sub_one F _ y hw
  have h2 := F.upper_companion (word_sum_restricts_full_sum_power T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem val_partial_sum_lower_bound [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V}
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mkLabeled (T m) y)) :
    s + restrictedGrade F y S * Real.log (Fintype.card M) ≤ F.val (mkLabeled (partialDiagonalSum S T) y) := by
  haveI : Nonempty V := ⟨hS.choose⟩
  have h1 := val_partial_sum_union_le F T y hS univ
  rw [union_eq_left.2 (subset_univ S), restricted_grade_univ] at h1
  linarith [val_full_sum_lower_bound F T y h]

end AuxiliaryTheory.ImportedChain
