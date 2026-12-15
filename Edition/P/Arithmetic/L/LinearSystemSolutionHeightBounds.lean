/- Reading edition
Uses determinant height estimates to bound coordinates of solutions to systems with
independent columns and proves membership in the height controlled ring.
-/

module
public import P.Arithmetic.H.HeightControlledCoefficientRing
public import P.Arithmetic.B.BoundedCoordinatesInSelectedBases

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData

section BoundedLinearSystemSolution

variable {F : Type} [Field F] [NumberField F]

private def detHeightConstant (n : ℕ) : ℝ := Real.log n.factorial + n.factorial * n

private theorem det_place_factor_nonneg (n : ℕ) : 0 ≤ detHeightConstant n :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast n.factorial_pos)) (by positivity)

private theorem ht_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n F) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, ht (M i j) ≤ B) : ht M.det ≤ detHeightConstant (Fintype.card n) * (B + 1) := by
  have hPointwise : ∀ σ : Equiv.Perm n, ht (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ Fintype.card n * B := by
    intro σ
    have hp : ht (∏ i, M (σ i) i) ≤ Fintype.card n * B :=
      (ht_prod_le2 _ _).trans (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hp
  rw [Matrix.det_apply]
  refine (ht_sum_le7 _ _).trans ?_
  have hs := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hPointwise σ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at hs
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card n).factorial by exact_mod_cast Nat.factorial_pos _)
  rw [Finset.card_univ, Fintype.card_perm]
  unfold detHeightConstant
  nlinarith [mul_nonneg hl hB,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card n).factorial) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]

private theorem ht_solution_le_det_factor {r m : Type*} [Fintype r] [Finite m] (A : Matrix m r F) (b : m → F)
    (c : r → F) {B : ℝ} (hB : 0 ≤ B) (hA : LinearIndependent F A.col) (hAB : ∀ i j, ht (A i j) ≤ B)
    (hb : ∀ i, ht (b i) ≤ B) (h : A.mulVec c = b) (j : r) :
    ht (c j) ≤ 2 * detHeightConstant (Fintype.card r) * (B + 1) := by
  classical
  obtain ⟨I, hI⟩ := exists_submatrix_det_ne_zero_of_col_indep A hA
  set M := A.submatrix I id
  have hPowerBound : M.mulVec c = fun i => b (I i) := by
    ext i; rw [← h]; rfl
  have hc : M.det • c = M.cramer (fun i => b (I i)) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hPowerBound, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcj : c j = (M.updateCol j fun i => b (I i)).det / M.det := by
    rw [← Matrix.cramer_apply, ← hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h1 := ht_det_le M hB fun i k => hAB (I i) k
  have h2 := ht_det_le (M.updateCol j fun i => b (I i)) hB fun i k => by
    rw [Matrix.updateCol_apply]; split_ifs
    exacts [hb _, hAB _ _]
  rw [hcj]
  linarith [ht_div_le (M.updateCol j fun i => b (I i)).det M.det]

end BoundedLinearSystemSolution

theorem uniform_solution_height_bound (r : Type*) [Fintype r] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (m : Type) [Finite m] (A : Matrix m r F) (b : m → F) (c : r → F) (B : ℝ),
      0 ≤ B → LinearIndependent F A.col → (∀ i j, ht (A i j) ≤ B) → (∀ i, ht (b i) ≤ B) → A.mulVec c = b →
      ∀ j, ht (c j) ≤ C * (B + 1) :=
  ⟨2 * detHeightConstant (Fintype.card r), by linarith [det_place_factor_nonneg (Fintype.card r)],
    fun _ _ _ _ _ A b c _ hB hA hAB hb h j => ht_solution_le_det_factor A b c hB hA hAB hb h j⟩

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem heightControlledRing.solution_coordinate_mem {m r : Type*} [Finite m] [Fintype r] (A : Matrix m r (heightControlledRing F H))
    (b : m → heightControlledRing F H) (c : r → ∀ o, F o)
    (h : ∀ o, (∀ j, c j o = 0) ∨ (LinearIndependent (F o) (A.map (heightControlledRing.value2 o)).col ∧
      (A.map (heightControlledRing.value2 o)).mulVec (fun j => c j o) = fun i => (b i).1 o)) (j : r) :
    c j ∈ heightControlledRing F H := by
  obtain ⟨K, hK, hx⟩ := heightControlledRing.finite_bddAbove (Sum.elim (fun p : m × r => A p.1 p.2) b)
  set C := 2 * detHeightConstant (Fintype.card r)
  have hC : 0 ≤ C := by linarith [det_place_factor_nonneg (Fintype.card r)]
  refine heightControlledRing.mem_subsystem_iff.2 ⟨C * (K + 1), fun o => ?_⟩
  have hM : 1 ≤ max 1 (H o) := le_max_left _ _
  rcases h o with h0 | ⟨hA, hCeilBound3⟩
  · rw [h0 j, ht_zero]; positivity
  · have := ht_solution_le_det_factor _ _ _ (by positivity) hA (fun i k => hx (Sum.inl (i, k)) o)
      (fun i => hx (Sum.inr i) o) hCeilBound3 j
    refine this.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hM hC]

end ArithmeticCore.FrobeniusProjectiveFiltration
