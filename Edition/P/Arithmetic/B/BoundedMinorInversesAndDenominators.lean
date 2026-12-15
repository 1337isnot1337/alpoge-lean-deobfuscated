/- Reading edition
Selects invertible row minors with absolute value or height bounds and constructs a common
denominator controlling both finite and infinite places.
-/

module
public import P.Arithmetic.B.BoundedCoordinatesInSelectedBases
public import P.Arithmetic.L.LinearSystemSolutionHeightBounds
public import P.Arithmetic.N.NumberFieldHeightsAndLocalBounds

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain StatementData

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem exists_minor_inverse_abs_le_one {k : Type*} [Field k] (v : AbsoluteValue k ℝ) {ι : Type*} [Finite ι] {m : ℕ}
    (A : Matrix ι (Fin m) k) (hA : LinearIndependent k A.col) :
    ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) k), M * A.submatrix I id = 1 ∧ ∀ e a, v ((A * M) e a) ≤ 1 := by
  classical
  let := Fintype.ofFinite ι
  have hRowsIndep : LinearIndependent k A.transpose.row := by rwa [Matrix.row_transpose]
  have hr : finrank k (Submodule.span k (Set.range A.row)) = m := by
    rw [← A.rank_eq_finrank_span_row, ← A.rank_transpose, hRowsIndep.rank_matrix, Fintype.card_fin]
  obtain ⟨J, hJProp, hc⟩ := exists_basis_bounded_coordinates v A.row hr
  choose c hc₁ hc₂ using hc
  set B := A.submatrix J id
  have hB : IsUnit B := Matrix.linearIndependent_rows_iff_isUnit.1 hJProp
  have hAB : A = Matrix.of c * B := by
    ext e a
    have h := congrFun (hc₂ e) a
    simpa [Matrix.mul_apply, B, Matrix.row, Finset.sum_apply] using h
  refine ⟨J, B⁻¹, B.nonsing_inv_mul ((B.isUnit_iff_isUnit_det).1 hB), fun e a => ?_⟩
  rw [hAB, Matrix.mul_assoc, B.mul_nonsing_inv ((B.isUnit_iff_isUnit_det).1 hB), Matrix.mul_one]
  exact hc₁ e a

theorem exists_minor_inverse_height_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (A : Matrix ι (Fin m) F) (H : ℝ), 0 ≤ H →
      LinearIndependent F A.col → (∀ e a, ht (A e a) ≤ H) →
      ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) F), M * A.submatrix I id = 1 ∧
        ∀ a b, ht (M a b) ≤ C * (H + 1) := by
  obtain ⟨C, hC, hCSpec⟩ := uniform_solution_height_bound (Fin m)
  refine ⟨C, hC, fun F _ _ ι _ A H hH hA hAExtra => ?_⟩
  classical
  obtain ⟨I, hI⟩ := exists_submatrix_det_ne_zero_of_col_indep A hA
  set B := A.submatrix I id
  have hDetUnit : IsUnit B.det := isUnit_iff_ne_zero.2 hI
  refine ⟨I, B⁻¹, B.nonsing_inv_mul hDetUnit, fun a b => ?_⟩
  have hcols : LinearIndependent F B.col :=
    Matrix.linearIndependent_cols_iff_isUnit.2 ((B.isUnit_iff_isUnit_det).2 hDetUnit)
  have hmul : B.mulVec (fun a => B⁻¹ a b) = fun i => (1 : Matrix (Fin m) (Fin m) F) i b := by
    ext i
    rw [← B.mul_nonsing_inv hDetUnit]
    rfl
  refine hCSpec F (Fin m) B _ _ H hH hcols (fun i j => hAExtra _ _) (fun i => ?_) hmul a
  rw [Matrix.one_apply]
  split_ifs <;> simpa using hH

theorem exists_bounded_common_denominator2 {F : Type} [Field F] [NumberField F] {α : Type*} [Fintype α] (y : α → F)
    {H : ℝ} (hH : 0 ≤ H) (hy : ∀ i, ht (y i) ≤ H) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ finrank ℚ F * (Fintype.card α + 1) * H + 1 ∧
      (∀ (l : HeightOneSpectrum (𝓞 F)) i, l.valuation F (N * y i) ≤ 1) ∧
      ∀ (v : InfinitePlace F) i, v (y i) ≤ N := by
  classical
  obtain ⟨N₀, hN₀, hN0Prop, hw⟩ := exists_common_denominator_log_le3 y
  set d : ℝ := (finrank ℚ F : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set K : ℕ := ⌈Real.exp (d * H)⌉₊
  have hExpGeOne : 1 ≤ Real.exp (d * H) := Real.one_le_exp (mul_nonneg hd hH)
  have hK : 0 < K := Nat.ceil_pos.2 (Real.exp_pos _)
  have hK2 : (K : ℝ) ≤ 2 * Real.exp (d * H) := by
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (d * H)).le]
  refine ⟨N₀ * K, Nat.mul_pos hN₀ hK, ?_, fun l i => ?_, fun v i => ?_⟩
  · have hsum : ∑ i, ht (y i) ≤ Fintype.card α * H := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hy i
    have hLogKLe : Real.log K ≤ 1 + d * H := by
      calc Real.log K ≤ Real.log (2 * Real.exp (d * H)) :=
            Real.log_le_log (by exact_mod_cast hK) hK2
        _ = Real.log 2 + d * H := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 1 + d * H := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hN₀.ne') (by exact_mod_cast hK.ne')]
    nlinarith [mul_le_mul_of_nonneg_left hsum hd]
  · have hValMulLeOne : l.valuation F (N₀ * y i) ≤ 1 := by
      rw [← mk_le_one_iff_valuation_le_one, map_mul]
      have hle : FinitePlace.mk l (y i) ≤ ∏ j, max 1 (FinitePlace.mk l (y j)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => max 1 (FinitePlace.mk l (y j))) (Finset.mem_univ i)]
        exact (le_max_right 1 _).trans (le_mul_of_one_le_right (by positivity)
          (Finset.one_le_prod₀ fun j _ => le_max_left _ _))
      exact (mul_le_mul_of_nonneg_left hle (apply_nonneg _ _)).trans (hw _)
    have hValKLe : l.valuation F (K : F) ≤ 1 := by
      have : (K : F) = algebraMap (𝓞 F) F (K : 𝓞 F) := by simp
      rw [this]
      exact l.valuation_le_one _
    rw [Nat.cast_mul, mul_comm (N₀ : F), mul_assoc, map_mul]
    exact mul_le_one' hValKLe hValMulLeOne
  · have h1 : Real.log (max 1 (v (y i))) ≤ d * H :=
      (log_max_infinite_le_finrank_mul_ht v (y i)).trans (mul_le_mul_of_nonneg_left (hy i) hd)
    have h2 : max 1 (v (y i)) ≤ Real.exp (d * H) :=
      (Real.log_le_iff_le_exp (by positivity)).1 h1
    have h3 : (K : ℝ) ≤ N₀ * K := le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hN₀)
    push_cast
    calc v (y i) ≤ max 1 (v (y i)) := le_max_right _ _
      _ ≤ Real.exp (d * H) := h2
      _ ≤ K := Nat.le_ceil _
      _ ≤ N₀ * K := h3

end ArithmeticCore.FrobeniusProjectiveFiltration
