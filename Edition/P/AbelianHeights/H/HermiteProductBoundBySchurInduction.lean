/- Reading edition
Proves Hermite's bound ∏ Yᵢᵢ ≤ (4/3)^{g(g−1)/2} det Y after unimodular change, by
induction using Schur complements, block unimodular extensions and a minimal first
diagonal entry.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix FaltingsHeightBounds

private def schurComplement3 {g : ℕ} (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun j k ↦ Y j.succ k.succ - Y 0 j.succ * Y 0 k.succ / Y 0 0

private theorem quadForm_schurComplement {g : ℕ}
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (x : Fin g → ℝ) :
    x ⬝ᵥ schurComplement3 Y *ᵥ x = ∑ i, x i * ∑ j, Y i.succ j.succ * x j -
      (∑ j, Y 0 j.succ * x j) ^ 2 / Y 0 0 := by
  simp only [dotProduct, mulVec, schurComplement3, of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [sq, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem quadForm_cons_eq_complete_square {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) (t : ℝ) (x : Fin g → ℝ) :
    (Fin.cons t x : Fin (g + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.cons t x : Fin (g + 1) → ℝ) =
      Y 0 0 * (t + (∑ j, Y 0 j.succ * x j) / Y 0 0) ^ 2 + x ⬝ᵥ schurComplement3 Y *ᵥ x := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  rw [quadForm_schurComplement]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs, mul_add,
    Finset.sum_add_distrib]
  have e : ∑ i, x i * (Y 0 i.succ * t) = t * ∑ j, Y 0 j.succ * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  field_simp
  ring

private theorem det_eq_mul_det_schurComplement {g : ℕ}
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) :
    Y.det = Y 0 0 * (schurComplement3 Y).det := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ :=
    1 - Matrix.of fun i j ↦ if j = 0 ∧ i ≠ 0 then Y i 0 / Y 0 0 else 0 with hL
  have hBlockTri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hji : i < j := hij
    have hj : j ≠ 0 := fun h ↦ by simp [h] at hji
    simp [hL, hj, one_apply, hji.ne]
  have hDetOne : L.det = 1 := by
    rw [det_of_isLowerTriangular L hBlockTri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hL]
  have hMulEntry : ∀ i k, (L * Y) i k = Y i k - if i ≠ 0 then Y i 0 / Y 0 0 * Y 0 k else 0 := by
    intro i k
    rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, mul_apply]
    congr 1
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  have h1 : (L * Y).det = Y.det := by rw [det_mul, hDetOne, one_mul]
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin g, (L * Y) i.succ 0 = 0 := fun i ↦ by
    rw [hMulEntry]; simp [hs]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  congr 1
  · simp [hMulEntry]
  · congr 1
    ext j k
    simp [hMulEntry, schurComplement3, hs]
    ring

private theorem posDef_schurComplement {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : (schurComplement3 Y).PosDef := by
  have hT : Yᵀ = Y := by
    have := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hT 0) j.succ
  have h0 : 0 < Y 0 0 := hY.diag_pos
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [transpose_apply, schurComplement3, of_apply]
    rw [show Y k.succ j.succ = Y j.succ k.succ by
      simpa [transpose_apply] using congrFun (congrFun hT j.succ) k.succ]
    ring
  · have hWitness : (Fin.cons (-(∑ j, Y 0 j.succ * x j) / Y 0 0) x : Fin (g + 1) → ℝ) ≠ 0 := by
      intro h
      apply hx
      funext j
      simpa using congrFun h j.succ
    have hp := hY.dotProduct_mulVec_pos hWitness
    rw [star_trivial, quadForm_cons_eq_complete_square hT h0.ne'] at hp
    rw [star_trivial]
    have : -(∑ j, Y 0 j.succ * x j) / Y 0 0 + (∑ j, Y 0 j.succ * x j) / Y 0 0 = 0 := by ring
    simpa [this] using hp

private def blockUnimodularExtension {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 r) fun i ↦ Fin.cons 0 (W i))

private theorem det_blockUnimodularExtension {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (blockUnimodularExtension r W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [blockUnimodularExtension, of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem blockUnimodularExtension_col_zero {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (fun i ↦ (blockUnimodularExtension r W i 0 : ℝ)) = Fin.cons 1 0 := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [blockUnimodularExtension]

private theorem blockUnimodularExtension_col_succ {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (j : Fin g) :
    (fun i ↦ (blockUnimodularExtension r W i j.succ : ℝ)) = Fin.cons (r j : ℝ) (fun i ↦ (W i j : ℝ)) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [blockUnimodularExtension]

private theorem exists_min_first_diagonal {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∀ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det → ∀ k,
        integralCongruence2 Y U 0 0 ≤ integralCongruence2 Y V k k := by
  classical
  obtain ⟨K, hK⟩ := exists_lattice_coordinate_bound hY (Y 0 0)
  let f : (Fin (g + 1) → ℤ) → ℝ := fun v ↦ (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ))
  have hcol : ∀ (V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) k,
      integralCongruence2 Y V k k = f (fun i ↦ V i k) := fun V k ↦ integral_congruence_apply Y V k k
  let T : Set (Fin (g + 1) → ℤ) :=
    {v | (∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ ∃ k, (fun i ↦ V i k) = v) ∧
      f v ≤ Y 0 0}
  have hT : T.Finite := (Set.finite_Icc (fun _ ↦ -K) (fun _ ↦ K)).subset fun v hWitness ↦
    ⟨fun i ↦ neg_le_of_abs_le (hK v hWitness.2 i), fun i ↦ le_of_abs_le (hK v hWitness.2 i)⟩
  have h1 : integralCongruence2 Y 1 0 0 = Y 0 0 := by simp [integralCongruence2]
  have hNonempty : hT.toFinset.Nonempty := ⟨fun i ↦ (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) i 0, by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨1, by simp, 0, rfl⟩, by rw [← hcol, h1]⟩⟩
  obtain ⟨v₀, hv₀, hBelowFind⟩ := hT.toFinset.exists_min_image f hNonempty
  rw [Set.Finite.mem_toFinset] at hv₀
  obtain ⟨⟨V₀, hV0Mem, k₀, rfl⟩, hle⟩ := hv₀
  refine ⟨V₀.submatrix id (Equiv.swap 0 k₀), ?_, fun V hV k ↦ ?_⟩
  · rw [det_permute']
    refine IsUnit.mul ?_ hV0Mem
    simp
  · have h0 : integralCongruence2 Y (V₀.submatrix id (Equiv.swap 0 k₀)) 0 0 = f (fun i ↦ V₀ i k₀) := by
      rw [integral_congruence_permute_columns, submatrix_apply, Equiv.swap_apply_left, hcol]
    rw [h0, hcol]
    by_cases hWitness : f (fun i ↦ V i k) ≤ Y 0 0
    · exact hBelowFind _ ((Set.Finite.mem_toFinset hT).2 ⟨⟨V, hV, k, rfl⟩, hWitness⟩)
    · exact hle.trans (le_of_not_ge hWitness)

private theorem hermite_step_bound {g : ℕ} {C : ℝ}
    (hA : ∀ S : Matrix (Fin g) (Fin g) ℝ, S.PosDef →
      ∃ W : Matrix (Fin g) (Fin g) ℤ, IsUnit W.det ∧ ∏ i, integralCongruence2 S W i i ≤ C * S.det)
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∏ i, integralCongruence2 Y U i i ≤ (4 / 3) ^ g * C * Y.det := by
  classical
  obtain ⟨U₁, hU₁, hBelowFind⟩ := exists_min_first_diagonal hY
  set Y₁ := integralCongruence2 Y U₁ with det_symm
  have hY1PosDef : Y₁.PosDef := pos_def_integral_congruence hY hU₁
  have hsymm : Y₁ᵀ = Y₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hY1PosDef.isHermitian.eq
  set a := Y₁ 0 0 with haDef
  have ha : 0 < a := hY1PosDef.diag_pos
  set S := schurComplement3 Y₁ with hS4
  have hS : S.PosDef := posDef_schurComplement hY1PosDef
  obtain ⟨W, hW, hWSpec⟩ := hA S hS
  set β : Fin g → ℝ := fun j ↦ (∑ k, Y₁ 0 k.succ * (W k j : ℝ)) / a with hβ
  set r : Fin g → ℤ := fun j ↦ -round (β j) with hr
  set V := blockUnimodularExtension r W with hVDef
  have hV : IsUnit V.det := by rw [hVDef, det_blockUnimodularExtension]; exact hW
  have hUV : IsUnit (U₁ * V).det := by rw [det_mul]; exact hU₁.mul hV
  have hCongrEq : integralCongruence2 Y (U₁ * V) = integralCongruence2 Y₁ V := integral_congruence_mul3 Y U₁ V
  have h0 : integralCongruence2 Y₁ V 0 0 = a := by
    rw [integral_congruence_apply, blockUnimodularExtension_col_zero, quadForm_cons_eq_complete_square hsymm ha.ne']
    simp [haDef]
  have hsucc : ∀ j, integralCongruence2 Y₁ V j.succ j.succ = a * ((r j : ℝ) + β j) ^ 2 + integralCongruence2 S W j j := by
    intro j
    rw [integral_congruence_apply, blockUnimodularExtension_col_succ, quadForm_cons_eq_complete_square hsymm ha.ne',
      integral_congruence_apply]
  have hq : ∀ j, ((r j : ℝ) + β j) ^ 2 ≤ 1 / 4 := by
    intro j
    have h := abs_sub_round (β j)
    have h' : |(r j : ℝ) + β j| ≤ 1 / 2 := by
      rw [hr]; push_cast; rw [neg_add_eq_sub]; exact h
    nlinarith [abs_nonneg ((r j : ℝ) + β j), sq_abs ((r j : ℝ) + β j)]
  have hs : ∀ j, 0 < integralCongruence2 S W j j := fun j ↦ (pos_def_integral_congruence hS hW).diag_pos
  have hdiag : ∀ j, integralCongruence2 Y₁ V j.succ j.succ ≤ 4 / 3 * integralCongruence2 S W j j := by
    intro j
    have hm := hBelowFind (U₁ * V) hUV j.succ
    rw [hCongrEq, hsucc] at hm
    rw [hsucc]
    nlinarith [hq j, hs j]
  have hDiagNonneg3 : ∀ j : Fin g, 0 ≤ integralCongruence2 Y₁ V j.succ j.succ := by
    intro j; rw [hsucc]; nlinarith [hs j, sq_nonneg ((r j : ℝ) + β j)]
  refine ⟨U₁ * V, hUV, ?_⟩
  rw [hCongrEq, Fin.prod_univ_succ, h0]
  have hDetEq : Y.det = a * S.det := by
    rw [← det_integral_congruence_of_is_unit Y hU₁, ← det_symm, det_eq_mul_det_schurComplement hsymm ha.ne']
  have hle : ∏ j : Fin g, integralCongruence2 Y₁ V j.succ j.succ ≤ (4 / 3) ^ g * (C * S.det) := by
    calc ∏ j : Fin g, integralCongruence2 Y₁ V j.succ j.succ
        ≤ ∏ j : Fin g, (4 / 3 * integralCongruence2 S W j j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ hDiagNonneg3 j) (fun j _ ↦ hdiag j)
      _ = (4 / 3) ^ g * ∏ j : Fin g, integralCongruence2 S W j j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 / 3) ^ g * (C * S.det) := by gcongr
  rw [hDetEq]
  calc a * ∏ j : Fin g, integralCongruence2 Y₁ V j.succ j.succ ≤ a * ((4 / 3) ^ g * (C * S.det)) := by
        gcongr
    _ = (4 / 3) ^ g * C * (a * S.det) := by ring


private theorem triangular_succ_identity (g : ℕ) :
    (g + 1) * (g + 1 - 1) / 2 = g + g * (g - 1) / 2 := by
  rw [Nat.add_sub_cancel]
  cases g with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    omega

private theorem hermiteBound_succ (g : ℕ) :
    hermiteBound (g + 1) = (4 / 3) ^ g * hermiteBound g := by
  rw [hermiteBound, hermiteBound, triangular_succ_identity, pow_add]

theorem minkowski_product_bound_holds : MinkowskiProductBoundHolds := by
  intro g
  refine ⟨by unfold hermiteBound; positivity, ?_⟩
  induction g with
  | zero => exact fun Y _ ↦ ⟨1, by simp, by simp [hermiteBound]⟩
  | succ g ih =>
    intro Y hY
    rw [hermiteBound_succ]
    exact hermite_step_bound ih hY

end ArithmeticCore.AbelianHeights2
