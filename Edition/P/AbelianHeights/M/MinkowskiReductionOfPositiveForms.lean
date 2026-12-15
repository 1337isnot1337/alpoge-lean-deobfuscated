/- Reading edition
Uses finiteness of unimodular transforms with bounded diagonal product and transvection
steps to show positive definite real matrices admit reduced unimodular equivalents with
controlled diagonal and off-diagonal entries.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix FaltingsHeightBounds

private theorem exists_diag_lower_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ k, δ ≤ integralCongruence2 Y U k k := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_lattice_lower_bound hY
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun U hU k ↦ ?_⟩
  have hcol : (fun i ↦ U i k) ≠ 0 := by
    intro h
    exact hU.ne_zero (det_eq_zero_of_column_eq_zero k fun i ↦ congrFun h i)
  rw [integral_congruence_apply]
  exact (min_le_left _ _).trans (hle _ hcol)

private theorem finite_bounded_diag_product {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    (P : ℝ) :
    {U : Matrix (Fin g) (Fin g) ℤ | IsUnit U.det ∧ ∏ i, integralCongruence2 Y U i i ≤ P}.Finite := by
  obtain ⟨δ, hδ, hδ1, hle⟩ := exists_diag_lower_bound hY
  obtain ⟨K, hK⟩ := exists_lattice_coordinate_bound hY (P / δ ^ g)
  refine (Set.finite_Icc (-(fun _ _ ↦ K) : Fin g → Fin g → ℤ) (fun _ _ ↦ K)).subset ?_
  rintro (U : Matrix (Fin g) (Fin g) ℤ) ⟨hU, hP⟩
  have hentry : ∀ k, integralCongruence2 Y U k k ≤ P / δ ^ g := by
    intro k
    rw [le_div_iff₀ (pow_pos hδ g)]
    have h1 : δ ^ g ≤ ∏ i ∈ Finset.univ.erase k, integralCongruence2 Y U i i := by
      calc δ ^ g ≤ δ ^ (Finset.univ.erase k).card :=
            pow_le_pow_of_le_one hδ.le hδ1 (Finset.card_erase_le.trans (by simp))
        _ = ∏ i ∈ Finset.univ.erase k, δ := (Finset.prod_const δ).symm
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) (fun i _ ↦ hle U hU i)
    calc integralCongruence2 Y U k k * δ ^ g
        ≤ integralCongruence2 Y U k k * ∏ i ∈ Finset.univ.erase k, integralCongruence2 Y U i i :=
          mul_le_mul_of_nonneg_left h1 (hδ.le.trans (hle U hU k))
      _ = ∏ i, integralCongruence2 Y U i i :=
          Finset.mul_prod_erase Finset.univ (fun i ↦ integralCongruence2 Y U i i) (Finset.mem_univ k)
      _ ≤ P := hP
  have hb : ∀ i k, |U i k| ≤ K := fun i k ↦
    hK (fun i ↦ U i k) (by have := hentry k; rwa [integral_congruence_apply] at this) i
  refine Set.mem_Icc.2 ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
  · simpa using (abs_le.1 (hb i k)).1
  · exact (abs_le.1 (hb i k)).2

private theorem transvection_diag_entry {g : ℕ} {G : Matrix (Fin g) (Fin g) ℝ}
    (hG : Gᵀ = G) {i j : Fin g} (hij : i ≠ j) (c : ℤ) (k : Fin g) :
    integralCongruence2 G (transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
  have hji : G j i = G i j := by simpa using congrFun (congrFun hG i) j
  rw [integral_congruence_apply]
  split_ifs with hk
  · subst hk
    have hcol : (fun l ↦ ((transvection i k c l k : ℤ) : ℝ)) =
        Pi.single k 1 + (c : ℝ) • Pi.single i 1 := by
      funext l
      by_cases hl : l = k
      · subst hl
        simp [transvection, hij]
      · by_cases hli : l = i
        · subst hli
          simp [transvection, hl]
        · simp [transvection, one_apply, hl, hli, Ne.symm hli]
    rw [hcol]
    simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, dotProduct_smul,
      smul_dotProduct, mulVec_single_one, single_dotProduct, col_apply, smul_eq_mul, one_mul]
    rw [hji]
    ring
  · have hcol : (fun l ↦ ((transvection i j c l k : ℤ) : ℝ)) = Pi.single k 1 := by
      funext l
      simp [transvection, one_apply, Pi.single_apply, Ne.symm hk]
    rw [hcol]
    simp

private theorem exists_size_reduced {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) {U₀ : Matrix (Fin g) (Fin g) ℤ} (hU₀ : IsUnit U₀.det) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∏ i, integralCongruence2 Y U i i ≤ ∏ i, integralCongruence2 Y U₀ i i ∧
        ∀ i j, i ≠ j → 2 * |integralCongruence2 Y U i j| ≤ integralCongruence2 Y U i i := by
  have hfin := finite_bounded_diag_product hY (∏ i, integralCongruence2 Y U₀ i i)
  obtain ⟨U, hUMem, hUMin⟩ := hfin.toFinset.exists_min_image (fun U ↦ ∏ i, integralCongruence2 Y U i i)
    ⟨U₀, hfin.mem_toFinset.2 ⟨hU₀, le_rfl⟩⟩
  obtain ⟨hU, hUSpec⟩ := hfin.mem_toFinset.1 hUMem
  refine ⟨U, hU, hUSpec, fun i j hij ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hPosDef : (integralCongruence2 Y U).PosDef := pos_def_integral_congruence hY hU
  have hGSymm : (integralCongruence2 Y U)ᵀ = integralCongruence2 Y U := by
    have := hPosDef.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set G := integralCongruence2 Y U with hGEq2
  set c : ℤ := if 0 ≤ G i j then -1 else 1 with hc
  have hCrossTerm : 2 * (c : ℝ) * G i j = -(2 * |G i j|) := by
    rw [hc]
    split_ifs with h
    · rw [abs_of_nonneg h]; push_cast; ring
    · rw [abs_of_neg (not_le.1 h)]; push_cast; ring
  have hcSq : (c : ℝ) ^ 2 = 1 := by
    rw [hc]; split_ifs <;> norm_num
  have hU' : IsUnit (U * transvection i j c).det := by
    rw [det_mul, det_transvection_of_ne _ _ hij, mul_one]
    exact hU
  have hdiag : ∀ k, integralCongruence2 Y (U * transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
    intro k
    rw [integral_congruence_mul3]
    exact transvection_diag_entry hGSymm hij c k
  have hDiagLt : integralCongruence2 Y (U * transvection i j c) j j < G j j := by
    simp only [hdiag, ↓reduceIte, hCrossTerm, hcSq]
    linarith
  have hProdErase : ∏ k ∈ Finset.univ.erase j, integralCongruence2 Y (U * transvection i j c) k k =
      ∏ k ∈ Finset.univ.erase j, G k k :=
    Finset.prod_congr rfl fun k hk ↦ by simp [hdiag, Finset.ne_of_mem_erase hk]
  have hpos : 0 < ∏ k ∈ Finset.univ.erase j, G k k := Finset.prod_pos fun k _ ↦ hPosDef.diag_pos
  have hlt' : ∏ k, integralCongruence2 Y (U * transvection i j c) k k < ∏ k, G k k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun k ↦ G k k) (Finset.mem_univ j), hProdErase]
    exact mul_lt_mul_of_pos_right hDiagLt hpos
  have hmem : U * transvection i j c ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨hU', hlt'.le.trans hUSpec⟩
  exact absurd (hUMin _ hmem) (not_le.2 hlt')


theorem exists_reduced_form_bound : ReducedLowerBoundFromProduct := by
  intro C hC g
  obtain ⟨constC, hA⟩ := hC g
  refine ⟨by unfold reducedLowerConstant; positivity, fun Y hY ↦ ?_⟩
  obtain ⟨U₀, hU₀, hUBound⟩ := hA Y hY
  obtain ⟨U₁, hU₁, hU1Spec, hU1Bound⟩ := exists_size_reduced hY hU₀
  set σ := Tuple.sort (fun i ↦ integralCongruence2 Y U₁ i i)
  have hU : IsUnit (U₁.submatrix id σ).det := by
    rw [det_permute']
    exact IsUnit.mul (by simp) hU₁
  refine ⟨U₁.submatrix id σ, hU, ?_⟩
  have hY' : integralCongruence2 Y (U₁.submatrix id σ) = (integralCongruence2 Y U₁).submatrix σ σ :=
    integral_congruence_permute_columns Y U₁ σ
  change (∀ i j, i ≤ j →
      integralCongruence2 Y (U₁.submatrix id σ) i i ≤ integralCongruence2 Y (U₁.submatrix id σ) j j) ∧
    (∀ i j, i < j →
      2 * |integralCongruence2 Y (U₁.submatrix id σ) i j| ≤ integralCongruence2 Y (U₁.submatrix id σ) i i) ∧
    ∀ m : Fin g → ℝ, 1 / (C g * (g.factorial * g + 1)) *
      ∑ i, integralCongruence2 Y (U₁.submatrix id σ) i i * m i ^ 2 ≤
        m ⬝ᵥ integralCongruence2 Y (U₁.submatrix id σ) *ᵥ m
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun m ↦ ?_⟩
  · rw [hY']
    exact Tuple.monotone_sort (fun i ↦ integralCongruence2 Y U₁ i i) hij
  · rw [hY']
    exact hU1Bound (σ i) (σ j) (σ.injective.ne hij.ne)
  · have hProdLe : ∏ i, integralCongruence2 Y (U₁.submatrix id σ) i i ≤
        C g * (integralCongruence2 Y (U₁.submatrix id σ)).det := by
      rw [det_integral_congruence_of_is_unit Y hU, hY']
      calc ∏ i, (integralCongruence2 Y U₁).submatrix σ σ i i = ∏ i, integralCongruence2 Y U₁ i i :=
            Equiv.prod_comp σ (fun i ↦ integralCongruence2 Y U₁ i i)
        _ ≤ _ := hU1Spec.trans hUBound
    have h := diagonal_sum_le_of_prod_diag_le_det (pos_def_integral_congruence hY hU) constC hProdLe m
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h
      _ = _ := by ring

end ArithmeticCore.AbelianHeights2
