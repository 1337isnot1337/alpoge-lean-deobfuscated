/- Reading edition
Proves existence of a unimodular basis minimizing the diagonal product, bounds its
off-diagonal entries, and establishes invariance of the product under column permutations.
-/

module

public import P.AdditionalResults.P.PositiveDefiniteCongruenceEstimates

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PolynomialHeightBounds.levelReduction2

open Matrix

theorem exists_minimal_reduction {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ UniformConstantsImplication : Matrix (Fin g) (Fin g) ℤ, IsUnit UniformConstantsImplication.det ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → diagProduct UniformConstantsImplication Y ≤ diagProduct U Y := by
  obtain ⟨l, hl, hLSpec⟩ := exists_pos_quadForm_lower_bound hY
  set m0 := min l 1 with hm0
  have hMinPos : 0 < m0 := lt_min hl one_pos
  have hMinLeOne2 : m0 ≤ 1 := min_le_right _ _
  have hDiagLower5 : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ i, m0 ≤ congr U Y i i := by
    intro U hU i
    rw [congr_apply_eq_dotProduct]
    have h1 := one_le_column_normSq hU i
    have h2 := hLSpec (realColumn U i)
    have h3 : m0 ≤ l := min_le_left _ _
    nlinarith
  set L := m0 ^ g with hL
  have hLPos : 0 < L := pow_pos hMinPos g
  have key : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ j, congr U Y j j * L ≤ diagProduct U Y := by
    intro U hU j
    rw [diagProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_le_mul_of_nonneg_left _ (congr_diag_pos hY hU j).le
    calc L = m0 ^ g := rfl
      _ ≤ m0 ^ (Finset.univ.erase j).card := by
        apply pow_le_pow_of_le_one hMinPos.le hMinLeOne2
        calc (Finset.univ.erase j).card ≤ Finset.univ.card := Finset.card_erase_le
          _ = g := by simp
      _ = ∏ _i ∈ Finset.univ.erase j, m0 := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.univ.erase j, congr U Y i i :=
        Finset.prod_le_prod₀ (fun _ _ => hMinPos.le) (fun i _ => hDiagLower5 U hU i)
  set K : ℤ := ⌈diagProduct 1 Y / L / l⌉ with hK
  have bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → diagProduct U Y ≤ diagProduct 1 Y →
      ∀ k j, U k j ∈ Set.Icc (-K) K := by
    intro U hU hP k j
    have h1 : congr U Y j j ≤ diagProduct 1 Y / L := by
      rw [le_div_iff₀ hLPos]; exact (key U hU j).trans hP
    have h2 : realColumn U j ⬝ᵥ realColumn U j ≤ diagProduct 1 Y / L / l := by
      rw [le_div_iff₀ hl]
      have := hLSpec (realColumn U j)
      rw [congr_apply_eq_dotProduct] at h1
      linarith
    have h3 : |(U k j : ℝ)| ≤ (K : ℝ) := by
      have a := abs_le_sq2 (U k j)
      have b := coord_sq_le_normSq2 U j k
      have c := Int.le_ceil (diagProduct 1 Y / L / l)
      simp only [realColumn] at b
      linarith
    have h4 : |U k j| ≤ K := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    exact abs_le.mp h4
  let S : Set (Matrix (Fin g) (Fin g) ℤ) := {U | IsUnit U.det ∧ diagProduct U Y ≤ diagProduct 1 Y}
  have hfin : S.Finite := by
    have hBoxFinite : (Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Set.Icc (-K) K).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine hBoxFinite.subset ?_
    intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro k j
    exact bound U hU.1 hU.2 k j
  have hOneMem : (1 : Matrix (Fin g) (Fin g) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨UniformConstantsImplication, hUMem, hMin2⟩ := Set.exists_min_image S (fun U => diagProduct U Y) hfin ⟨1, hOneMem⟩
  refine ⟨UniformConstantsImplication, hUMem.1, fun U hU => ?_⟩
  by_cases h : diagProduct U Y ≤ diagProduct 1 Y
  · exact hMin2 U ⟨hU, h⟩
  · exact (hMin2 1 hOneMem).trans (le_of_not_ge h)

theorem twice_abs_offdiag_le_diag_of_min {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (hMin2 : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → diagProduct U Y ≤ diagProduct V Y)
    (i j : Fin g) (hij : i ≠ j) : 2 * |congr U Y i j| ≤ congr U Y i i := by
  have step : ∀ s : ℤ, s ^ 2 = 1 → 0 ≤ 2 * (s : ℝ) * congr U Y i j + congr U Y i i := by
    intro s hs
    have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
    set V := updateCol U j (fun k => U k j + s • U k i) with hCol2
    have hV : IsUnit V.det := by
      rw [hCol2, det_updateCol_add_smul_self U hij.symm s]; exact hU
    have hOtherCols : ∀ k, k ≠ j → realColumn V k = realColumn U k := by
      intro k hk; ext m; simp [hCol2, realColumn, updateCol_apply, hk]
    have hColAdd : realColumn V j = realColumn U j + (s : ℝ) • realColumn U i := by
      ext m; simp [hCol2, realColumn, updateCol_apply]
    have hdiag : ∀ k, k ≠ j → congr V Y k k = congr U Y k k := by
      intro k hk; rw [congr_apply_eq_dotProduct, congr_apply_eq_dotProduct, hOtherCols k hk]
    have hDiagExpand : congr V Y j j =
        congr U Y j j + 2 * (s : ℝ) * congr U Y i j + (s : ℝ) ^ 2 * congr U Y i i := by
      rw [congr_apply_eq_dotProduct, congr_apply_eq_dotProduct, congr_apply_eq_dotProduct, congr_apply_eq_dotProduct, hColAdd]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [bilinear_symm_of_hermitian hY.1 (realColumn U j) (realColumn U i)]
      ring
    have hP := hMin2 V hV
    rw [diagProduct, diagProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hP
    have hProdErase : ∏ k ∈ Finset.univ.erase j, congr V Y k k = ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_congr rfl fun k hk => hdiag k (Finset.ne_of_mem_erase hk)
    rw [hProdErase] at hP
    have hpos : 0 < ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_pos fun k _ => congr_diag_pos hY hU k
    have h1 := le_of_mul_le_mul_right hP hpos
    rw [hDiagExpand, hs'] at h1
    linarith
  have a := step 1 (by norm_num)
  have b := step (-1) (by norm_num)
  push_cast at a b
  rcases abs_cases (congr U Y i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem congr_permute_columns {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) (i j : Fin g) :
    congr (U.submatrix id σ) Y i j = congr U Y (σ i) (σ j) := by
  rw [congr_apply_eq_dotProduct, congr_apply_eq_dotProduct]
  rfl

theorem isUnit_det_permute_columns {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (σ : Equiv.Perm (Fin g)) : IsUnit (U.submatrix id σ).det := by
  rw [det_permute']
  exact (Units.isUnit _).map (Int.castRingHom ℤ) |>.mul hU

theorem diagonal_product_permute_columns {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) : diagProduct (U.submatrix id σ) Y = diagProduct U Y := by
  simp only [diagProduct, congr_permute_columns]
  exact Equiv.prod_comp σ (fun i => congr U Y i i)

end PolynomialHeightBounds.levelReduction2
