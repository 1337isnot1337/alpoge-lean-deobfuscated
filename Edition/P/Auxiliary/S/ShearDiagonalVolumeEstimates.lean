/- Reading edition
Uses shear and diagonal block matrices on direct sums of generated subspaces to compare
rational volumes under column operations and scalings, giving explicit logarithmic error
terms in the bounds.
-/

module

public import P.Auxiliary.R.RationalVolumeBlockMatrixBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace DegreeEstimates2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev shearMatrix {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev diagonal2 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

private theorem shearMatrix_mul_neg_eq_one [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    shearMatrix g * shearMatrix (-g) = 1 := by
  simp [shearMatrix, fromBlocks_multiply, ← fromBlocks_one]

private theorem diagonal_mul_inv_eq_one [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    diagonal2 ι ι' x * diagonal2 ι ι' x⁻¹ = 1 := by
  simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx, ← fromBlocks_one]

private theorem fromCols_mul_diagonal [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (x : ℚ) : fromCols t t' * diagonal2 ι ι' x = fromCols t (x • t') := by
  simp [fromCols_mul_fromBlocks]

private theorem blockSum_map_diagonal_eq [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    (blockSum2 S S').map (diagonal2 ι ι' x) = blockSum2 S S' := by
  rw [SubmoduleModel.Sub.map_blockSum_fromBlocks, map_smul_of_isUnit hx.isUnit, SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2]

theorem map_shear_blockSum_inf_comap [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥) :
    (blockSum2 (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) S').map (shearMatrix (-g)) =
      blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥ := by
  have hg : ∀ v ∈ S'.1, act2 A.M.W g v ∈ S.1 := fun v hWitness => h₁ ⟨v, hWitness, rfl⟩
  have ht : ∀ v ∈ S'.1, act2 A.M.W t' v = act2 A.M.W t (act2 A.M.W g v) := fun v hWitness => by
    have := mem_bot2.1 (mem_comap2.1 (h₂ hWitness))
    rwa [arithmeticAction_sub_apply, arithmeticAction_mul_apply, sub_eq_zero] at this
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (by simpa using shearMatrix_mul_neg_eq_one (-g)) (shearMatrix_mul_neg_eq_one g)]
  refine ext2 fun z => ?_
  simp only [mem_comap2, mem_inf2, mem_prod2, mem_bot2, arithmeticAction_fromBlocks, arithmeticAction_fromCols, arithmeticAction_one_apply,
    arithmeticAction_zero_apply, zero_add, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hu, hu0⟩, hWitness⟩
    have h := S.1.sub_mem hu (hg _ hWitness)
    rw [add_sub_cancel_right] at h
    exact ⟨⟨h, hWitness⟩, by rwa [ht _ hWitness, ← map_add]⟩
  · rintro ⟨⟨hu, hWitness⟩, h0⟩
    exact ⟨⟨S.1.add_mem hu (hg _ hWitness), by rwa [map_add, ← ht _ hWitness]⟩, hWitness⟩

theorem degree_le_of_unit_shear (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (hg : entriesBoundedBy g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalVolume S' t' ≤ d.rationalVolume S t + 2 * sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := generated_inf_kernel hS t
  have hSumGenerated := generated_direct_sum hK hS'
  have hp : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * shearMatrix (-g) = fromCols 0 1 := by
    simp [shearMatrix, fromCols_mul_fromBlocks]
  have hfix := rationalVolume_mul_of_fixed_kernel d hSumGenerated (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ))
    (g := shearMatrix (-g)) (by
      rw [hp]
      intro z hz
      rw [mem_inf2, mem_comap2, mem_bot2, arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add, arithmeticAction_one_apply] at hz
      rw [mem_comap2, mem_bot2, arithmeticAction_sub_apply, arithmeticAction_one_apply, arithmeticAction_fromBlocks, hz.2]
      have h0 : ∀ k, z (.inr k) = 0 := fun k => congrFun hz.2 k
      funext k
      cases k <;> simp [h0])
  rw [hp, map_shear_blockSum_inf_comap h₁ h₂, rationalVolume_directSum_snd d hK hS'] at hfix
  have hVolumeBound := rationalVolume_le_sizeLogCost d hSumGenerated (shearMatrix_mul_neg_eq_one g)
    (entriesBoundedBy_fromBlocks entriesBoundedBy_one (fun k i => by simpa using hg k i) entriesBoundedBy_zero entriesBoundedBy_one)
  have hAdapted5 := d.rationalVolume_fromCols_of_map_le hS hS' t t' h₃.le
  have hColsEstimate := rationalVolume_fromCols_of_map_le2 d hS hS' t t' h₃.ge
  have hfst := height_fst_le d (generated_inf_kernel (generated_direct_sum hS hS') (fromCols t t'))
  rw [Fintype.card_sum] at hVolumeBound
  linarith

theorem degree_le_of_bounded_shear (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} {N : ℝ} (hN : 0 < N) (hg : entriesBoundedBy g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalVolume S' t' ≤ d.rationalVolume S t + FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log N +
      3 * sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx0, hXBound, hgx⟩ := exists_rat_entry_bound hN hg
  have hxR : (0 : ℝ) < x := Rat.cast_pos.2 hx0
  have hg₁ : entriesBoundedBy (x⁻¹ • g) 1 := entries_bounded_by_mono (entriesBoundedBy_smul hgx x⁻¹) (le_of_eq (by
    rw [Rat.cast_inv, abs_inv, abs_of_pos hxR, inv_mul_cancel₀ hxR.ne']))
  have key := degree_le_of_unit_shear d hS hS' (t := x • t) hg₁
    (by rwa [map_smul_of_isUnit (inv_ne_zero hx0.ne').isUnit])
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul])
    (by rwa [map_smul_of_isUnit hx0.ne'.isUnit])
  rw [d.rationalVolume_smul hS t hx0.ne', abs_of_pos hxR] at key
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hxR hXBound) (FiniteRankModel.dim_nonneg (M := A.M) (S.map t))
  linarith [sizeLogCost_nonneg (Fintype.card ι + Fintype.card ι')]

theorem degree_blockSum_ge (hS : A.Generated S) (hS' : A.Generated S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ}
    (t₃ : Matrix κ ι' ℚ) (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rationalVolume S t₁ + d.rationalVolume S' t₂ - sizeLogCost (Fintype.card ι + Fintype.card ι') ≤
      d.rationalVolume (blockSum2 S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK₂ := generated_inf_kernel hS' t₂
  have hSK := generated_direct_sum hS hK₂
  have hKernelEq : blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ =
      blockSum2 S (S' ⊓ SubmoduleModel.Sub.comap2 t₂ ⊥) := ext2 fun x => by
    simp only [mem_inf2, mem_comap2, mem_prod2, arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add, and_assoc]
  have hBlockMapEqTop : (blockSum2 S S').map (fromBlocks t₁ t₃ 0 t₂) = blockSum2 (⊤ : A.M.Sub κ) (⊤ : A.M.Sub κ') := by
    refine ext2 fun y => ⟨fun _ => ⟨mem_top2 _, mem_top2 _⟩, fun _ => ?_⟩
    obtain ⟨b, hb, hMapBEq⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := by rw [h₂]; exact mem_top2 _
    obtain ⟨a, ha, hMapAEq⟩ : (fun k => y (.inl k)) - act2 A.M.W t₃ b ∈ (S.map t₁).1 := by
      rw [h₁]; exact mem_top2 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext k
    cases k <;> simp [arithmeticAction_fromBlocks, arithmeticAction_zero_apply, hMapAEq, hMapBEq]
  have hmul := d.rationalVolume_mul_add_kernel (generated_direct_sum hS hS') (fromCols (0 : Matrix κ' κ ℚ) (1 : Matrix κ' κ' ℚ))
    (fromBlocks t₁ t₃ 0 t₂)
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add] at hmul
  rw [rationalVolume_fromCols_zero_left d hS hS', hKernelEq, hBlockMapEqTop, rationalVolume_directSum_snd d generated_top generated_top] at hmul
  have hcong : d.rationalVolume (blockSum2 S (S' ⊓ SubmoduleModel.Sub.comap2 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.rationalVolume (blockSum2 S (S' ⊓ SubmoduleModel.Sub.comap2 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [d.rationalVolume_congr_on hSK (t' := fromRows (fromCols t₁ t₃) (0 : Matrix κ' (ι ⊕ ι') ℚ)),
      rationalVolume_fromRows_zero_bottom d hSK]
    intro z hz
    rw [mem_prod2, mem_inf2, mem_comap2, mem_bot2] at hz
    rw [mem_comap2, mem_bot2, arithmeticAction_sub_apply, arithmeticAction_fromBlocks, arithmeticAction_fromRows, arithmeticAction_fromCols]
    funext k
    cases k <;> simp [arithmeticAction_zero_apply, hz.2.2]
  have hAdapted5 := d.rationalVolume_fromCols_of_map_le hS hK₂ t₁ t₃ (by rw [h₁]; exact le_top)
  have hsnd := rationalVolume_rightProjection_le d (generated_inf_kernel hSK (fromCols t₁ t₃))
  linarith

theorem map_scale_blockSum_inf_comap [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t (x • t')) ⊥).map (diagonal2 ι ι' x) =
      blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥ := by
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (diagonal_mul_inv_eq_one hx) (by simpa using diagonal_mul_inv_eq_one (inv_ne_zero hx))]
  refine ext2 fun z => ?_
  simp only [mem_comap2, mem_inf2, mem_prod2, mem_bot2, arithmeticAction_fromBlocks, arithmeticAction_fromCols, arithmeticAction_one_apply,
    arithmeticAction_zero_apply, arithmeticAction_smul_apply, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, map_smul, smul_smul,
    inv_mul_cancel₀ hx, one_smul, Submodule.smul_mem_iff _ (inv_ne_zero hx)]

theorem invFourRadius (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rationalVolume (blockSum2 S S') (fromCols t (x • t')) ≤ d.rationalVolume (blockSum2 S S') (fromCols t t') +
      FiniteRankModel.size2 S' * Real.log |(x : ℝ)| + sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hX := generated_direct_sum hS hS'
  have hinv : entriesBoundedBy (diagonal2 ι ι' x⁻¹) 1 := entriesBoundedBy_fromBlocks entriesBoundedBy_one entriesBoundedBy_zero entriesBoundedBy_zero
    (entries_bounded_by_mono (entriesBoundedBy_smul entriesBoundedBy_one x⁻¹) (by
      rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)))
  have hK := generated_inf_kernel hX (fromCols t (x • t'))
  have e := d.rationalVolume_mul_add_kernel hK (diagonal2 ι ι' x⁻¹) (diagonal2 ι ι' x)
  rw [(by simpa using diagonal_mul_inv_eq_one (inv_ne_zero hx0) : diagonal2 ι ι' x⁻¹ * diagonal2 ι ι' x = 1),
    d.rationalVolume_one hK, SubmoduleModel.Sub.comap_one, inf_bot_eq, d.rationalVolume_eq_zero_of_map_bot generated_bot (SubmoduleModel.Sub.map_bot2 _)] at e
  have hVolumeBound2 := rationalVolume_le_sizeLogCost d (generated_map (diagonal2 ι ι' x) hK) (diagonal_mul_inv_eq_one hx0) hinv
  have hmul := d.rationalVolume_mul_add_kernel hX (fromCols t t') (diagonal2 ι ι' x)
  rw [fromCols_mul_diagonal, blockSum_map_diagonal_eq hx0, diagonal2, d.rationalVolume_blockDiagonal hS hS', d.rationalVolume_one hS,
    d.rationalVolume_smul hS' _ hx0, d.rationalVolume_one hS',
    SubmoduleModel.Sub.map_one2, zero_add, zero_add] at hmul
  rw [Fintype.card_sum] at hVolumeBound2
  linarith

theorem degree_scaleMatrix_eq [DecidableEq ι] [DecidableEq ι'] (hS : A.Generated S) (hS' : A.Generated S') {x : ℚ}
    (hx : x ≠ 0) :
    d.rationalVolume (blockSum2 S S') (diagonal2 ι ι' x) =
      FiniteRankModel.size2 S' * Real.log |(x : ℝ)| := by
  rw [diagonal2, d.rationalVolume_blockDiagonal hS hS', d.rationalVolume_one hS, d.rationalVolume_smul hS' _ hx, d.rationalVolume_one hS', SubmoduleModel.Sub.map_one2,
    zero_add, zero_add]

theorem degree_scaleCols_add_eq [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    d.rationalVolume (blockSum2 S S') (fromCols t (x • t')) +
        d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rationalVolume (blockSum2 S S') (fromCols t t') +
        d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FiniteRankModel.size2 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hX := generated_direct_sum hS hS'
  have h1 := d.rationalVolume_mul_add_kernel hX (fromCols t t') (diagonal2 ι ι' x)
  rw [fromCols_mul_diagonal, blockSum_map_diagonal_eq hx, degree_scaleMatrix_eq d hS hS' hx] at h1
  have hKernelEq : blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t (x • t')) ⊥ ⊓
      SubmoduleModel.Sub.comap2 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ =
        blockSum2 (⊥ : A.M.Sub ι) (S' ⊓ SubmoduleModel.Sub.comap2 t' ⊥) := by
    refine ext2 fun z => ?_
    simp only [mem_inf2, mem_comap2, mem_prod2, mem_bot2, arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, arithmeticAction_smul_apply,
      add_zero]
    constructor
    · rintro ⟨⟨⟨-, hWitness⟩, h0⟩, hu⟩
      simp_all
    · rintro ⟨hu, hWitness, h0⟩
      simp_all
  have h2 := d.rationalVolume_mul_add_kernel (generated_inf_kernel hX (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (diagonal2 ι ι' x)
  rw [fromCols_mul_diagonal, smul_zero, hKernelEq, map_scale_blockSum_inf_comap t t' hx,
    degree_scaleMatrix_eq d generated_bot (generated_inf_kernel hS' t') hx] at h2
  linear_combination h1 + h2 + Real.log |(x : ℝ)| * FiniteRankModel.dim_eq_map_add_ker (M := A.M) t' S'
end DegreeEstimates2
end AuxiliaryTheory
