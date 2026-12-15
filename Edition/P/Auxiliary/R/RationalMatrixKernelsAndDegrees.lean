/- Reading edition
Clears denominators in rational matrices, derives image and kernel identities for block
operations and reindexing, and computes degrees of stacked submodules and coordinate
products.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps
public import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace MatrixAndDegreeTheory
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem intMatrixCast_one [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem intMatrixCast_zero : intMatrixCast ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem of_real_int_matrix_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem intMatrixCast_sub (s t : Matrix κ ι ℤ) : intMatrixCast ℚ (s - t) = intMatrixCast ℚ s - intMatrixCast ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem intMatrixCast_smul (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by ext; simp

theorem intMatrixCast_fromCols (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    intMatrixCast ℚ (fromCols t t') = fromCols (intMatrixCast ℚ t) (intMatrixCast ℚ t') := Matrix.fromCols_map _ _ _

theorem intMatrixCast_fromRows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    intMatrixCast ℚ (fromRows t t') = fromRows (intMatrixCast ℚ t) (intMatrixCast ℚ t') := Matrix.fromRows_map _ _ _

theorem intMatrixCast_block_diag (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    intMatrixCast ℚ (fromBlocks t 0 0 t') = fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
  simp [intMatrixCast, Matrix.fromBlocks_map]

theorem intMatrixCast_injective : Function.Injective (intMatrixCast ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem denominatorProduct_pos (t : Matrix κ ι ℚ) : 0 < denominatorProduct t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem intMatrixCast_clearDenominators (t : Matrix κ ι ℚ) : intMatrixCast ℚ (clearDenominators t) = (denominatorProduct t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ denominatorProduct t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (denominatorProduct t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, clearDenominators, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem exists_int_matrix_multiple (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t :=
  ⟨denominatorProduct t, clearDenominators t, by exact_mod_cast (denominatorProduct_pos t).ne', by exact_mod_cast intMatrixCast_clearDenominators t⟩

theorem exists_common_int_matrix_multiple (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t ∧ intMatrixCast ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := exists_int_matrix_multiple t
  obtain ⟨q', u', hq', h'⟩ := exists_int_matrix_multiple t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [intMatrixCast_smul, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [intMatrixCast_smul, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem action_eq_of_le_ker_sub (h : X ≤ comap2 (t - t') ⊥) {x} (hx : x ∈ X.1) : act2 M.W t x = act2 M.W t' x := by
  have := mem_bot2.1 (mem_comap2.1 (h hx))
  rwa [arithmeticAction_sub_apply, sub_eq_zero] at this

theorem map_eq_of_le_ker_sub (h : X ≤ comap2 (t - t') ⊥) : X.map t = X.map t' :=
  ext2 fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [action_eq_of_le_ker_sub h hx]

theorem inf_ker_eq_of_le_ker_sub (h : X ≤ comap2 (t - t') ⊥) : X ⊓ comap2 t ⊥ = X ⊓ comap2 t' ⊥ :=
  ext2 fun _ => and_congr_right fun hx => mem_comap2.trans (action_eq_of_le_ker_sub h hx ▸ mem_comap2.symm)

theorem map_snd_inf_ker_fromCols [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.blockSum X' ⊓ comap2 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ comap2 t' (X.map t) := ext2 fun y => by
  simp only [mem_map2, mem_inf2, mem_prod2, mem_comap2, mem_bot2, arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_one_apply, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change act2 M.W t (-x) + act2 M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem inf_ker_fromCols_inf_ker_snd [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.blockSum X' ⊓ comap2 (fromCols t t') ⊥ ⊓ comap2 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ comap2 t ⊥).blockSum ⊥ := ext2 fun x => by
  simp only [mem_inf2, mem_prod2, mem_comap2, mem_bot2, arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_one_apply, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem blockSum_inf_ker_block_diag (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.blockSum X' ⊓ comap2 (fromBlocks t 0 0 t') ⊥ = (X ⊓ comap2 t ⊥).blockSum (X' ⊓ comap2 t' ⊥) := ext2 fun x => by
  simp only [mem_inf2, mem_prod2, mem_comap2, mem_bot2, arithmeticAction_fromBlocks, arithmeticAction_zero_apply, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : ArithmeticModel} {S : A.M.Sub ι}

theorem int_image_eq_map_of_smul {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : commutant_bound_of_pow_sub u S = S.map t := by rw [commutant_bound_of_pow_sub, h, map_smul_of_isUnit hq.isUnit]

theorem int_kernel_eq_inf_ker_of_smul {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : nsmul_eq_zero_of_mem_kernel u S = S ⊓ comap2 t ⊥ := by rw [nsmul_eq_zero_of_mem_kernel, h, comap_smul_of_isUnit hq.isUnit]

theorem int_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : commutant_bound_of_pow_sub (s * t) S = commutant_bound_of_pow_sub s (commutant_bound_of_pow_sub t S) := by
  rw [commutant_bound_of_pow_sub, of_real_int_matrix_mul, ← SubmoduleModel.Sub.map_map2]

theorem image_kernel_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    commutant_bound_of_pow_sub t (nsmul_eq_zero_of_mem_kernel (s * t) S) = nsmul_eq_zero_of_mem_kernel s (commutant_bound_of_pow_sub t S) := by rw [nsmul_eq_zero_of_mem_kernel, of_real_int_matrix_mul, ← comap_comap2, commutant_bound_of_pow_sub, map_inf_comap]

theorem kernel_kernel_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : nsmul_eq_zero_of_mem_kernel t (nsmul_eq_zero_of_mem_kernel (s * t) S) = nsmul_eq_zero_of_mem_kernel t S := by
  rw [nsmul_eq_zero_of_mem_kernel, nsmul_eq_zero_of_mem_kernel, of_real_int_matrix_mul, ← comap_comap2, inf_assoc, ← comap_inf2, inf_bot_eq]

omit [Fintype κ] in
theorem arithmeticAction_permMatrix (e : ι ≃ κ) (x : ι → A.M.W) : act2 A.M.W (equivMatrix ℚ e) x = fun k => x (e.symm k) :=
  arithmeticAction_of_selection_entries e.symm _ (fun k => by simp [equivMatrix]) (fun k i h => by simp [equivMatrix, ← Equiv.eq_symm_apply, h]) x

theorem mem_reindex {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (perm_matrix e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [arithmeticAction_permMatrix] using hz
  · exact fun h => ⟨_, h, by simp [arithmeticAction_permMatrix]⟩

theorem arithmeticAction_fstProjection (x : ι ⊕ κ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) x = fun i => x (.inl i) :=
  arithmeticAction_of_selection_entries Sum.inl _ (fun k => by simp [projLeft]) (fun k i h => by simp [projLeft, h]) x

omit [Fintype ι] in
theorem arithmeticAction_sndInclusion (x : κ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [arithmeticAction_apply, inclRight]

omit [Fintype ι] [Fintype κ] in
theorem sum_elim_restrict_eq {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem kernel_fst_eq_bot_sum_flat (X : A.M.Sub (ι ⊕ κ)) : nsmul_eq_zero_of_mem_kernel (projLeft ι κ) X = blockSum2 ⊥ (flat X) := ext2 fun x => by
  simp only [mem_inf2, mem_comap2, mem_prod2, mem_bot2, arithmeticAction_fstProjection, arithmeticAction_sndInclusion]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, sum_elim_restrict_eq]

theorem image_inr_eq_bot_sum (X : A.M.Sub κ) : commutant_bound_of_pow_sub (inclRight ι κ) X = blockSum2 ⊥ X := ext2 fun y => by
  simp only [mem_map2, mem_prod2, mem_bot2, arithmeticAction_sndInclusion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, sum_elim_restrict_eq]⟩

theorem map_reindex_submatrix (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (perm_matrix e S).map (t.submatrix f.symm e.symm) = perm_matrix f (S.map t) := by
  refine Subtype.ext ?_
  simp only [val_map, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [arithmeticAction_permMatrix, arithmeticAction_submatrix, Function.comp_def]

theorem inf_ker_reindex_submatrix (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    perm_matrix e S ⊓ comap2 (t.submatrix f.symm e.symm) ⊥ = perm_matrix e (S ⊓ comap2 t ⊥) := ext2 fun x => by
  simp only [mem_inf2, mem_reindex, mem_comap2, mem_bot2, arithmeticAction_submatrix, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => act2 A.M.W t (fun i => x (e i)) k = 0)

theorem dim_perm_matrix (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteRankModel.size2 (perm_matrix e S) = FiniteRankModel.size2 S := by
  have : S ⊓ comap2 (equivMatrix ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := mem_bot2.1 (mem_comap2.1 hx.2)
    rw [arithmeticAction_permMatrix] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [FiniteRankModel.dim_eq_map_add_ker (equivMatrix ℚ e) S, this, FiniteRankModel.dim_bot, add_zero]

variable (d : DegreeTheory A)

theorem deg_eq_of_mem_reindex (e : ι ≃ κ) (hS : A.Generated S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (ext2 fun x => (h x).trans mem_reindex.symm)

theorem deg_eq_zero_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.Generated S := eq_of_isEmpty ⊥ S ▸ generated_bot
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (generated_direct_sum hS hS)
  rw [eq_of_isEmpty (perm_matrix _ _) S, d.blockSum S S hS hS] at h
  linarith

theorem deg_stack (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.Generated (S j)) →
    d.deg (stack S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.Generated (S j)) →
    d.deg (stack S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg_eq_of_mem_reindex d ((Equiv.refl ι).prodCongr e) (generated_finite_product fun j => hS (e j)) fun x => ?_
    rw [mem_pi2, mem_pi2]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (deg_eq_zero_of_isEmpty d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.Generated (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.blockSum _ _ (hS none) (generated_finite_product hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg_eq_of_mem_reindex d e (generated_direct_sum (hS none) (generated_finite_product hS')) fun x => ?_
    rw [mem_pi2, mem_prod2, mem_pi2, Option.forall]
    rfl

theorem deg_sigmaTensor {U : ι → A.M.Sub Unit} (h : ∀ j, A.Generated (U j)) : d.deg (LocalModels.sigmaTensor U) = ∑ j, d.deg (U j) := by
  rw [← deg_stack d ι U h]
  refine deg_eq_of_mem_reindex d (Equiv.uniqueProd ι Unit) (generated_finite_product h) fun x => ?_
  rw [LocalModels.mem_sigmaTensor_iff, mem_pi2]
  rfl

theorem deg_bot : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ generated_bot) (by
    simpa [FiniteRankModel.dim_bot] using d.step ⊥ A.bot_mem_basicSubs)
  have e : (⊥ : A.M.Sub ι) = LocalModels.sigmaTensor fun _ => ⊥ := ext2 fun x => by
    simp only [LocalModels.mem_sigmaTensor_iff, mem_bot2, funext_iff, forall_const, Pi.zero_apply]
  rw [e, deg_sigmaTensor d fun _ => generated_bot, unit, Finset.sum_const_zero]

theorem deg_top : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ generated_top) (by
    simpa [FiniteRankModel.dim_top, A.mass] using d.step ⊤ A.top_mem_basicSubs)
  have e : (⊤ : A.M.Sub ι) = LocalModels.sigmaTensor fun _ => ⊤ := ext2 fun x => by
    simp only [LocalModels.mem_sigmaTensor_iff, mem_top2, implies_true]
  rw [e, deg_sigmaTensor d fun _ => generated_top, unit, Finset.sum_const_zero]

end MatrixAndDegreeTheory
end AuxiliaryTheory
