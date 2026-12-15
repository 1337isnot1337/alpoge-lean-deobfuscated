/- Reading edition
Shows that cutouts respect integer matrix images by inclusion, with equality for matrices
admitting a left inverse, and commute with intersection with kernels.
-/

module
public import P.ZeroEstimates.S.SlopeEstimateDataAndMatrices

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

variable {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem intMatrixCast_mul4 (R : Type) [CommRing R] {μ κ' ι' : Type} [Fintype κ'] (s : Matrix μ κ' ℤ)
    (t : Matrix κ' ι' ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t := by
  ext i j
  simp [intMatrixCast, Matrix.mul_apply]

theorem intMatrixCast_one7 (R : Type) [CommRing R] {ι' : Type} [DecidableEq ι'] :
    intMatrixCast R (1 : Matrix ι' ι' ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [intMatrixCast, Matrix.one_apply, hij]

theorem map_pow_le_pow2 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ' ι' ℤ) (U : T.Sub Unit) :
    (U.pow ι').map t ≤ U.pow κ' := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.mp hy
  rw [SubmoduleModel.Sub.mem_step_iff_fixed] at hx ⊢
  intro k
  have hmem := Submodule.sum_mem U.1 (t := (Finset.univ : Finset ι'))
    (fun i _ => Submodule.smul_mem U.1 (t k i) (hx i))
  convert hmem using 1
  funext u
  simp [arithmeticAction_apply, Finset.sum_apply]

theorem map_cutout_le (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (cut2 b n E S).map t ≤ cut2 b n E (S.map (intMatrixCast 𝔽 t)) := by
  have hB := (b.pure S).1.1
  have hB' := (b.pure (S.map (intMatrixCast 𝔽 t))).1.1
  refine (le_inf (SubmoduleModel.Sub.map_mono2 t inf_le_left) (SubmoduleModel.Sub.map_mono2 t inf_le_right)).trans
    (inf_le_inf (map_pow_le_pow2 t n) ?_)
  rw [← Closed2.shift_map (-E) t hB, Closed2.shift_le_shift_iff (-E) (T.mapMem t _ hB) hB']
  exact b.map t S

theorem map_cutout_eq_of_left_inverse [DecidableEq ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (S : M.Sub ι) :
    (cut2 b n E S).map t = cut2 b n E (S.map (intMatrixCast 𝔽 t)) := by
  classical
  have hst : intMatrixCast 𝔽 s * intMatrixCast 𝔽 t = 1 := by rw [← intMatrixCast_mul4, h, intMatrixCast_one7]
  have hMapMapEq : (S.map (intMatrixCast 𝔽 t)).map (intMatrixCast 𝔽 s) = S := by
    rw [SubmoduleModel.Sub.map_map2, hst, SubmoduleModel.Sub.map_one2]
  have hz : (1 - t * s) * t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have hMapLeComapBot : S.map (intMatrixCast 𝔽 t) ≤ (⊥ : M.Sub κ).comap2 (intMatrixCast 𝔽 (1 - t * s)) := by
    rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.map_map2, ← intMatrixCast_mul4, hz]
    simp [intMatrixCast]
  have hLiftLeComapBot : b.placeImage (S.map (intMatrixCast 𝔽 t)) ≤ (⊥ : T.Sub κ).comap2 (1 - t * s) := by
    have e := b.comap (1 - t * s) (S.map (intMatrixCast 𝔽 t)) (⊥ : M.Sub κ)
    rw [inf_eq_left.mpr hMapLeComapBot, b.bot] at e
    rw [e]
    exact inf_le_right
  have hB' := (b.pure (S.map (intMatrixCast 𝔽 t))).1.1
  have hShiftLiftLeComapBot : T.scale2 (-E) (b.placeImage (S.map (intMatrixCast 𝔽 t))) ≤ (⊥ : T.Sub κ).comap2 (1 - t * s) := by
    have e := Closed2.shift_inf_comap (-E) (1 - t * s) hB' (T.bot_mem' κ)
    rw [inf_eq_left.mpr hLiftLeComapBot, Closed2.shift_bot] at e
    rw [e]
    exact inf_le_right
  apply le_antisymm (map_cutout_le b hE hn t S)
  have hY : cut2 b n E (S.map (intMatrixCast 𝔽 t)) ≤ (⊤ : T.Sub ι).map t := by
    rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro y hy
    let _ : Module ℤ T.W := T.mod
    have h0 := SubmoduleModel.Sub.le_iff_pointwise.mp (inf_le_right.trans hShiftLiftLeComapBot) hy
    rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, arithmeticAction_sub_apply, arithmeticAction_one_apply, arithmeticAction_mul_apply,
      sub_eq_zero] at h0
    exact SubmoduleModel.Sub.mem_map2.mpr ⟨_, by simp, h0.symm⟩
  calc cut2 b n E (S.map (intMatrixCast 𝔽 t))
      = ((cut2 b n E (S.map (intMatrixCast 𝔽 t))).comap2 t).map t := by
        rw [SubmoduleModel.Sub.map_comap_eq2, inf_eq_right.mpr hY]
    _ ≤ (cut2 b n E S).map t := by
        apply SubmoduleModel.Sub.map_mono2 t
        calc (cut2 b n E (S.map (intMatrixCast 𝔽 t))).comap2 t
            = (((cut2 b n E (S.map (intMatrixCast 𝔽 t))).comap2 t).map t).map s := by
              rw [SubmoduleModel.Sub.map_map2, h, SubmoduleModel.Sub.map_one2]
          _ ≤ (cut2 b n E (S.map (intMatrixCast 𝔽 t))).map s :=
              SubmoduleModel.Sub.map_mono2 s (SubmoduleModel.Sub.map_le_iff_le_comap2.mpr le_rfl)
          _ ≤ cut2 b n E ((S.map (intMatrixCast 𝔽 t)).map (intMatrixCast 𝔽 s)) := map_cutout_le b hE hn s _
          _ = cut2 b n E S := by rw [hMapMapEq]

theorem cutout_inf_kernel_eq (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    cut2 b n E S ⊓ (⊥ : T.Sub κ).comap2 t = cut2 b n E (S ⊓ (⊥ : M.Sub κ).comap2 (intMatrixCast 𝔽 t)) := by
  have hB := (b.pure S).1.1
  unfold cut2
  rw [b.comap, b.bot, Closed2.shift_inf_comap (-E) t hB (T.bot_mem' κ), Closed2.shift_bot, inf_assoc]

end ZeroEstimates.Field.SlopeEstimates
