/- Reading edition
Shows that reindexing an invertible rational matrix over a characteristic-zero field
preserves invertibility and transports selected row products through the index bijection.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
open Matrix

private theorem det_reindex_rat_cast_ne_zero {F : Type} [Field F] [CharZero F] {m n : ℕ} (g : Fin m ≃ Fin n)
    (e₀ : Matrix (Fin m) (Fin m) ℚ) (h : e₀.det ≠ 0) :
    (Matrix.reindex g g (e₀.map (Rat.cast : ℚ → F))).det ≠ 0 := by
  rw [det_reindex_self]
  change ((Rat.castHom F).mapMatrix e₀).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero (Rat.castHom F)).mpr h

private theorem reindex_submatrix_mul_eq {F : Type} [Field F] {m n : ℕ} {ι : Type} (g : Fin m ≃ Fin n)
    (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ) {s : ℕ} (I : Fin s → Fin n) :
    (Matrix.reindex g g (e₀.map (Rat.cast : ℚ → F))).submatrix I id * Z =
      (e₀.submatrix (g.symm ∘ I) id).map Rat.cast * Z.submatrix g id := by
  ext a l
  simp only [mul_apply, submatrix_apply, reindex_apply, map_apply, id_eq]
  calc _ = ∑ k, (e₀ (g.symm (I a)) k : F) * Z (g k) l :=
        (Equiv.sum_comp g (fun j => (e₀ (g.symm (I a)) (g.symm j) : F) * Z j l)).symm.trans (by simp)
    _ = _ := rfl

theorem reindex3 : BijectiveRowSelectionTransfer := by
  intro F _ _ m n ι g Z e₀ hg he₀
  let g' : Fin m ≃ Fin n := Equiv.ofBijective g hg
  refine ⟨Matrix.reindex g' g' (e₀.map Rat.cast), det_reindex_rat_cast_ne_zero g' e₀ he₀, fun s I => ?_⟩
  exact ⟨g'.symm ∘ I, reindex_submatrix_mul_eq g' Z e₀ I⟩

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
