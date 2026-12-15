/- Reading edition
Proves each archimedean absolute value of a matrix-vector product coordinate is at most
the archimedean size, and that this size is positive for nonzero vectors under injective
matrices.
-/

import P.Arithmetic.S.SuccessiveMinimaOverNumberFields

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

namespace archimedeanSizePropertiesStatement

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem infinite_place_le_archimedean_size (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ archimedeanSize V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem archimedean_size_pos (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < archimedeanSize V a := by
  have extended_coordinate_height_bounds : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp extended_coordinate_height_bounds
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (infinite_place_le_archimedean_size V a w l)

end archimedeanSizePropertiesStatement

theorem archimedean_size_properties : archimedeanSizePropertiesStatement := fun _ _ _ _ _ _ _ V a =>
  ⟨archimedeanSizePropertiesStatement.infinite_place_le_archimedean_size V a, archimedeanSizePropertiesStatement.archimedean_size_pos V a⟩

end ArithmeticCore.FixedDegree2
