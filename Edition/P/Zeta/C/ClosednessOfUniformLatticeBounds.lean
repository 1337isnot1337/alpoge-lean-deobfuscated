/- Reading edition
Shows that the limit of a convergent sequence of measured lattice points retains any
common bound on their underlying lattices.
-/

module

public import P.Zeta.R.RebasedAndComposedFrobeniusLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.LatticeBoundLimits

open AuxiliaryTheory

theorem bounded_of_tendsto {T : Closed2} {x : ℕ → T.toMeasuredLattice.X} {x₀ : T.toMeasuredLattice.X}
    (hx : Tendsto x atTop (𝓝 x₀)) {φ : ℝ} (hb : ∀ k, T.Bounded2 (x k).pt.1 φ) :
    T.Bounded2 x₀.pt.1 φ := by
  have hd : Tendsto (fun k => ENNReal.ofReal (dist (x k) x₀)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hx)
  have hrel : ∀ k, T.rel (x k).pt.1 x₀.pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) ∧
      T.rel x₀.pt.1 (x k).pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) := fun k =>
    ⟨(ENNReal.le_ofReal_iff_toReal_le (MeasuredLattice.rel_ne_top (x k).pt x₀.pt) dist_nonneg).mpr
        (Closed2.rel_le_dist (x k) x₀),
      (ENNReal.le_ofReal_iff_toReal_le (MeasuredLattice.rel_ne_top x₀.pt (x k).pt) dist_nonneg).mpr
        (by rw [dist_comm]; exact Closed2.rel_le_dist x₀ (x k))⟩
  constructor
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel (T.scale2 φ T.o) x₀.pt.1
        ≤ T.rel (T.scale2 φ T.o) (x k).pt.1 + T.rel (x k).pt.1 x₀.pt.1 :=
          MeasuredSystem.rel_triangle _ _ _ _
      _ = T.rel (x k).pt.1 x₀.pt.1 := by rw [T.rel_eq_zero_of_le (hb k).1, zero_add]
      _ ≤ _ := (hrel k).1
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel x₀.pt.1 (T.scale2 (-φ) T.o)
        ≤ T.rel x₀.pt.1 (x k).pt.1 + T.rel (x k).pt.1 (T.scale2 (-φ) T.o) :=
          MeasuredSystem.rel_triangle _ _ _ _
      _ = T.rel x₀.pt.1 (x k).pt.1 := by rw [T.rel_eq_zero_of_le (hb k).2, add_zero]
      _ ≤ _ := (hrel k).2

end ZetaTheory.ScalarExtensionEquiv.LatticeBoundLimits
