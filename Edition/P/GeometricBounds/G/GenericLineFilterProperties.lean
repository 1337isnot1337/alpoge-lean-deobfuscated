/- Reading edition
Shows generic lines frequently meet any nonempty open set, deduces the line filter is
nontrivial, and proves generic lines have normalized last coordinates zero and one.
-/

import P.GeometricBounds.A.AffineGraphSlicesOfFiniteCovers

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace LineRestriction

theorem frequently_line_meets_open (n : ℕ) (O : Set (ComplexVec (n + 1))) (hO : IsOpen O) (hNonzero : O.Nonempty) :
    ∃ᶠ L in genericFlagFilter n, ∃ s : ℂ, L.1 + s • L.2 ∈ O := by
  induction n with
  | zero =>
    obtain ⟨ξ, hξ⟩ := hNonzero
    refine frequently_pure.2 ⟨ξ 0, ?_⟩
    convert hξ using 1
    funext j
    simp [Fin.fin_one_eq_zero j]
  | succ n ih =>
    obtain ⟨ξ, hξ⟩ := hNonzero
    have hA : IsOpen {a : ComplexVec (n + 2) | affineGraph2 a (Fin.tail ξ) ∈ O} :=
      hO.preimage (differentiable_affine_graph_parameter _).continuous
    have hpos : volume {a : ComplexVec (n + 2) | affineGraph2 a (Fin.tail ξ) ∈ O} ≠ 0 :=
      (hA.measure_pos _ ⟨Pi.single 0 (ξ 0), by rwa [mem_ofPred_eq, affine_graph_single_tail]⟩).ne'
    intro h
    simp only [genericFlagFilter, eventually_bind, eventually_map] at h
    obtain ⟨a, ha, h⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually h).exists
    refine ih (affineGraph2 a ⁻¹' O) (hO.preimage (differentiable_affine_graph a).continuous) ⟨_, ha⟩ (h.mono ?_)
    rintro L hL ⟨s, hs⟩
    rw [mem_preimage, affine_graph_add_smul] at hs
    exact hL ⟨s, hs⟩

theorem lineFilter_neBot (n : ℕ) : (genericFlagFilter n).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((frequently_line_meets_open n univ isOpen_univ univ_nonempty).mono fun _ _ => trivial)

theorem eventually_last_coords_normalized (n : ℕ) : ∀ᶠ L in genericFlagFilter n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1 := by
  induction n with
  | zero => exact eventually_pure.2 ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [genericFlagFilter, eventually_bind, eventually_map]
    refine Eventually.of_forall fun a => ih.mono fun L hL => ?_
    simpa only [← Fin.succ_last, Fin.cons_succ] using hL

end LineRestriction

end ArithmeticCore.MilnorWood2.ChartCover2
