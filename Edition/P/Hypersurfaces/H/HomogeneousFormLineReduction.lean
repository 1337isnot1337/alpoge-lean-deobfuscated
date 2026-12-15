/- Reading edition
Uses coefficient estimates and the smoothness criterion to study the affine line joining
two homogeneous forms of the same positive degree.
-/

import P.Hypersurfaces.O.OperatorModelAndFormMatrixRepSpecs
import P.Hypersurfaces.H.HomogeneousIdealDegreeBoundAndPencils

noncomputable section

open MvPolynomial Filter Topology

namespace SmoothHypersurfaces2.OperatorModel

theorem form_line_reduction_of_smoothness : FoundationalBounds → SmoothnessJacobianCriterion → SmoothFormConnectedness := by
  intro sz hSize n d r d1 loc F G hF hG
  have hζ : (G - F).IsHomogeneous d := hG.1.sub hF.1
  have hs : ∀ t : ℂ, (t • (G - F)).IsHomogeneous d := fun t => (homogeneousSubmodule _ ℂ d).smul_mem t hζ
  have iso : ∀ t : ℂ, IsForm2 d (F + t • (G - F)) ↔ ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F + t • pderiv i (G - F)) = 0) → x = 0 := fun t => by
    simp only [← Derivation.map_smul, ← map_add]
    exact (and_iff_right (hF.1.add (hs t))).trans (hSize n d _ d1 (hF.1.add (hs t))).1
  have f := form_line_reduction.fin (fun i => hF.1.pderiv (i := i)) (fun i => hζ.pderiv (i := i)) ((hSize n d F d1 hF.1).2 ((hSize n d F d1 hF.1).1.1 hF.2))
  simp only [← iso] at f
  have := (f.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected.constant
    (f := fun t => r (F + t • (G - F))) (x := 0) (y := 1) (fun t ht => by
      obtain ⟨δ, δ0, h⟩ := loc _ (not_not.1 ht)
      have c : Continuous fun s : ℂ => ‖s - t‖ * size (G - F) := by fun_prop
      refine ((continuousAt_const (y := r (F + t • (G - F)))).congr
        ((c.continuousAt.eventually_lt_const (by simpa using δ0)).mono fun s l => ?_)).continuousWithinAt
      have := h _ (hs (s - t)) ((((sz n d).1 _ 0 _ 0).2.2).trans_lt l)
      rw [add_assoc, ← add_smul, add_sub_cancel] at this
      exact this.symm) (not_not.2 (by simpa using hF)) (not_not.2 (by simpa using hG))
  simpa using this

end SmoothHypersurfaces2.OperatorModel
