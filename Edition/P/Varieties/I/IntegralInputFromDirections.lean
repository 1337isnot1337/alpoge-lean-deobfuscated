/- Reading edition
Uses the integral closure property of good projective ideals over an algebraic closure to
derive an integral input statement from the directions bundle and uniform bound inputs.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.H.HomogenizationRootsAndValuations

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties2

theorem integral_input_of_directions : DirectionsIncluded → UniformBoundInputs → ModelPointFirstCompanion := by
  intro o _ N n d E R J _ _ _ _ _ G l S x D _ hp a b hm α hα
  obtain ⟨P, hP, hPRoot, -⟩ := hm.integral (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨f1, f2, hField⟩ := o.field N E (AlgebraicClosure E) (hom_isSaturated (gen G))
  have hP' : P = (hom_isSaturated (gen G)).map (map (algebraMap E (AlgebraicClosure E))) := by
    rw [(o.sat N E (gen G)).2.1] at f2
    rw [← f2]
    exact Ideal.ext hPRoot
  refine HomogenizationAndRoots.mem_bot_of_isAlgebraic x l hp.one hp.top (hom_isSaturated (gen G)) hp.exists_generic_point4.2 P (fun f => ?_) (fun u v β h => ?_) α hα
  · rw [hP', ← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := HomogenizationAndRoots.proj E (AlgebraicClosure E)
    obtain ⟨g, h1, h2⟩ := hField (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [← hP', Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, HomogenizationAndRoots.const π 1 (g 0) (h1 0), HomogenizationAndRoots.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end ProjectiveVarieties2
