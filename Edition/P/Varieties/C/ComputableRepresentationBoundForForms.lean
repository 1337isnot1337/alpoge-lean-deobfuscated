/- Reading edition
Derives a computable bound for representing forms from the definability toolkit, packaging
natural-number parameters and complex data into Gaussian filtration records and applying a
uniform computable monotone bound.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.U.UniformComputableBoundsByEncoding
set_option autoImplicit false

noncomputable section
open Complexes.FirstOrder3 MvPolynomial
namespace ProjectiveVarieties2.E
def UniformComputableBounds.mk (v : ℕ → ℕ) (t : ℕ → ℂ) : SystemData3 := ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, fun j => polyOfCoeffs9 fun w => UniformComputableBounds.coordinateValue (v 0) (v 1) (v 2) (v 8) t (.inl (j, w)),
  fun i => UniformComputableBounds.coordinateValue (v 0) (v 1) (v 2) (v 8) t (.inr (.inl i)), fun i j => UniformComputableBounds.coordinateValue (v 0) (v 1) (v 2) (v 8) t (.inr (.inr (i, j)))⟩
open UniformComputableBounds in
theorem computable_form_representation_bound2 : DefinabilityToolkit → ComputableFormRepresentationBound := by
  intro f P hP co E hE
  obtain ⟨L⟩ := f.log
  obtain ⟨G, cG, h⟩ := exists_computable_uniform_bound L f.toGaloisBasis f.hUniformBound23 (fun v t => P (mk v t)) (fun Γ v k E hv hk hE =>
    have q := gatherAt_expansion_props f.toGaloisBasis Γ (v · 0) (v · 1) (v · 2) (v · 8) (hv 0) (hv 2)
    hP Γ (fun a => mk (v a) (Γ.arr a)) k (hv 1) (hv 2) (hv 3) (hv 4) (hv 5) (hv 6) (hv 7) (hv 8) hk q.1 q.2.1 q.2.2 E hE) (fun v t => co _) hE 9
  refine ⟨G, cG, fun σ ⟨s, N, n, d, a, b, e, T, F, y, g⟩ ⟨l, dg⟩ => ?_⟩
  dsimp only at l dg
  obtain ⟨v, q, k⟩ := h σ (fun i => [σ, s, N, n, d, a, b, e, T].getD i 0) fun i => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
  have e0 : v 0 = σ := q 0 (by omega)
  have e1 : v 1 = s := q 1 (by omega)
  have e2 : v 2 = N := q 2 (by omega)
  have hvEqN : v 3 = n := q 3 (by omega)
  have hvEqD : v 4 = d := q 4 (by omega)
  have hvEqA : v 5 = a := q 5 (by omega)
  have hvEqB : v 6 = b := q 6 (by omega)
  have hvEqE : v 7 = e := q 7 (by omega)
  have hvEqT : v 8 = T := q 8 (by omega)
  clear q l
  subst e0 e1 e2 hvEqN hvEqD hvEqA hvEqB hvEqE hvEqT
  obtain ⟨t, rfl, rfl, rfl⟩ := jet_block_map_eq_top L f.toGaloisBasis F dg y g
  exact k t
end ProjectiveVarieties2.E
