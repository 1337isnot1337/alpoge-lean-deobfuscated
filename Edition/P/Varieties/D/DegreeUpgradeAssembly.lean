/- Reading edition
Combines computability, box estimates, generator cut-outs, weight reductions and monic
generator bounds to deduce a degree upgrade statement with good reduction.
-/

import P.Varieties.I.IntegralOrbitIngredientList
set_option autoImplicit false

namespace ProjectiveVarieties2.W
open MvPolynomial SmoothHypersurfaces2.Vojta

theorem degree_upgrade_of_inputs : DirectionsIncluded → ArithmeticComputability2 → SmoothnessLaws → generatorsCutOutReduction → CutOutInWeight2 → CanonicalOfCompleteIntersection → degreeUpgradeWithGoodReduction := by
  rintro o - hBound ⟨c, cc, hc⟩ cut ge
  refine ⟨c, cc, fun σ N n d a b K _ _ I l m => ?_⟩
  have hdLeC : d ≤ c σ := ((Nat.le_add_left d N).trans l).trans (hc σ).1
  refine ⟨((hBound N n K I).1 d a b m).2.2 _ hdLeC, fun O hValuation ⟨g, hgSpec⟩ => ⟨g, ?_⟩⟩
  have m' : importedIsModel n d a b (move g I) := (o.hEquationTransfer N n a b K I g).2 d m
  obtain ⟨J, hJ⟩ : ∃ J, J = (move g I).comap (map O.subtype) := ⟨_, rfl⟩
  have fg : (Submodule.restrictScalars O J ⊓ homogeneousSubmodule (Fin N) O (c σ)).FG :=
    Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous (c σ) := fun f => by rw [hG]; rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ J ∧ f.IsHomogeneous (c σ)} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  subst hJ
  obtain ⟨rk, on⟩ := (hc σ).2 N n d a b K O _ l m' hgSpec q G hValuation e
  obtain ⟨sc, st⟩ := cut N n d a b K O _ hValuation m' hgSpec q G (fun j => (g1 j).1) rk on
  refine ⟨fun f => ?_, hgSpec.integral, ge N n (c σ) a b K O _ hValuation (((hBound N n K _).1 d a b m').2.2 _ hdLeC) hgSpec q G (fun j => (g1 j).2)
    (((hBound N n O _).2 hgSpec).2.2 inferInstance) sc st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm

end ProjectiveVarieties2.W
