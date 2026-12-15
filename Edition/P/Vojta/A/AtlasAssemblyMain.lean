/- Reading edition
Combines an enumeration of covering data with given bounds to prove the atlas assembly
statement, extracting an explicit cover from the hypotheses and checking its compatibility
conditions.
-/

import P.Vojta.G.GrowthParameterSearch

noncomputable section

namespace ArithmeticCore.Vojta

open V.SchemeSetting2 SearchHeights2 NegationClosureReduction

theorem negationClosure_holds : NegationClosureReduction := by
  intro T hK heightConst hCover6 α _ R hR
  obtain ⟨E, hE, hBounds⟩ := hR
  obtain ⟨f, hf, hfG⟩ := T.enum.enumerate2 (growth_params_rePred T hE) (exists_growth_params T hK heightConst hCover6 E)
  refine diophantineRel_congr (T.exElim.any (R := fun (b : α × LocallyClosedCode) x => SatisfiesLocallyClosedCode b.2 x)
    (T.exElim.comp (decidableDiophantine_openSystem T).1 Computable.snd Computable.snd) (Computable.snd.comp hf))
    fun a x => ?_
  obtain ⟨hI, hO, hC⟩ := hfG a
  constructor
  · intro hx
    by_contra hno
    apply hC x
    refine ⟨fun p hp hLCombined => ?_, fun o ho hOpenMem2 => hno ⟨o, ho, hOpenMem2⟩⟩
    obtain ⟨θ, hθ⟩ := exists_root_of_leading_ne_zero _ hLCombined.2 (fun i => (p.2.1.getD i []).val x) p.2.2.2.2
    apply hI p hp (prepend θ x)
    refine ⟨hLCombined, hθ, ?_⟩
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    exact hx ((hBounds a x).2 ⟨fun j => (p.2.2.1.getD j []).val (prepend θ x) / p.2.2.2.1.val x, imported_bound_spec⟩)
  · rintro ⟨o, ho, hOpenMem2⟩ hx
    exact hO o ho x ⟨hOpenMem2, (hBounds a x).1 hx⟩

end ArithmeticCore.Vojta
