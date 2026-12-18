/- Reading edition
Proves IndependentExtension, showing that for independent maps T and Z and a
local map E, moving Z to a disjoint support and conjugating back yields g fixing
T with pair2 (rename2 g E) T independent of Z.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples

noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem extend_independence : IndependentExtension := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.pair2 h.2.1).pair2 hE
  have hTDepends : DependsOn T (I : Set CoordSlot) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have hZDepends : DependsOn Z (I : Set CoordSlot) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have hPairETDepends : DependsOn (pair2 E T) (I : Set CoordSlot) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', hFreshDisjoint, hσ⟩ := exists_involutive_swap_disjoint I ∅
  have hRenamedZDepends : DependsOn (rename2 σ Z) (I' : Set CoordSlot) := by
    simpa using hσ.depends_on_rename (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hZDepends)
  have hIndicesDisjoint : Disjoint I I' := (hFreshDisjoint.mono_right Finset.subset_union_left).symm
  have law : SameLaw (pair2 T (rename2 σ Z)) (pair2 T Z) :=
    Locality.same_law_pair_of_indep (indep_of_disjoint_supports hTDepends hRenamedZDepends hIndicesDisjoint) h (fun _ => rfl)
      (Locality.same_law_of_action h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.pair2 (h.2.1.rename2 σ)) (h.1.pair2 h.2.1) law
  have hT : rename2 g T = T := congrArg (fun W ω => (W ω).1) hg
  have hRenameZEQ : rename2 g (rename2 σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep_of_disjoint_supports hPairETDepends hRenamedZDepends hIndicesDisjoint).rename2 g
  rwa [show rename2 g (pair2 E T) = pair2 (rename2 g E) (rename2 g T) from rfl, hT, hRenameZEQ] at key

end ArithmeticCore.E.PreliminaryApproximation
