/- Reading edition
Combine the two critical-line hypotheses with the Dedekind functional
equation, Hecke continuation and growth, and realization of Galois characters.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.D.DedekindZetaCompletionSymmetry
import P.Analytic.H.HeckeContinuationAndGrowthAssembly
import P.SpecialSubvarieties.C.CompletedHeckeGrowthProof
import P.Analytic.G.GaloisCharacterRealization

namespace Deduction2

theorem chebotarev_inputs_of_dirichlet_grh_and_erh (h₁ : dirichletGRH) (h₂ : internalERH) : ChebotarevAnalyticInputs :=
  ⟨h₁, h₂, dedekind_zeta_functional_equation, character_result, completed_hecke_growth_bound_holds, exists_character_of_extension⟩

end Deduction2
