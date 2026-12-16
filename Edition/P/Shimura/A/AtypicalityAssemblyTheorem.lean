/- Reading edition
Combines several auxiliary finiteness and core hypotheses into a single assembled
implication, threading them through monotone bound combinations to deduce the final
atypicality statement.
-/

import P.Shimura.E.ExpansionContextSpecialStructure
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open PureShimura2 MixedDatum MixedShimura2

theorem uniform_family_holds : FinalLiftAssembly := by
  intro co hAux wz ar em hDerivBound6 _ _ hDerivAux13 S sp hSpecial8 g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (wz S g) (ar S g)) (em S g)) (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (hDerivBound6 g) (hDerivAux13 g)) (EventuallyOnPositiveMultiples.conj2 (sp g) (hSpecial8 g)))) ?_
  rintro M M0 ⟨⟨⟨wz, ar⟩, em⟩, ⟨hDerivBound6, hDerivAux13⟩, sp, hSpecial8⟩ r 𝔲 𝒟 h3 B
  have f : ∀ a : LayeredIndex g M, Nonempty (QuasiperiodicLift S a) := fun a => by
    have b := ((S.C a.B.D).base M M0 h3).1
    obtain ⟨𝒯, m⟩ := (hDerivBound6 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
    obtain ⟨ζ, z, s⟩ := sp a.r a.𝔲 a.𝒟 h3 a.B
    exact ⟨⟨𝒯, ζ, m, s, z, hDerivAux13 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, hSpecial8 a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
  exact hAux _ (fun a => (f a).some.toFamily2) ⟨r, 𝔲, 𝒟, B⟩ (co _ _ fun a => ⟨wz h3 _ a, ar h3 _ a⟩) (em h3 _ _)
end MixedShimura3
