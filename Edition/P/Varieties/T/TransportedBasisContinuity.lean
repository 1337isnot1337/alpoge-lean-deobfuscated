/- Reading edition
Combines the Kähler-type operator identities with coordinate change transport relations to
show that the matrix entries representing a moving basis against a reference basis vary
continuously on the parameter set.
-/

import P.Varieties.H.HodgePackageHarmonicTheory
import P.Varieties.C.CompletionOrthogonalityContinuity

set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel

theorem transported_basis_continuous_of_identities : KaehlerIdentities → FrameChangeLaws → TransportedBasisContinuous := by
  intro hBase tr B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fr hAux j
  have T := fun t ht => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t ht) F.baseCond (F.iso t ht) (fr t ht) hAux).2.2.2.2.2.2.1 j
  have K := fun t ht => (hBase (S t) (P t) (F.pack t ht).1).2.2.2.2
  refine transported_basis_of_kaehler.continuousOn_of_coercive O P₀.σ (fun t => conjugateOp (e t) (e' t) (P t).σ) _ (b₀ j) F.cont
    (fun s hs => ⟨_, sq_nonneg _, transported_basis_of_kaehler.norm_sq_le_of_retract P₀.σ (P s).σ (e s) (e' s) (F.iso s hs).right (F.iso s hs).Q (K s hs).1⟩) fun s hs t ht => ?_
  obtain ⟨_, _, -, h1⟩ := (T t ht).1
  obtain ⟨_, h2, h3⟩ := (T s hs).2 _ (K s hs).2.1
  exact transported_basis_of_kaehler.inner_limit_eq_zero_of_skew P₀.d P₀.σ F.baseCond.1.dSkewAdj h1 h2 h3

end ProjectiveVarieties2.OperatorModel
