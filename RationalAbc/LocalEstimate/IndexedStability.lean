import RationalAbc.ProjectiveExchange
import RationalAbc.SharpProbe

/-!
# Stability at distinct residue nodes

Project 11, P.M84051:102–105. With distinct nodes, summing over the
projective image counts each label exactly once. The four-point estimate
for the probe yields the sharp distance bound. The norm estimate follows
from the cost bound and does not require the four-point inequality.

The distance part supplies stability for J.restrictToResidues. The local
comparison also requires exchange for that very same restriction.
-/

noncomputable section
open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open Classical in
theorem indexed_bounds {K X Y : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
    [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K X Y) (four : J.FourPointProbe)
    {k : ℕ} {N : Fin k → OnePoint K} (inj : Injective N) (z w : Fin k → X) (s : OnePoint K) :
    let value := fun x : Fin k → X =>
      J.interpolate (Finset.univ.image N) (Function.extend N x 0) s
    dist (value z) (value w) ≤ ∑ v, dist (z v) (w v) ∧
      coneNorm (value z) ≤ ∑ v, coneNorm (z v) := by
  classical
  constructor
  · refine (J.sharp_dist four _ _ _ _).trans_eq ?_
    rw [Finset.sum_image inj.injOn]
    simp only [inj.extend_apply]
  · refine (J.norm_le _ _ _).trans_eq ?_
    rw [Finset.sum_image inj.injOn]
    simp only [inj.extend_apply]

theorem stable_residues {A : ArithmeticData} {P : Nat.Primes} [Fact (P : ℕ).Prime]
    {G : Geometry A P} [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)]
    [HadamardSpace (A.Fibre P)] {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (AlgebraicClosure (ZMod (P : ℕ))) (A.Fibre P) Y)
    (four : J.FourPointProbe) (cone : ConeOperations G) (add_eq : ∀ x y, G.add x y = x ⊞₂ y)
    (post : Selection.LocalComposition A) {k : ℕ} {N : Fin k → ZMod (P : ℕ)}
    (inj : Injective N) (z w : Fin k → A.Fibre P) (s : ZMod (P : ℕ)) :
    let I := J.restrictToResidues cone add_eq post
    A.distance P (I.indexed N z s) (I.indexed N w s) ≤ ∑ v, A.distance P (z v) (w v) := by
  simp only [cone.distance_eq]
  exact (J.indexed_bounds four (affineNode_injective.comp inj) z w (affineNode s)).1

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
