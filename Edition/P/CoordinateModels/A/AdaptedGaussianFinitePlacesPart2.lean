/- Reading edition
Defines adapted finite places by requiring eventual satisfaction of a prescribed predicate
and centered Gaussian laws for nondegenerate coordinate families.
-/

module

public import P.CoordinateModels.P.PrimeLatticeDistanceConstraintsPart2
public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnessesPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm

structure IsAdapted2 (X : ExponentVector) (R : GrowthScale) extends FinitePlace2 R where
  exact : ∀ᶠ p in R.indexedPrimeFilter, X p.2 (A.res p.2) R.n (ζ p) (numerator p.1)
  normal : ∀ᶠ p in R.indexedPrimeFilter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) a,
    Uniform2 (fun ω α => E α ω) →
      (ζ p E a).extendedGroupLaw = ProbabilityTheory.gaussianReal 0 (MetricCone.norm2 (ζ p E a) ^ 2).toNNReal

end AuxiliaryTheory.CoordinateModels
