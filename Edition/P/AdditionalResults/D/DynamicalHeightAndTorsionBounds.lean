/- Reading edition
Defines explicit bounds for small points, preperiodic points and elliptic curve torsion,
together with a height lower bound for nonpreperiodic points.
-/

import P.AdditionalResults.P.PreperiodicPointCountConjecture

set_option autoImplicit false

namespace DynamicalHeightBounds
open TwoEmbeddingInterpolation

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def SmallPointCountBound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)),
    (∀ x ∈ T, canonicalHeight4 f x ≤ size f / ((const de * Module.finrank ℚ K ^ 1080 : ℕ) : ℝ)) →
      T.card ≤ const de * Module.finrank ℚ K ^ 1080

def PreperiodicPointCountBound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)),
    (∀ x ∈ T, isPreperiodic3 f x) → T.card ≤ const de * Module.finrank ℚ K ^ 1080

def EllipticTorsionCountBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ const 4 * Module.finrank ℚ K ^ 1080

def NonpreperiodicHeightLowerBound : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (x : Option K),
    ¬ isPreperiodic3 f x → size f / (de : ℝ) ^ (const de * Module.finrank ℚ K ^ 1080) ≤ canonicalHeight4 f x

end DynamicalHeightBounds
