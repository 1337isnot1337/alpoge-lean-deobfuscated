/- Reading edition
Defines analytic identities for the Weierstrass ℘ function and implications connecting
complex uniformization, lattice discriminants and products over prime-order torsion
points.
-/

module

public import P.Consequences.E.EllipticGaloisImageBoundStatements

@[expose] public section

namespace ArithmeticResults

open Real Filter Topology WeierstrassCurve

noncomputable def latticeDiscriminant2 (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

def DiscriminantAndDerivativeZeros : Prop :=
  ∀ L : PeriodPair, latticeDiscriminant2 L ≠ 0 ∧
    ∀ z ∉ L.lattice, (L.derivWeierstrassP z = 0 ↔ 2 * z ∈ L.lattice)

def FibresToDiscriminantAndZeros : Prop := WeierstrassPFiberDescription → DiscriminantAndDerivativeZeros

def WeierstrassDerivativeFormulas : Prop :=
  ∀ L : PeriodPair, ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z ∧
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z

def WeierstrassPoleLimits : Prop :=
  ∀ L : PeriodPair, Tendsto (fun z => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2))

noncomputable def weierstrassSecantSlope (L : PeriodPair) (z w : ℂ) : ℂ :=
  (L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w)

def WeierstrassAdditionFormula : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      L.weierstrassP (z + w) = weierstrassSecantSlope L z w ^ 2 / 4 - L.weierstrassP z - L.weierstrassP w

def AnalyticDataToAdditionFormula : Prop :=
  WeierstrassPFiberDescription → WeierstrassDerivativeFormulas → WeierstrassPoleLimits → WeierstrassAdditionFormula

def WeierstrassDerivativeAddition : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w → L.derivWeierstrassP (z + w) =
      -(L.derivWeierstrassP z + weierstrassSecantSlope L z w * (L.weierstrassP (z + w) - L.weierstrassP z))

def AdditionToDerivativeAddition : Prop := WeierstrassDerivativeFormulas → WeierstrassAdditionFormula → WeierstrassDerivativeAddition

noncomputable def uniformizationX (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

noncomputable def uniformizationY (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * uniformizationX W L z - W.a₃) / 2

def AffineUniformizationCoordinates : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), IsCompatiblePeriodPair W L →
    (∀ z ∉ L.lattice, W.toAffine.Nonsingular (uniformizationX W L z) (uniformizationY W L z)) ∧
    ∀ x y : ℂ, W.toAffine.Equation x y → ∃ z ∉ L.lattice, uniformizationX W L z = x ∧ uniformizationY W L z = y

def FibresAndZerosToAffineCoordinates : Prop := WeierstrassPFiberDescription → DiscriminantAndDerivativeZeros → AffineUniformizationCoordinates

def UniformizationCoordinateAddition : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      uniformizationX W L (z + w) = W.toAffine.addX (uniformizationX W L z) (uniformizationX W L w)
        (W.toAffine.slope (uniformizationX W L z) (uniformizationX W L w) (uniformizationY W L z) (uniformizationY W L w)) ∧
      uniformizationY W L (z + w) = W.toAffine.addY (uniformizationX W L z) (uniformizationX W L w) (uniformizationY W L z)
        (W.toAffine.slope (uniformizationX W L z) (uniformizationX W L w) (uniformizationY W L z) (uniformizationY W L w))

def AdditionFormulasToCoordinateAddition : Prop := WeierstrassAdditionFormula → WeierstrassDerivativeAddition → UniformizationCoordinateAddition

def CoordinatesToUniformization : Prop :=
  WeierstrassPFiberDescription → AffineUniformizationCoordinates → UniformizationCoordinateAddition → ComplexUniformization3

def PeriodicMeromorphicProportionality : Prop :=
  ∀ (L : PeriodPair) (f g : ℂ → ℂ), Meromorphic f → Meromorphic g →
    (∀ l ∈ L.lattice, ∀ z, f (z + l) = f z) → (∀ l ∈ L.lattice, ∀ z, g (z + l) = g z) →
    (∀ z, meromorphicOrderAt g z ≠ ⊤) → (∀ z, meromorphicOrderAt g z ≤ meromorphicOrderAt f z) →
      ∃ c : ℂ, ∀ z, f =ᶠ[𝓝[≠] z] fun u => c * g u

def DerivWeierstrassPOrderDescription : Prop :=
  ∀ (L : PeriodPair) (z : ℂ),
    (z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = ((-3 : ℤ) : WithTop ℤ)) ∧
    (z ∉ L.lattice → 2 * z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 1) ∧
    (2 * z ∉ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 0)

def ZerosToDerivativeOrders : Prop := DiscriminantAndDerivativeZeros → WeierstrassDerivativeFormulas → DerivWeierstrassPOrderDescription

def NonzeroLatticeCosetRepresentatives (L L' : PeriodPair) (s : Finset ℂ) : Prop :=
  L.lattice ≤ L'.lattice ∧ (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
    (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') ∧
    ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice

def LatticeIndexAnnihilation : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), NonzeroLatticeCosetRepresentatives L L' s →
    ∀ x ∈ L'.lattice, ((s.card : ℂ) + 1) * x ∈ L.lattice

def OddIndexDerivativeProduct : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), NonzeroLatticeCosetRepresentatives L L' s → Even s.card → ∀ z ∉ L'.lattice,
    L.derivWeierstrassP z * ∏ t ∈ s, L.derivWeierstrassP (z + t) =
      (∏ t ∈ s, L.derivWeierstrassP t) * L'.derivWeierstrassP z

def OrdersToOddIndexDerivativeProduct : Prop :=
  PeriodicMeromorphicProportionality → DerivWeierstrassPOrderDescription → WeierstrassPoleLimits → LatticeIndexAnnihilation → OddIndexDerivativeProduct

def HalfPeriodDerivativeProduct : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), 2 * a ∈ L.lattice → 2 * b ∈ L.lattice → a ∉ L.lattice →
    b ∉ L.lattice → a + b ∉ L.lattice → ∀ z : ℂ, 2 * z ∉ L.lattice →
      L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
        L.derivWeierstrassP (z + (a + b)) = latticeDiscriminant2 L

def AnalyticDataToHalfPeriodProduct : Prop :=
  WeierstrassPFiberDescription → DiscriminantAndDerivativeZeros → WeierstrassDerivativeFormulas → WeierstrassPoleLimits → PeriodicMeromorphicProportionality →
    DerivWeierstrassPOrderDescription → HalfPeriodDerivativeProduct

def ProductsToDiscriminantIdentity : Prop :=
  LatticeIndexAnnihilation → OddIndexDerivativeProduct → HalfPeriodDerivativeProduct → LatticeDiscriminantProduct

def PrimeCyclicOverlatticeExistence : Prop :=
  ∀ (L : PeriodPair) (p : ℕ) (t : ℂ), p.Prime → t ∉ L.lattice → (p : ℂ) * t ∈ L.lattice →
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice

def LatticeDiscriminantScaling : Prop :=
  ∀ (L : PeriodPair) (c : ℂ), c ≠ 0 → ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧
    latticeDiscriminant2 L' = c ^ 12 * latticeDiscriminant2 L

def CyclicTorsionDiscriminantIdentity : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 →
    IsCompatiblePeriodPair W L → p.Prime → 3 ≤ p → addOrderOf T = p →
      ∃ L' : PeriodPair, (∀ ω ∈ L'.lattice, (p : ℂ) * ω ∈ L.lattice) ∧
        latticeDiscriminant2 L' * normalizedTorsionProduct W p T = W.Δ

def UniformizationToCyclicIdentity : Prop := ComplexUniformization3 → LatticeDiscriminantProduct → PrimeCyclicOverlatticeExistence → CyclicTorsionDiscriminantIdentity

def CyclicTorsionProductLowerBound : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p → 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖normalizedTorsionProduct W p T‖

def CyclicIdentityToProductLowerBound : Prop :=
  CompatiblePeriodPairExists → CyclicTorsionDiscriminantIdentity → LatticeDiscriminantNormBound → LatticePeriodLowerBound → CyclicTorsionProductLowerBound

def FullPrimeTorsionProductIdentity : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ 12 * ∏ T ∈ s, importedTwoCubic W (T.xRep 0) ^ 2 = W.Δ ^ (p ^ 2 - 1)

def UniformizationToFullTorsionProduct : Prop :=
  CompatiblePeriodPairExists → ComplexUniformization3 → LatticeDiscriminantProduct → LatticeDiscriminantScaling → FullPrimeTorsionProductIdentity

def TorsionProductBoundsCombined : Prop := CyclicTorsionProductLowerBound → FullPrimeTorsionProductIdentity → ComplexTorsionProductEstimates

end ArithmeticResults
