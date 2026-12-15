/- Reading edition
Defines quantitative Nullstellensatz statements over fields and Witt rings, local
cotangent reductions, integral log-height bounds, explicit parameter-tracking functions,
and modular implication statements linking them to cone and lattice-theta height
estimates.
-/

module
public import P.AbelianHeights.C.ComputableAuxiliaryPolynomialHeightGap
public import P.AbelianHeights.E.EffectiveSaturationAndIdealMembership
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates
public import P.Arithmetic.E.EffectiveEliminationStatements
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import P.AbelianHeights.E.EffectiveThetaConeAndFrameBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

def effectiveNullstellensatz (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (s : ℕ), V.HasComplexityAtMost s →
    ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def effectiveNullstellensatzFromElim : Prop :=
  localizedNullstellensatz → ∀ G : ℕ → ℕ, ArithmeticCore.Specialization12.BoundedSaturationMembership G →
    effectiveNullstellensatz (fun s => G (2 * s) + 1) (fun s => G (2 * s) + (G (2 * s) + 1) * s)

def wittEffectiveNullstellensatz (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (s k : ℕ), V.HasComplexityAtMost s →
    ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2), A ∈ weightAtMost p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S), V.IsPoint2 x →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weightAtMost p _ _ 1 (k₁ s k)) ∧
        V.frobeniusDelta p ^ T s k * A = ∑ i, ∑ j, B i j * (V.differenceChartEquations p i).coeff j

def wittNullstellensatzFromAlgebraic : Prop :=
  ∀ T C : ℕ → ℕ, effectiveNullstellensatz T C →
    wittEffectiveNullstellensatz (wittDeltaExponentBound T) (wittMultiplierWeightBound T C)
      (fun _ _ => 0)

def cotangentIntegralHeightBound (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι) (N k n : ℕ),
    V.HasComplexityAtMost N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → integerLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
          P ∈ weightAtMost p _ _ 1 k ∧ R ∈ weightAtMost p _ _ 1 k ∧ P ∈ weightAtMost p _ _ τ γ ∧
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S), V.IsPoint2 x →
            ev (PrimeCoordinates.PrimeFieldClosure p) _ x P = ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X u) * R)) →
      integerLogHeight (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def wittElimSizeBound (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

def wittDegreeBound (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (wittElimSizeBound T k₁ N) + 1) * (n + 1) + 1

def wittPrimeThreshold (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (wittElimSizeBound T k₁ N) (wittDegreeBound C₀ T k₁ N n) + wittDegreeBound C₀ T k₁ N n +
    p₀ N (N + 1) + p₁ (wittElimSizeBound T k₁ N) + 2 * N + 2

def cotangentHeightThreshold (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (wittPrimeThreshold T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

def cotangentHeightBoundAssembly : Prop :=
  ∀ (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ),
    uniformIntegerVanishing B → wittEffectiveNullstellensatz T k₁ p₀ → auxiliaryPolynomialNonvanishing C₀ p₁ k' →
      cotangentIntegralHeightBound (cotangentHeightThreshold B T k₁ p₀ C₀ p₁ k')

def twoPowAddTwice (g : ℕ) : ℕ := 2 ^ g + 2 * g

def signedSumToCotangentRealization : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.AlgebraicPresentation ι) (g : ℕ), 𝒟.Bounds19 g →
    ∃ V : JacobianPresentation ι, V.HasComplexityAtMost (twoPowAddTwice g) ∧ V.Δ = 𝒟.E ∧
      Ideal.span (Set.range V.eqn) = Ideal.span (Set.range 𝒟.rel)

def localCotangentReduction (boundFn6 : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N : ℕ), isBoundedPolynomialFamily ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → ∀ z : ι → ℤ, (∀ j, eval z (ρ j) = 0) → eval z D ≠ 0 →
    ∃ V : JacobianPresentation ι, V.HasComplexityAtMost (boundFn6 N) ∧ (∀ i, eval z (V.eqn i) = 0) ∧ eval z V.Δ ≠ 0 ∧
      ∀ (R : Type) [CommRing R] (x : ι → R), (∀ i, aeval x (V.eqn i) = 0) →
        IsUnit (aeval x V.Δ) → (∀ j, aeval x (ρ j) = 0) ∧ IsUnit (aeval x D)

def quadSizeBound (N : ℕ) : ℕ := N * N + 2 * N + 2

def localCotangentSizeBound (G₁ G₂ T : ℕ → ℕ) (N : ℕ) : ℕ :=
  twoPowAddTwice (G₁ (quadSizeBound N)) +
    G₂ ((T (twoPowAddTwice (G₁ (quadSizeBound N))) * (N + 1) + 1) *
        (twoPowAddTwice (G₁ (quadSizeBound N)) + 1) * (quadSizeBound N + 1) + 2) ^ N *
      2 ^ twoPowAddTwice (G₁ (quadSizeBound N))

def localCotangentReductionAssembly : Prop :=
  ∀ (G₁ G₂ T C : ℕ → ℕ), ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.sharpWitnessExists G₁ → signedSumToCotangentRealization →
    effectiveNullstellensatz T C → ArithmeticCore.Specialization12.RationalToIntegralSolution G₂ →
      localCotangentReduction (localCotangentSizeBound G₁ G₂ T)

def polyFamilyHeightThreshold (boundFn6 : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  J₀ (boundFn6 N + N + 1) n + 8 * (boundFn6 N + 1) ^ 2

def polyFamilyHeightBoundAssembly : Prop :=
  ∀ (boundFn6 : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ), localCotangentReduction boundFn6 → cotangentIntegralHeightBound J₀ →
    heightGapBound (polyFamilyHeightThreshold boundFn6 J₀)


def coneHeightOffset (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (costFn : ℕ → ℕ → ℕ → ℕ → ℕ) (degreeFn2 : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  let N' := N + d
  let a := a₁ n + 1
  let b' := a' N' a
  let c := costFn N' n a b' + 1
  let f := F N' a b'
  let k := 1 + a * N + b' + 2 + N + p₀ N' a + f + f * (f + 1)
  let j := J₀ (k + f) (64 * c * (n + 1)) + 4 * (n + 1) * b' * c + 1
  (c + 1) * (N' + 1) * (N' * j + degreeFn2 N' + 1)

def coneHeightBoundAssembly : Prop :=
  ∀ (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (costFn : ℕ → ℕ → ℕ → ℕ → ℕ) (degreeFn2 : ℕ → ℕ),
    heightGapBound J₀ → GeneratorEquationsEquivalent → GeneratorEquationsBoundedBy F → splittingRootsExist →
    NormLiftPolyExistsWith a' p₀ → NormLiftFrobeniusCompatible → NormLiftNonvanishing →
    rootGivesConePoint → MarkedPointHeightBoundsWith a₁ costFn → heightBoundOfDiscrInequality →
    WeightHeightBoundWith degreeFn2 → RegularFunctionHeightBoundWith (coneHeightOffset J₀ F a' p₀ a₁ costFn degreeFn2)

def existsBoundedThetaCone (G M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, ∃ b ≤ G (g + M), 𝒞.HasThetaFrameRealization g M ∧ 𝒞.HasComplexityAtMost (G (g + M)) ∧
      𝒞.RegularFunctionsWithPrimeBound g (g * thetaFrameExponent g - 2) b fun _ => G (g + M)

def abelianHeightConstant (G F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n

def abelianHeightBoundAssembly : Prop :=
  ∀ (G M₀ F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ), existsBoundedThetaCone G M₀ → RegularFunctionHeightBoundWith C →
    ThetaConeRealizationWith F → RelativeLogHeightProjectiveInvariance →
      rationalFunctionHeightBoundWith M₀ (abelianHeightConstant G F C)

end ArithmeticCore.AbelianHeights2
