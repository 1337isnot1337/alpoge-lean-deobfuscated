/- Reading edition
States algebraic, analytic and measure-theoretic prerequisites, including multiplicative
dependence from small heights, analytic image dimension bounds, transcendence-degree laws,
and homogeneous or bihomogeneous ideals of generic points with variety correspondences.
-/

import P.AdditionalResults.T.ThetaEmbeddingHeightStatements
import P.AdditionalResults.E.EquidistributionConstructionAssemblies
import P.AdditionalResults.A.AdmissibleWeightsAndEquilibriumMeasures

set_option autoImplicit false
noncomputable section
namespace Bound2.T
open MvPolynomial MeasureTheory Filter Topology Classical Coordinates4 Bound2.A IntermediateField
open BoundContext (defectIdeal translateWitt embed2)
open Complex (exp I)
open Module (finrank)
open scoped ComplexOrder

def HeightAndCanonicalHeightLaws : Prop := ∀ A : HeightStructureWithFiniteness, (∀ a : ℂ, a ≠ 0 → (A.h ![1, a] = 0 ↔ IsOfFinOrder a)) ∧ (∀ (J : Type) [Fintype J] (μ : J → Type) [∀ i, Fintype (μ i)] (x : ∀ i, μ i → ℂ),
    (∀ i, x i ≠ 0) → A.h (fun k : ∀ i, μ i => ∏ i, x i (k i)) = ∑ i, A.h (x i)) ∧
  (∀ (κ : Type) [Fintype κ] (x ζ : κ → ℂ), (∀ k, IsOfFinOrder (ζ k)) → A.h (ζ * x) = A.h x) ∧ ∀ d (C : HomogeneousConeEndomorphism d), 2 ≤ d → ∀ x ∈ zeroLocus6 C.J, x ≠ 0 →
    Tendsto (fun l => A.h ((ev C.F)^[l] x) / d ^ l) atTop (𝓝 (logHeight2 A C x)) ∧ 0 ≤ logHeight2 A C x ∧ logHeight2 A C (ev C.F x) = d * logHeight2 A C x ∧ ∀ c : ℂ, c ≠ 0 → logHeight2 A C (c • x) = logHeight2 A C x
def PrimeLogBoundOfVanishingSum : Prop := ∀ (A : HeightStructure) (κ : Type) [Fintype κ] (a : κ → ℂ) (p : ℕ), p.Prime → ∑ k, a k = 0 → ∑ k, a k ^ p ≠ 0 →
  Real.log p ≤ Real.log (Fintype.card κ) + p * A.h a
def ProportionalPowersOfFailedInduction : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (Place2 ι)) N (t : Fin N → Place2 ι) (Q : ℕ), p.IsPrime → (∀ i, t i ∉ p) → (∀ j, ¬ IsLinearlyIndependentOn (t ^ (1 + Q * j)) (zeroLocus6 p)) →
  ∃ i i', i ≠ i' ∧ ∃ c : ℂ, t i ^ Q - C c * t i' ^ Q ∈ p
def EqualPowersOfSmallHeight : Prop := ∀ (A : HeightStructureWithFiniteness) (ι : Type) [Fintype ι] (p : Ideal (Place2 ι)) N (t : Fin N → Place2 ι), p.IsPrime → (∀ i, t i ∉ p) → ¬ IsLinearlyIndependentOn t (zeroLocus6 p) →
  (∀ ε > 0, ∃ᶠ x in gen p, A.h (ev t x) < ε) → ∃ i i', i ≠ i' ∧ ∃ n > 0, t i ^ n - t i' ^ n ∈ p
def EqualPowersOfSmallHeightDerivation : Prop := GenericFilterBasicFacts → HeightBasicProperties → HeightAndCanonicalHeightLaws → PrimeLogBoundOfVanishingSum → ProportionalPowersOfFailedInduction → EqualPowersOfSmallHeight
def SmallRatiosMultiplicativelyDependent : Prop := ∀ (A : HeightStructureWithFiniteness) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → Place2 ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (defectIdeal ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ¬ AlgebraicIndependent ℂ (fun k => aeval y (a k) / aeval y (b k)) → ∃ n : κ → ℤ, n ≠ 0 ∧ ∏ k, (aeval y (a k) / aeval y (b k)) ^ n k = 1
def MultiplicativeDependenceDerivation : Prop := GenericFilterBasicFacts → HeightBasicProperties → HeightAndCanonicalHeightLaws → EqualPowersOfSmallHeight → SmallRatiosMultiplicativelyDependent
def SmallHeightDependenceReduction : Prop := SmallRatiosMultiplicativelyDependent → smallHeightMultiplicativeDependence

def PrimeIdealAndTranscendenceProperties : Prop := (∀ (ι : Type) [Fintype ι], (∀ p : Ideal (Place2 ι), p.IsPrime → (∃ r, CoordIndex p r) ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), defectIdeal ℂ y = p ∧ adjoin ℂ (Set.range y) = ⊤) ∧
    (∀ (p q : Ideal (Place2 ι)) r r', CoordIndex p r → CoordIndex q r' → p ≤ q → r ≤ r' → p = q) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (r : ℕ), CoordIndex (defectIdeal ℂ y) r ↔ translateWitt ℂ (Set.range y) = r) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (S T : Set Ω), (IsAlgebraicallyClosedUnderAction S T → translateWitt ℂ T ≤ translateWitt ℂ S) ∧ translateWitt ℂ (S ∪ T) ≤ translateWitt ℂ S + translateWitt ℂ T ∧ (∀ U, IsAlgebraicallyClosedUnderAction S T → IsAlgebraicallyClosedUnderAction (S ∪ T) U → IsAlgebraicallyClosedUnderAction S U) ∧
    ∀ (ι : Type) [Fintype ι] (y : ι → Ω), (AlgebraicIndependent (adjoin ℂ S) y → translateWitt ℂ (S ∪ Set.range y) = translateWitt ℂ S + Fintype.card ι) ∧
      ∃ J : Finset ι, AlgebraicIndependent (adjoin ℂ S) (fun j : J => y j) ∧ IsAlgebraicallyClosedUnderAction (S ∪ y '' J) (Set.range y)
def AlgebraicityOfFiniteFiberImages : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → Place2 ι) (f g : Place2 ι), aeval y g ≠ 0 → ∀ U ∈ gen (defectIdeal ℂ y),
  (∀ a, ((fun x => eval x f / eval x g) '' {x ∈ U | ev s x = a}).Finite) → IsAlgebraicallyClosedUnderAction (Set.range fun k => aeval y (s k)) {aeval y f / aeval y g}
def FiniteFiberBounds : Prop := ∀ (A : HeightStructureWithFiniteness) (ι κ : Type) [Fintype ι] [Fintype κ] (J : Ideal (Place2 ι)) (s : κ → Place2 ι) o, s o = 1 → (∀ a, {x ∈ zeroLocus6 J | ev s x = a}.Finite) →
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ zeroLocus6 J, A.h (ev (affineCoordinates4 ι) x) ≤ c * A.h (ev s x) + c
def FiniteFiberBoundsDerivation : Prop := GenericFilterBasicFacts → HeightBasicProperties → GenericHeightBoundOfSubordination → jacobianBoundUnderEmbedding → DominanceIffAlgebraic → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → AlgebraicityOfFiniteFiberImages → FiniteFiberBounds
def AnalyticImageDimensionBound : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] (γ : E → ι → ℂ),
  (∀ D, IsOpen D → IsConnected D → AnalyticOnNhd ℂ γ D → ∃ p : Ideal (Place2 ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ z ∈ D, eval (γ z) P = 0) ∧
  ∀ p r z, CoordIndex p r → AnalyticAt ℂ γ z → (∀ᶠ u in 𝓝 z, γ u ∈ zeroLocus6 p) → finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap) ≤ r
def NormDominatedOn {ι κ κ' : Type} [Fintype κ] [Fintype κ'] (p : Ideal (Place2 ι)) (α : κ → Place2 ι) (β : κ' → Place2 ι) : Prop := ∃ c : ℝ, ∀ x ∈ zeroLocus6 p, ‖ev α x‖ ≤ c * ‖ev β x‖
def GenericDensityAndConjugationInvariance : Prop := ∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (Place2 ι)) (α : κ → Place2 ι) (β : κ' → Place2 ι), p.IsPrime →
  (∀ T ∈ gen p, zeroLocus6 p ⊆ closure T) ∧ ∀ τ, NormDominatedOn p α β ↔ NormDominatedOn (conjIdeal τ p) (slotDegree τ α) (slotDegree τ β)
def MeasureGrowthDominationAe : Prop := ∀ (A : HeightStructureWithFiniteness) (ι : Type) [Fintype ι] n (p : Ideal (Place2 ι)) 𝓕 μ (α β : ℕ → Fin n → Place2 ι) (c : ℝ), 𝓕 ≤ gen p → 𝓕.NeBot → IsEquidistributionLimit A p 𝓕 μ →
  (∀ l, (∃ k, β l k ∉ p) ∧ ∀ᶠ y in 𝓕, A.h (ev (Sum.elim (α l) (β l)) y) ≤ c) → ∀ᵐ τ ∂A.P, ∀ᵐ z ∂μ τ, (∀ l, ev (slotDegree τ (β l)) z ≠ 0) ∧
    ∀ᶠ l : ℕ in atTop, ‖ev (slotDegree τ (α l)) z‖ ≤ Real.exp (l ^ 2) * ‖ev (slotDegree τ (β l)) z‖
def GenericAlgebraicLiftPolynomial : Prop := ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (a : κ → Ω) (f : Ω), IsAlgebraicallyClosedUnderAction (Set.range a) {f} → ∃ χ : Polynomial (Place2 κ), 0 < χ.natDegree ∧
  χ.eval₂ (aeval a : Place2 κ →ₐ[ℂ] Ω) f = 0 ∧ ∀ T ∈ gen (defectIdeal ℂ fun o : Option κ => o.elim f a), ∀ᶠ x in gen (defectIdeal ℂ a), eval x χ.leadingCoeff ≠ 0 ∧
    ∀ s, χ.eval₂ (eval x) s = 0 → (fun o : Option κ => o.elim s x) ∈ T
def IndependentEmbeddingCopies : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] (w : J → Ω), IsTranscendenceBasis K w →
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (σ : N → Ω →ₐ[K] Ω'), AlgebraicIndependent K fun k : N × J => σ k.1 (w k.2)
def ProductOneForcesAlgebraic : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] [Fintype N] (w : N × J → Ω) (f : N → Ω), AlgebraicIndependent K w →
  (∀ i, IsAlgebraic (adjoin K (Set.range fun j => w (i, j))) (f i)) → ∏ i, f i = 1 → ∀ i, IsAlgebraic K (f i)

def LocalChartsInOpenSets : Prop := Z.ForAllDimensionData fun k Y => ∀ O, IsOpen O → (O ∩ Y).Nonempty → ∃ (c : Fin k → ℂ) (e : ℝ) (γ : _), 0 < e ∧ Set.MapsTo γ (Metric.ball c e) O ∧
  ∀ D ⊆ Metric.ball c e, IsOpen D → IsConnected D → Z.IsAnalyticParametrization Y D γ
def QuadraticHeightLaws : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), IsQuadraticPlusAffine q → (∀ v ≠ 0, 0 < complexSymmetricDifference q v) → K.IsSmoothPlurisubharmonicOn Set.univ q ∧ ∃ h : Matrix (Fin g) (Fin g) ℂ, h.PosDef ∧ ∀ z, K.level2 q z = h
def PositiveDefiniteRankGrowthBound : Prop := K.ForAllAdmissibleData4 fun κ _ _ => ∀ M N : Matrix κ κ ℂ, M.PosDef → 0 < K.scaledMixedDiscriminant (fun _ => M) ∧ ∃ c : ℝ, ∀ b : ℕ, K.scaledMixedDiscriminant (fun _ => M + (b : ℂ) • N) ≤ c * (b + 1) ^ N.rank
def BoundedEntireQuotientConstant : Prop := ∀ (η δ ε : ℂ → ℂ) (c : ℝ), Differentiable ℂ η → Differentiable ℂ δ → Differentiable ℂ ε → ε ≠ 0 → (∀ s, ε s ≠ 0 → ‖η s‖ ≤ c * ‖δ s‖) → ∃ a : ℂ, η = a • δ
def HolomorphicFamilyEstimates : Prop := ∀ g (L : Submodule ℂ (Fin g → ℂ)) z₀ (δ : (Fin g → ℂ) → ℂ) N (η : ℕ → (Fin g → ℂ) → ℂ) k (c : ℝ), 0 < N → Differentiable ℂ δ → (∀ i, Differentiable ℂ (η i)) →
  IsQuadraticPlusAffine k → (∀ z, k (I • z) = k z) → let R := fun v (F : ℂ) => ∑ i ∈ Finset.range (N + 1), η i (z₀ + v) * F ^ i = 0
  (∀ v ∈ L, δ (z₀ + v) ≠ 0 → η N (z₀ + v) ≠ 0 ∧ ∀ F, R v F → F ≠ 0 ∧ |Real.log ‖F‖ - k (z₀ + v)| ≤ c) →
    ∃ (h : (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ v ∈ L, δ (z₀ + v) ≠ 0 → ∀ F, R v F → F * exp (-h v) ∈ G
def HolomorphicFamilyEstimatesDerivation : Prop := BoundedEntireQuotientConstant → HolomorphicFamilyEstimates
def InvariantAffineSectionExists : Prop := ∀ (E F ι κ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
  (b : Module.Basis ι ℝ E) (b' : Module.Basis κ ℝ F) (φ : E →ₗ[ℝ] E) (φ' : F →ₗ[ℝ] F) (R : Set (E × F)), let Λ := Submodule.span ℤ (Set.range b); let Λ' := Submodule.span ℤ (Set.range b')
  IsClosed R → (∀ p, ∃ w, ∀ w', (p, w') ∈ R ↔ w' - w ∈ Λ') → (∀ l ∈ Λ, φ l ∈ Λ ∧ ∀ x ∈ R, (x.1 + l, x.2) ∈ R) → (∀ x ∈ R, (φ x.1, φ' x.2) ∈ R) →
  (∀ v, Bornology.IsBounded (Set.range (φ'^[·] v)) → v = 0) → ∃ (T : E →ₗ[ℝ] F) (o : F), ∀ p, (p, T p + o) ∈ R
def SubspaceGeometryProperties : Prop := ∀ g (Λ : Submodule ℤ (Fin g → ℂ)) (L : Submodule ℂ (Fin g → ℂ)) (ω : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ), (∀ v w, ω (I • v) (I • w) = ω v w) →
  (∀ v ≠ 0, ω v (I • v) ≠ 0) → (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, ω l l' = n) → L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ Λ) →
    ∃ (e : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) (N : ℕ), 0 < N ∧ (∀ l ∈ Λ, e l ∈ Λ) ∧ (∀ v ∈ L, e v = 0) ∧ ∀ z, e z - (N : ℂ) • z ∈ L
def ExponentRelationLinearization : Prop := ∀ g t (L : Submodule ℂ (Fin g → ℂ)) (J : Finset (Fin t)) (n : Fin t → Fin t → ℤ) (h : Fin t → (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite →
  (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) → ∃ (T : ((Fin g → ℂ) × (Fin t → ℂ)) →ₗ[ℂ] Fin t → ℂ) (Γ : Set (Fin t → ℂ)) (L' : Submodule ℂ ((Fin g → ℂ) × (Fin t → ℂ))),
    Γ.Countable ∧ finrank ℂ L' = finrank ℂ L + J.card ∧ (∀ p, p ∈ L' ↔ p.1 ∈ L ∧ ∃ u, p.2 = T (p.1, u)) ∧ (∀ p, ∀ j ∈ J, T p j = p.2 j) ∧
    ∀ v (u u' : Fin t → ℂ), (∀ j ∈ J, u' j = u j) → (∀ k ∉ J, exp (∑ j, n k j * u' j - h k v) ∈ G) → u' - T (v, u) ∈ Γ

section
variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
def hFactorPos2 (x : ι → Ω) : Ideal (Place2 ι) := ⨅ a : Ω, defectIdeal ℂ (a • x)
def selectRows (x : ι → Ω) (c : κ → Ω) : Ideal (Place2 (ι ⊕ κ)) := ⨅ (a : Ω) (b : Ω), defectIdeal ℂ (Sum.elim (a • x) (b • c))
def NonvanishingLocus (x : ι → Ω) : Set (ι → ℂ) := {y ∈ zeroLocus6 (hFactorPos2 x) | y ≠ 0}
def biProjectiveLocus (x : ι → Ω) (c : κ → Ω) : Set (ι ⊕ κ → ℂ) := {y ∈ zeroLocus6 (selectRows x c) | y ∘ Sum.inl ≠ 0 ∧ y ∘ Sum.inr ≠ 0}
def polynomialIterate2 (F : ι → Place2 ι) (n : ℕ) (x : ι → Ω) : ι → Ω := (fun w i => aeval w (F i))^[n] x
def co (T : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ x ∈ T, ∃ c : ℂ, c ≠ 0 ∧ y = c • x}
end
def ForAllNonzeroPairs (P : ∀ {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω], (ι → Ω) → (κ → Ω) → Prop) : Prop :=
  ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (c : κ → Ω), x ≠ 0 → c ≠ 0 → P x c
def BihomogeneousIdealProperties : Prop := ForAllNonzeroPairs fun {_ _ Ω _ _ _ _} x c => (∀ P, P ∈ selectRows x c ↔ ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → aeval (Sum.elim (a • x) (b • c)) P = 0) ∧
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra ℂ Ω') (e : Ω →ₐ[ℂ] Ω') (a b : Ω'), a ≠ 0 ∧ b ≠ 0 ∧ defectIdeal ℂ (Sum.elim (a • e ∘ x) (b • e ∘ c)) = selectRows x c ∧ defectIdeal ℂ (a • e ∘ x) = hFactorPos2 x ∧ defectIdeal ℂ (b • e ∘ c) = hFactorPos2 c ∧
    translateWitt ℂ (Set.range (Sum.elim (a • e ∘ x) (b • e ∘ c))) = translateWitt ℂ (embed2 x ∪ embed2 c) + 2 ∧ translateWitt ℂ (Set.range (a • e ∘ x)) = translateWitt ℂ (embed2 x) + 1 ∧ translateWitt ℂ (Set.range (b • e ∘ c)) = translateWitt ℂ (embed2 c) + 1
def PairSpecializationDegreeBound : Prop := ForAllNonzeroPairs fun {ι κ _ _ _ _ _} x c => ∃ g ∉ selectRows x c, ∀ (k : Type) [Field k] [Algebra ℂ k] (x' : ι → k) (c' : κ → k), x' ≠ 0 → c' ≠ 0 → selectRows x c ≤ selectRows x' c' → g ∉ selectRows x' c' →
  translateWitt ℂ (embed2 x' ∪ embed2 c') + translateWitt ℂ (embed2 c) ≤ translateWitt ℂ (embed2 x ∪ embed2 c) + translateWitt ℂ (embed2 c') ∧ translateWitt ℂ (embed2 x' ∪ embed2 c') + translateWitt ℂ (embed2 x) ≤ translateWitt ℂ (embed2 x ∪ embed2 c) + translateWitt ℂ (embed2 x')
def SpecializationBoundDerivation : Prop := PrimeIdealAndTranscendenceProperties → BihomogeneousIdealProperties → PairSpecializationDegreeBound
def ProjectiveIterateProperties : Prop := ∀ d (C : HomogeneousConeEndomorphism d) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : C.κ → Ω), 2 ≤ d → y ≠ 0 → C.J ≤ defectIdeal ℂ y → C.J ≤ hFactorPos2 y ∧
  ∀ n, (∀ (σ : Ω ≃ₐ[ℂ] Ω) a (c : Ω), σ ∘ y = c • polynomialIterate2 C.F a y → ∃ c' : Ω, c' ≠ 0 ∧ ⇑(σ ^ n) ∘ y = c' • polynomialIterate2 C.F (a * n) y) ∧ polynomialIterate2 C.F n y ≠ 0 ∧ C.J ≤ defectIdeal ℂ (polynomialIterate2 C.F n y) ∧ IsAlgebraicallyClosedUnderAction (embed2 (polynomialIterate2 C.F n y)) (embed2 y) ∧ IsAlgebraicallyClosedUnderAction (embed2 y) (embed2 (polynomialIterate2 C.F n y)) ∧ ∀ a : Ω, polynomialIterate2 C.F n (a • y) = a ^ d ^ n • polynomialIterate2 C.F n y
def ProjectiveGenericPointCorrespondence : Prop := ∀ N, (∀ S : Set (Fin (N + 1) → ℂ), IsConeVariety S → ∀ o, (∃ y ∈ S, y o ≠ 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω),
    x o = 1 ∧ NonvanishingLocus x = S ∧ adjoin ℂ (Set.range x) = ⊤) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω), x ≠ 0 → IsConeVariety (NonvanishingLocus x) ∧ translateWitt ℂ (embed2 x) + 1 = dim (NonvanishingLocus x) ∧
  CoordIndex (hFactorPos2 x) (dim (NonvanishingLocus x)) ∧ (∀ P, P ∈ hFactorPos2 x ↔ ∀ y ∈ NonvanishingLocus x, eval y P = 0) ∧ (∀ S, IsConeVariety S → (∀ e (P : Place2 _), P.IsHomogeneous e → (aeval x P = 0 ↔ ∀ y ∈ S, eval y P = 0)) → NonvanishingLocus x = S) ∧
  (∀ d (f : ProjectiveEndomorphism ℂ N d) n, 2 ≤ d → f.map_mem2^[n] '' NonvanishingLocus x = NonvanishingLocus (polynomialIterate2 f.F n x)) ∧ ∀ o, x o = 1 → zeroLocus6 (defectIdeal ℂ x) = {y ∈ NonvanishingLocus x | y o = 1} ∧ ∀ T,
    (T ∈ gen (defectIdeal ℂ x) → NonvanishingLocus x ⊆ closure (co T)) ∧ (IsDenseIn (co T) (NonvanishingLocus x) ↔ ∃ᶠ y in gen (defectIdeal ℂ x), y ∈ co T)
def BiProjectiveGenericPointCorrespondence : Prop := ∀ N M, (∀ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ), BiProjectiveVariety Z → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω),
    x ≠ 0 ∧ c ≠ 0 ∧ biProjectiveLocus x c = Z) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω), x ≠ 0 → c ≠ 0 → BiProjectiveVariety (biProjectiveLocus x c) ∧
  translateWitt ℂ (embed2 x ∪ embed2 c) + 2 = dim (biProjectiveLocus x c) ∧ CoordIndex (selectRows x c) (dim (biProjectiveLocus x c)) ∧ (∀ P, P ∈ selectRows x c ↔ ∀ y ∈ biProjectiveLocus x c, eval y P = 0) ∧ (· ∘ Sum.inl) '' biProjectiveLocus x c = NonvanishingLocus x ∧ (· ∘ Sum.inr) '' biProjectiveLocus x c = NonvanishingLocus c
end Bound2.T
