/- Reading edition
Defines predicates for p-adic étale charts and localisation data, and packages the chart
lifting, comparison, Frobenius lifting and canonical height agreement assertions as
propositions to be proven elsewhere.
-/

import P.PureShimura.F.FrobeniusTransportMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.IsPrimrecBoundedIndex
open Matrix PureShimura2.LatticeModel
open Transfer4 (WeightedLieData)

section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieData n l) (μ : Fin l → ℤ) (Λ : FiniteGrowthAlgebra.AuxVar2 l) {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
def EtaleCoordinates3 (t : Fin m → R) : Prop := TorsionApproximation p R ∧ IsDomain (R ⧸ Ideal.span {(p : R)}) ∧
  ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧ ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)
def paddedTensor (η : R →+* S) (h : R) : Prop := TorsionApproximation p S ∧ IsUnit (η h) ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
  ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r
def HasBoundedAnnihilatingPolynomial (η : R →+* S) (s : S) : Prop := ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ η s = 0
def HasUnitMinor (a : LocalAlgebraicChart n m R) : Prop := ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (of fun i j => a.A i (e j).1).det
def FrameworkConditions {V : ValuationSubring ℂ} {r : ℕ} (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R) (x' : B →+* V) : Prop :=
  x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
end
def EtaleChartLiftingStatement : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), p.Prime → EtaleCoordinates3 p t → Prime (p : R) ∧ IsDomain R ∧
  IsIntegrallyClosed R ∧ EtaleIdentityChart p t ∧ (∃ φ : R →+* R, Lift p φ) ∧ ∀ (S : Type) [CommRing S] (η : R →+* S) h, paddedTensor p η h →
    EtaleCoordinates3 p (η ∘ t) ∧ Function.Injective η ∧ ∀ (A : Type) [CommRing A] (I : Ideal A) (x : R →+* A), IsAdicComplete I A → (p : A) ∈ I →
      IsUnit (x h) → ∃! x' : S →+* A, x'.comp η = x
def ForAllEtaleSetups (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : WeightedLieData n l) (_ : Fin l → ℤ) (_ : FiniteGrowthAlgebra.AuxVar2 l) {R S : Type} [CommRing R] [CommRing S],
    LocalAlgebraicChart n m R → LocalAlgebraicChart n m S → (R →+* S) → Prop) : Prop := ForAllLargePrimes fun p _ _ H μ Λ _ => ∀ m (R S : Type) [CommRing R] [CommRing S]
  (a : LocalAlgebraicChart _ m R) (b : LocalAlgebraicChart _ m S) η, FlatConnectionData p H Λ a → HasUnitMinor H μ Λ a → EtaleCoordinates3 p a.t → Q p H μ Λ a b η
def ResiduePowerLifting : Prop := ForAllEtaleSetups fun p _ _ _ H μ Λ R S _ _ a b η => ∀ h, b.withinBounds p H μ Λ → paddedTensor p η h →
  (∀ i, η (a.t i) = b.t i ∧ ∀ c, η (a.A i c) = b.A i c) → (∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : SquareMatrix _ R,
    p ^ (c + (∑ i, I i) / e) • jets H a (generated_app I) = (∏ i, (I i).factorial) • Q) ∧
  ((∀ i, HasBoundedAnnihilatingPolynomial η (b.φ (b.t i))) → (∀ i j, HasBoundedAnnihilatingPolynomial η (b.G i j)) → ∀ φ, Lift p φ → ∃ G φ', LocalAlgebraicChart.withinBounds p H μ Λ { a with φ := φ, G := G } ∧
    Lift p φ' ∧ φ'.comp η = η.comp φ ∧ IsLiftCompatible p H b φ' (.id S) (G.map η))
def ChartComparisonStatement : Prop := ForAllEtaleSetups fun p _ _ _ H μ Λ R S _ _ a b η => ∀ g, FlatConnectionData p H Λ b → HasUnitMinor H μ Λ b → EtaleCoordinates3 p b.t → isLatticeAutomorphism H Λ g → isWeightTriangular H μ g →
  (∀ i, isGaugeCompatible H b a (b.d i) (.id S) η g) → IsUnit (of fun i j => b.d i (η (a.t j))).det ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
    (∀ φ, Lift p φ → ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ) ∧ ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : S →+* V),
      IsHausdorff (Ideal.span {(p : V)}) V → (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x
def LiftingStatement4 : Prop := forAllBoundedCharts fun p _ _ _ H μ Λ R _ a A _ => (∀ m' (b : LocalAlgebraicChart _ m' A) (η : R →+* A) g G, b.withinBounds p H μ Λ →
    (∀ i, isGaugeCompatible H b a (b.d i) (.id A) η g) → IsLiftCompatible p H a b.φ η G → Intertwining2 b.φ b.G G g → ∀ (B : Type) [CommRing B] (ψ : B →+* B) x G₁ G₂,
      TorsionApproximation p B → Lift p ψ → IsLiftCompatible p H b ψ x G₁ → IsLiftCompatible p H a ψ (x.comp η) G₂ → Intertwining2 ψ G₁ G₂ (g.map x)) ∧
  (∀ (φ : A →+* A) x, x.comp a.φ = φ.comp x → IsLiftCompatible p H a φ x (a.G.map x)) ∧
  (∀ (φ : A →+* A) x G G' g, TorsionApproximation p A → Lift p φ → IsLiftCompatible p H a φ x G → HasIndexFactorization p H μ Λ G' → isLatticeAutomorphism H Λ g → isWeightTriangular H μ g → Intertwining2 φ G' G g →
    (isWeightTriangular H μ G ↔ isWeightTriangular H μ G') ∧ ∃ w : Aˣ, (p : A) ∣ weightOneMinor H μ G' - w * x (weightOneMinor H μ a.G)) ∧
  (isWeightTriangular H μ a.G → IsUnit (weightOneMinor H μ a.G)) ∧
  (IsUnit (weightOneMinor H μ a.G) → ∃! φ, Lift p φ ∧ ∃ G, IsLiftCompatible p H a φ (.id R) G ∧ isWeightTriangular H μ G)
def AnalyticCurveStatement : Prop := ∀ (p r : ℕ) (R B : Type) [CommRing R] [CommRing B] (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R)
  (V : ValuationSubring ℂ) (𝒳 : Set (R →+* V)), p.Prime → TorsionApproximation p R → Prime (p : R) → V.valuation p < 1 → ι.Finite → IsRegular (p : B) →
  (Localization.awayMap ι p).Etale → (∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) → (∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) →
  (∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ FrameworkConditions ι g i F₀ x') → ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S),
    TorsionApproximation p S → IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → FrameworkConditions ι g i F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F)

end PureShimura2.IsPrimrecBoundedIndex
