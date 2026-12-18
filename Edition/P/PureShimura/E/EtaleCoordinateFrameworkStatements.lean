/- Reading edition
Defines étale coordinate systems over the integers and p‑adically complete lifts. States
propositions on Henselian and analytic lifting, pushouts, joins of étale subrings, Galois
actions preserving valuation rings, and finite étale criteria.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open MvPolynomial IsLocalRing

abbrev AlgNumbers := algebraicClosure ℚ ℂ
section
variable (p : ℕ) {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']
def IsEtaleCoordinates (t : Fin n → R) : Prop := (eval₂Hom (Int.castRingHom R) t).Etale
def EtaleCoordsWithDomainQuotient (t : Fin n → R) : Prop := IsEtaleCoordinates t ∧ IsDomain R ∧ IsDomain (R ⧸ Ideal.span {(p : R)})
abbrev fiberTranslationCentralizer (A : Type) [CommRing A] : Prop := IsAdicComplete (Ideal.span {(p : A)}) A
def tailComplementSum (ι : R →+* R') : Prop := IsRegular (p : R') ∧ fiberTranslationCentralizer p R' ∧ (∀ r, ∃ r₀, (p : R') ∣ r - ι r₀) ∧ ∀ r₀, (p : R') ∣ ι r₀ → (p : R) ∣ r₀
def DualCoordinates2 (d : Fin n → Derivation ℤ R R) (t : Fin n → R) : Prop := ∀ i j, d i (t j) = if i = j then 1 else 0
def IsTwistedDerivation (φ : R →+* R') (δ : R →+ R') : Prop := ∀ a b, δ (a * b) = φ a * δ b + δ a * φ b
def IsProductDecomp (V : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop := ∀ x, IsAlgebraic ℚ x → (σ x ∈ V ↔ x ∈ V)
def Support2 (V : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ V, IsAlgebraic ℚ x → V.valuation (σ x - x) < 1
def constantLift (F : Type) [Field F] [Algebra AlgNumbers F] (O : Subring ℂ) : Subring F := (O.comap (algebraMap AlgNumbers ℂ)).map (algebraMap AlgNumbers F)
end
def ForAllEtaleCoordinates (Q : ∀ {n : ℕ} {R : Type} [CommRing R], (Fin n → R) → Prop) : Prop := ∀ n (R : Type) [CommRing R] (t : Fin n → R), IsEtaleCoordinates t → Q t
def uniformOver (Q : ∀ (_ : ℕ) (_ : ValuationSubring ℂ) {n : ℕ} {R : Type} [CommRing R], (Fin n → R) → Prop) : Prop :=
  ∀ (p : ℕ) (V : ValuationSubring ℂ) n (R : Type) [CommRing R] (t : Fin n → R), p.Prime → V.valuation p < 1 → fiberTranslationCentralizer p V → EtaleCoordsWithDomainQuotient p t → Q p V t

def existsWeightZeroQuotient : Prop := ForAllEtaleCoordinates fun {_ R} _ t => (∃ d, DualCoordinates2 d t) ∧ ∀ d, DualCoordinates2 d t → (∀ i j a, d i (d j a) = d j (d i a)) ∧
  ∀ (A : Type) [CommRing A] (φ : R →+* A) δ, IsTwistedDerivation φ δ → ∀ a, δ a = ∑ j, δ (t j) * φ (d j a)
def EtaleCoordinateProperties : Prop := ForAllEtaleCoordinates fun {n R} _ t => IsNoetherianRing R ∧ Algebra.FiniteType ℤ R ∧ (∀ q : ℕ, 0 < q → IsRegular (q : R)) ∧
  (∀ (A : Type) [CommRing A] (φ : R →+* A), (IsEtaleCoordinates (φ ∘ t) ↔ φ.Etale) ∧ ∀ q : ℕ, φ.Etale → EtaleCoordsWithDomainQuotient q t → EtaleCoordsWithDomainQuotient q (φ ∘ t) →
    ∀ r, (q : A) ∣ φ r → (q : R) ∣ r) ∧ (IsDomain R → IsIntegrallyClosed R ∧
  ∀ d (t' : Fin n → R), DualCoordinates2 d t → IsUnit (Matrix.of fun i j => d i (t' j)) → IsEtaleCoordinates t')
def HolomorphicCoordinateHeightComparison : Prop := ForAllEtaleCoordinates fun {_ R} _ t => ∀ p : ℕ, p = 0 ∨ p.Prime → ∃ E : Finset R, (∀ h ∈ E, (p : R) ∣ h * h - h ∧
  EtaleCoordsWithDomainQuotient p (algebraMap R (Localization.Away h) ∘ t)) ∧ ∀ (k : Type) [CommRing k] [IsDomain k] (x : R →+* k), x p = 0 → ∃ h ∈ E, x h = 1
def LiftingStatement5 : Prop := ForAllEtaleCoordinates fun {_ R} _ t => ∀ (p : ℕ) (S R' A : Type) [CommRing S] [CommRing R'] [CommRing A] (ψ : S →+* R) (ψ' : S →+* R')
  (I : Ideal A) (ξ : R →+* A) (baseHom2 : R' →+* A), p.Prime → ψ'.Etale → I.IsPrime → (p : A) ∈ I → (∀ a ∈ I, IsUnit (1 + a)) →
    ξ.comp ψ = baseHom2.comp ψ' → ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* A), EtaleCoordsWithDomainQuotient p (η ∘ t) ∧
      η.comp ψ = η'.comp ψ' ∧ ζ.comp η = ξ ∧ ζ.comp η' = baseHom2 ∧ ∀ q, ∃ a ∈ η.range ⊔ η'.range, (p : Q) ∣ q - a
def UniversalLiftExists : Prop := ∀ (p n : ℕ) (R : Type) [CommRing R] (t : Fin n → R), p.Prime → EtaleCoordsWithDomainQuotient p t → (∃ (R' : Type) (_ : CommRing R') (ι : R →+* R'),
  tailComplementSum p ι) ∧ ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), tailComplementSum p ι → Function.Injective ι ∧ IsDomain R' ∧
    Function.Bijective (Ideal.quotientMap (Ideal.span {(p : R')}) ι (I := Ideal.span {(p : R)}) (by simp [Ideal.span_le])) ∧
    (∃ f : MvPolynomial (Fin n) (ZMod p) →+* R' ⧸ Ideal.span {(p : R')}, f.Etale ∧ ∀ i, f (X i) = Ideal.Quotient.mk _ (ι (t i))) ∧
    (∀ (A : Type) [CommRing A] (f : R →+* A), fiberTranslationCentralizer p A → ∃! f' : R' →+* A, f'.comp ι = f) ∧
    (∀ d : Derivation ℤ R R, ∃ d' : Derivation ℤ R' R', ∀ a, d' (ι a) = ι (d a)) ∧
    ∀ (A : Type) [CommRing A] (δ : R' →+ A), IsHausdorff (Ideal.span {(p : A)}) A → (∀ a, δ (ι a) = 0) → δ = 0
def ModularApproximation : Prop := ∀ (F : Type) [Field F] (P S S' : Subring F) (h : P ≤ S) (h' : P ≤ S'), IsNoetherianRing P → IsIntegrallyClosed P →
  (Subring.inclusion h).Etale → (Subring.inclusion h').Etale → (Subring.inclusion (le_sup_left : S ≤ S ⊔ S')).Etale ∧
  ∀ (R k : Type) [CommRing R] [IsDomain R] [Field k] (μ : S →+* R) (μ' : S' →+* R) (x : R →+* k) (ε : ↥(S ⊔ S') →+* k),
    Function.Injective μ → μ.comp (Subring.inclusion h) = μ'.comp (Subring.inclusion h') →
    x.comp μ = ε.comp (Subring.inclusion le_sup_left) → x.comp μ' = ε.comp (Subring.inclusion le_sup_right) →
    ∃ ν : ↥(S ⊔ S') →+* R, ν.comp (Subring.inclusion le_sup_left) = μ ∧ ν.comp (Subring.inclusion le_sup_right) = μ'
def HenselianLifting : Prop := ∀ (S R : Type) [CommRing S] [CommRing R] (φ : S →+* R), φ.Etale → (∀ (V : ValuationSubring ℂ) (ε : S →+* V)
  (x : R →+* ResidueField V), x.comp φ = (residue V).comp ε → ∃! x' : R →+* V, x'.comp φ = ε ∧ (residue V).comp x' = x) ∧
  ∀ (k : Type) [Field k] (ε : S →+* PowerSeries k) (x : R →+* k), x.comp φ = PowerSeries.constantCoeff.comp ε →
    ∃ x' : R →+* PowerSeries k, x'.comp φ = ε
def PeriodRepresentationOfChartBounds : Prop := ∀ (S ι : Type) [CommRing S] (R : ι → Type) [∀ i, CommRing (R i)] (φ : ∀ i, S →+* R i), (∀ i, (φ i).Etale) →
  (∀ i (r : R i) (q : Ideal (R i)), q.IsPrime → r ∉ q → ∃ b, φ i b ∉ q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k), x b ≠ 0 →
    ∃ y : R i →+* k, y.comp (φ i) = x ∧ y r ≠ 0) ∧ ∀ I : Ideal S,
  (∀ 𝔪 : Ideal S, 𝔪.IsMaximal → I ≤ 𝔪 → ∃ i, ∃ q : Ideal (R i), q.IsPrime ∧ q.comap (φ i) = 𝔪) → ∃ E : Finset ι,
    ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k), (∀ a ∈ I, x a = 0) → ∃ i ∈ E, ∃ y : R i →+* k, y.comp (φ i) = x
def SpecializationStatement2 : Prop := uniformOver fun p V {_ R} _ t => ∀ x : R →+* V, (∀ (Q : Type) [CommRing Q] (η : R →+* Q) r, EtaleCoordsWithDomainQuotient p (η ∘ t) → ¬ (p : Q) ∣ r →
    ∃ x' : Q →+* V, IsUnit (x' r) ∧ (∀ a, IsAlgebraic ℚ (x' a : ℂ)) ∧ ∀ a, IsAlgebraic ℤ a → x' (η a) = x a) ∧
  ∀ (R' : Type) [CommRing R'] (ι : R →+* R') (y y' : R' →+* V), tailComplementSum p ι → ∃ σ, IsProductDecomp V σ ∧ ∀ a, IsAlgebraic ℤ a → (y' a : ℂ) = σ (y a)
def ConstantsOfCompletion : Prop := uniformOver fun p V {_ R} _ t => ∀ (R' A : Type) [CommRing R'] [CommRing A] (ι : R →+* R') d (W : Subring V) (j : W →+* A),
  tailComplementSum p ι → DualCoordinates2 d (ι ∘ t) → fiberTranslationCentralizer p A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ (x : R' →+* V) r, (∀ i, d i r = 0) → x r ∈ W) →
  (∀ ζ : R' →+* A, ∃ x : R' →+* V, ∀ r, (∀ i, d i r = 0) → ∃ w : W, w.1 = x r ∧ ζ r = j w) ∧ ∀ x x' : R' →+* V,
    (∀ r, IsAlgebraic ℤ r → ∀ w w' : W, w.1 = x r → w'.1 = x' r → j w = j w') → ∀ r, IsAlgebraic ℤ r → x r = x' r
def AnalyticEtaleLifting : Prop := ∀ (S R : Type) [CommRing S] [CommRing R] (φ : S →+* R) (ε : ℂ → S →+* ℂ) (x : R →+* ℂ), φ.Etale → x.comp φ = ε 0 →
  (∀ᶠ z in nhds (0 : ℂ), ∀ a, DifferentiableAt ℂ (ε · a) z) → ∃ ξ : ℂ → R →+* ℂ, ξ 0 = x ∧
    ∀ᶠ z in nhds (0 : ℂ), (ξ z).comp φ = ε z ∧ ∀ a, DifferentiableAt ℂ (ξ · a) z
def IntegralModelExtension : Prop := ∀ (p : ℕ) (R Q : Type) [CommRing R] [IsDomain R] [CommRing Q] (μ : Localization.Away (p : R) →+* Q), IsRegular (p : R) →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → IsNoetherianRing (R ⧸ Ideal.span {(p : R)}) → μ.Etale → μ.Finite →
  ∃ (B : Subring Q) (ι : R →+* B), B.subtype.comp ι = μ.comp (algebraMap _ _) ∧ ι.Finite ∧ (Localization.awayMap ι p).Etale ∧
    IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧ IsLocalization.Away (p : B) Q
def boundedQuotientFamily : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 →
  (∀ a ∈ V, IsAlgebraic ℚ a → (∀ σ, IsProductDecomp V σ → σ a = a) → ∃ z : ℤ, (a - z) / p ∈ V) ∧ (∀ σ, Support2 V σ → IsProductDecomp V σ ∧ Support2 V σ.symm) ∧
  ∀ E : Finset ℂ, (∀ a ∈ E, IsAlgebraic ℚ a) → ((∀ a ∈ E, a ∈ V ∧ ∀ σ, Support2 V σ → σ a = a) → ∃ W : Subring ℂ, (Int.castRingHom W).Etale ∧
    W ≤ V.toSubring ⊓ (Subfield.closure E).toSubring ∧ ∀ a ∈ E, a ∈ W) ∧ ∃ q : ℕ, q.Coprime p ∧ ∀ σ, IsProductDecomp V σ →
      (∀ ω, ω ^ q = 1 → σ ω = ω) → ∃ τ, Support2 V τ ∧ ∀ a ∈ E, τ a = σ a
def FieldEnlargementBound : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ) (F : Type) [Field F] [Algebra AlgNumbers F] (P B : Subring F) (h : P ⊔ constantLift F V.toSubring ≤ B)
  n (t : Fin n → P) (G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B))) (E : Finset B), p.Prime → V.valuation p < 1 → IsEtaleCoordinates t →
  (Subring.inclusion h).Etale → (Subring.inclusion h).Finite → (∀ σ, Support2 V σ → ∃ Ψ, (σ, Ψ) ∈ G) →
  (∀ g ∈ G, IsProductDecomp V g.1 ∧ ∀ b : B, (b.1 ∈ P ∨ b ∈ E → g.2 b = b) ∧ (Support2 V g.1 → g.2 b - b ∈ (Ideal.span {(p : B)}).radical) ∧
    ∀ c c' : AlgNumbers, c'.1 = g.1 c → b.1 = algebraMap AlgNumbers F c → (g.2 b).1 = algebraMap AlgNumbers F c') →
  (∀ b, ∃ A : Finset AlgNumbers, ∀ g ∈ G, (∀ c ∈ A, g.1 c = c) → g.2 b = b) →
  ∃ (S : Subring F) (l : P ≤ S), (Subring.inclusion l).Etale ∧ S ⊔ constantLift F V.toSubring = B ∧
    ∀ b : B, (b ∈ E → b.1 ∈ S) ∧ (b.1 ∈ S → ∀ g ∈ G, g.2 b = b)
def PushoutProperties : Prop := ∀ (S R R' : Type) [CommRing S] [CommRing R] [CommRing R'] (ψ : S →+* R) (ψ' : S →+* R'), ∃ (Q : Type) (_ : CommRing Q)
  (η : R →+* Q) (η' : R' →+* Q), η.comp ψ = η'.comp ψ' ∧ η.range ⊔ η'.range = ⊤ ∧ (ψ'.Etale → η.Etale) ∧ (ψ'.Finite → η.Finite) ∧
    (∀ (A : Type) [CommRing A] (ξ : R →+* A) (baseHom2 : R' →+* A), ξ.comp ψ = baseHom2.comp ψ' → ∃ ζ : Q →+* A, ζ.comp η = ξ ∧ ζ.comp η' = baseHom2) ∧
    ∀ δ δ', IsTwistedDerivation η δ → IsTwistedDerivation η' δ' → (∀ a, δ (ψ a) = δ' (ψ' a)) → ∃ d : Derivation ℤ Q Q, (∀ a, d (η a) = δ a) ∧ ∀ a, d (η' a) = δ' a
def FiniteEtaleFromDerivations : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (P : Subring F) (Q : Type) [CommRing Q] (μ : P →+* Q) (pr : ι → Q →+* F) n
  (t : Fin n → P) (d : Fin n → Derivation ℤ F F) (N : ℕ) (k : Subfield F) (l : k.toSubring ≤ P), (eval₂Hom (Subring.inclusion l) t).Etale →
  (∀ i j, d i (t j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ k, d i a = 0) → (∀ b, (pr b).comp μ = P.subtype) →
  (∀ q, (∀ b, pr b q = 0) → q = 0) → (∀ i q, ∃ q', ∀ b, pr b q' = d i (pr b q)) →
  (∀ q, ∃ f : Polynomial P, f.Monic ∧ f.natDegree ≤ N ∧ f.eval₂ μ q = 0) → μ.Etale ∧ μ.Finite

end PureShimura2.extendLie
