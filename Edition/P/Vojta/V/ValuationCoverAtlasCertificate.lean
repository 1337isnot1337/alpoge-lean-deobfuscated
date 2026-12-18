/- Reading edition
Defines the existence of a checked polynomial certificate from a valuation-covering family
of Jacobian charts and its role in reducing atlas search.
-/

module
public import P.Vojta.E.EffectiveAtlasAndHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SchemeSetting2
open MvPolynomial

def AtlasCertificateOfValuationCover : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (ξ : ℕ → K) (W : MvPolynomial ℕ ℤ),
  W ∈ supported ℤ (Set.Iio (a + n + 1)) → aeval ξ W = 0 →
    (∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ξ f = 0 → W ∣ f) →
    (∀ κ : K, ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio (a + n)) ∧ p ∈ supported ℤ (Set.Iio (a + n + 1)) ∧
      aeval ξ D ≠ 0 ∧ aeval ξ D * κ = aeval ξ p) →
    ∀ (J : ℕ) (A : Fin J → JacobianChart (fun i : Fin a => ξ i) n), CoversValuations A →
      ∃ P : FactorAtlasCertificate, P.1.val X = W ∧ P.check a (a + n) = true

def AtlasCertificateReduction : Prop := SignedPolynomialCorrectness → AtlasCertificateOfValuationCover

def AtlasSearchOfCertificate : Prop := AtlasCertificateOfValuationCover → AtlasSearchReduction

end ArithmeticCore.V.SchemeSetting2
