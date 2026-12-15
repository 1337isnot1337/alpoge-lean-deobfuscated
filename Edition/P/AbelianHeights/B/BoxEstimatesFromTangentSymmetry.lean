/- Reading edition
Defines symmetry and compatibility conditions on partner pairings along tangent vectors
and coordinate derivations, and combines ideal relations with analytic compatibility to
obtain the box estimates.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces
public import P.Arithmetic.D.DerivationExtensionByLocalization

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta Matrix

namespace ConePolynomialData
variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {S : Type} [CommRing S]

def PartnerCompatible (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop :=
  ∀ a e e', 𝓗.relationPairing x a v e e' = 𝓗.relationPairing x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.relationPairing x a v e e' = x (.inl a) ^ 2 * 𝓗.relationPairing x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.relationPairing x a v e e' = ∑ j, 𝓗.coordinate8 x E₀ e j * 𝓗.relationPairing x a v (E₀ j) e'

end ConePolynomialData

namespace BoxEstimatesHold

def coordinateDerivation2 (g : ℕ) (t : ExtendedSymmetricIndex g) : Derivation ℂ (FunctionField3 g) (FunctionField3 g) :=
  ArithmeticCore.HeightUnderFieldExtension.Derivation.evalCoordinateRatio (ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1))

def ThetaRelations : Prop := ForAdmissibleConeData fun g _ _ T 𝓗 =>
  (∀ E₀ E : Fin g → 𝓗.E, 𝓗.D E₀ ^ g * 𝓗.D E -
      𝓗.D E₀ * (Matrix.of fun i j => 𝓗.D (Function.update E₀ j (E i))).det ∈ T.cone.I) ∧
  (∀ (E₀ : Fin g → 𝓗.E) i j, i ≠ j → 𝓗.D (Function.update E₀ j (E₀ i)) ∈ T.cone.I) ∧
  ∀ a e e', ∑ c, 𝓗.R a e e' c * X (.inl c) ∈ T.cone.I

def AnalyticPartnerCompatibility : Prop := ForAdmissibleConeData fun g _ _ T 𝓗 => ∀ t : ExtendedSymmetricIndex g,
  𝓗.PartnerCompatible (fun l => T.ρ (X l)) fun l => coordinateDerivation2 g t (T.ρ (X l))

def GenericTangentSpecialization : Prop := ForAdmissibleConeData fun g _ _ T 𝓗 =>
  (∀ t : ExtendedSymmetricIndex g, 𝓗.PartnerCompatible (fun l => T.ρ (X l)) fun l => coordinateDerivation2 g t (T.ρ (X l))) →
  ∀ (F : Type) [Field F] [CharZero F] (x : T.cone.θ ⊕ T.cone.η → F), 𝓗.InOpenLocus x →
    ∀ v, ConePolynomialData.IsConeTangent T.cone x v → 𝓗.PartnerCompatible x v

theorem tangent_criterion_of_generic_conditions (h₁ : ThetaRelations) (h₂ : AnalyticPartnerCompatibility) (h₃ : GenericTangentSpecialization) : BoxEstimatesHold := by
  intro g M s T R U hM hT hR hU
  obtain ⟨l₁, l₂, l₃⟩ := h₁ g M s T R U hM hT hR hU
  intro F _ _ x hx
  refine ⟨fun E₀ E => ?_, fun E₀ i j hij => ?_, fun a e e' => ?_, fun v hv => ?_⟩
  · have h := hx.1 _ (l₁ E₀ E)
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, AlgHom.map_det] at h
    exact h
  · exact hx.1 _ (l₂ E₀ i j hij)
  · have h := hx.1 _ (l₃ a e e')
    simpa [ConePolynomialData.relationPairing, map_sum] using h
  · exact h₃ g M s T R U hM hT hR hU (h₂ g M s T R U hM hT hR hU) F x hx v hv

end BoxEstimatesHold
end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
