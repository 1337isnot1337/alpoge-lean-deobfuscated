/- Reading edition
States that for an integral model over a nontrivial valuation ring, pluriforms built from
a transcendental coordinate are integral and logarithmic exactly when the corresponding
functions are regular on every nodal chart.
-/

import P.SurfaceInequalities.A.AmpleSingularMassVariants

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open CategoryTheory AlgebraicGeometry NumberField KaehlerDifferential SmoothCurveData

def LogPluriformCriterion : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (v : AbsoluteValue F ℝ)
  (O : ValuationSubring F) (ν : ℕ) (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ →
  (∀ a, a ∈ O ↔ v a ≤ 1) → IsBoundedNodalModel C O ν t i → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants2 t a) = algebraMap F C.field a) ∧ ∀ (U : 𝒳 → 𝒳.Opens) (θ : 𝒳 → Ω[𝒳.functionField⁄Base t])
      (x : 𝒳.functionField), (∀ y, y ∈ U y ∧ IsNodalChart2 t (U y) (θ y)) → Transcendental F (e x) →
        ∃ u : 𝒳 → 𝒳.functionField, (∀ y, θ y ≠ 0 ∧ D (Base t) _ x = u y • θ y) ∧ ∀ (m : ℕ) (s : 𝒳.functionField),
          e s • power2 F m (D F _ (e x)) ∈ C.pluriforms2 ∅ m ∧ IsLogarithmic2 (e s • power2 F m (D F _ (e x))) v ↔
            ∀ y, s * u y ^ m ∈ regularFunctions (U y)

end ArithmeticCore.BogomolovMiyaokaYauTheory
