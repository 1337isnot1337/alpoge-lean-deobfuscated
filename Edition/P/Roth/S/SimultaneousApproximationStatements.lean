/- Reading edition
Defines approximation forms and rounded integer vectors, and four unproved propositions about them. ApproximationFormProductStatement asserts linear independence, a formsComplexity bound, and an exact evaluation product formula. RoundedVectorSupNormBound, RoundingDistanceLowerBound and OrthogonalRelationLogBound assert sup norm, rounding distance and orthogonal relation bounds. simultaneousApproximationConstant is only a natural number expression built from an arbitrary function. No bound using it is stated or proved here. Warning: the Bound names are proposition definitions, not proved bounds.
-/

module
public import P.Roth.L.LinearFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def approximationForms {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin (n + 1) → F :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons (α i) (-Pi.single i 1)

def roundedApproximationVector {F : Type} [Field F] {n : ℕ} (σ : F →+* ℝ) (α : Fin n → F) (q : ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons q fun i => round ((q : ℝ) * σ (α i))

def ApproximationFormProductStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ),
    LinearIndependent F (fun i => approximationForms α (id i)) ∧ formsComplexity (approximationForms α) ≤ formHeightWithDiscriminant α ∧
      ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (approximationForms α (id i) j) *
          (roundedApproximationVector σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, distanceToNearestInteger (q * σ (α i))

def RoundedVectorSupNormBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ), q ≠ 0 →
    intSupNorm (roundedApproximationVector σ α q) ≤ 2 * Real.exp ((Module.finrank ℚ F : ℝ) * formHeight2 α) * |(q : ℝ)|

def RoundingDistanceLowerBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 → ∀ i,
      Real.exp (-((Module.finrank ℚ F : ℝ) * (formHeight2 α + Real.log (2 * intSupNorm (roundedApproximationVector σ α q))))) ≤
        distanceToNearestInteger (q * σ (α i))

def OrthogonalRelationLogBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
    ∀ y : Fin (n + 1) → ℤ, y ≠ 0 → y ⬝ᵥ roundedApproximationVector σ α q = 0 →
      Real.log |(q : ℝ)| ≤ Real.log ((n : ℝ) + 1) + Real.log (intSupNorm y) +
        (Module.finrank ℚ F : ℝ) * (formHeight2 α + Real.log (((n : ℝ) + 1) * intSupNorm y))

def simultaneousApproximationConstant (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (1 + d) + n * d * (3 + d + ((n + 1) + A (n + 1) (n + 1) d (2 * t + 1) +
    d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1))))

end ArithmeticCore.Roth2.Subspace2
