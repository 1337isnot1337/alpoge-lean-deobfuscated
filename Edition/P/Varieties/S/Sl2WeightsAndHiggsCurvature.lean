/- Reading edition
Defines sl2 weight spectra, spectral projectors and Higgs-type variation data, and states
derivative, frame, commutator and Gram-determinant curvature bounds culminating in a
Schwarz-type disc estimate.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework

noncomputable section

open Filter Topology Asymptotics Polynomial Metric
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

section Grading
variable {A : Type} [Ring A] [Algebra ℂ A]

def sl2Weight (n j : ℕ) : ℂ := (n : ℂ) - 2 * (j : ℂ)

def HasSl2Weights (n : ℕ) (T : A) : Prop := aeval T (Lagrange.nodal (Finset.range (n + 1)) (sl2Weight n)) = 0

def prob (n k : ℕ) (T : A) : A := aeval T (Lagrange.basis (Finset.range (n + 1)) (sl2Weight n) k)

def partialProjectorSum (n k : ℕ) (T : A) : A := ∑ j ∈ Finset.range k, prob n j T

def alternatingProjectorSum (n : ℕ) (T : A) : A := ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • prob n k T

def IsAdEigenvector (T X : A) (c : ℂ) : Prop := T * X - X * T = c • X

structure IsSl2Triple2 (L Λ h : A) : Prop where
  hBracket2 : L * Λ - Λ * L = h
  hL : IsAdEigenvector h L 2
  hΛ : IsAdEigenvector h Λ (-2)
  nil : IsNilpotent Λ

end Grading

def HolomorphicContDiff : Prop := ∀ (B F : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : B → F) (O : Set B), IsOpen O →
    DifferentiableOn ℂ f O → ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f O

def SpectralProjectorFacts : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (T : A),
  (∀ T' X : A, T' * X = X * T → (∀ k, prob n k T' * X = X * prob n k T) ∧ alternatingProjectorSum n T' * X = X * alternatingProjectorSum n T) ∧
  (∀ (R : A → A → Prop) (T' : A), R 1 1 → R T T' → (∀ x x' y y', R x x' → R y y' → R (x + y) (x' + y') ∧ R (x * y) (y' * x')) →
    (∀ (c : ℝ) x x', R x x' → R ((c : ℂ) • x) ((c : ℂ) • x')) → (∀ k, R (prob n k T) (prob n k T')) ∧ R (alternatingProjectorSum n T) (alternatingProjectorSum n T')) ∧
  (HasSl2Weights n T → (∀ j k, prob n j T * prob n k T = if j = k then prob n k T else 0) ∧ (∀ k, n < k → prob n k T = 0) ∧
    partialProjectorSum n (n + 1) T = 1 ∧ (∀ k, T * prob n k T = sl2Weight n k • prob n k T) ∧ alternatingProjectorSum n T * alternatingProjectorSum n T = 1 ∧
    (∀ k, alternatingProjectorSum n T * prob n k T = (-1 : ℂ) ^ k • prob n k T) ∧
    (∀ X, IsAdEigenvector T X (-2) → prob n 0 T * X = 0 ∧ (∀ k, prob n (k + 1) T * X = X * prob n k T) ∧ alternatingProjectorSum n T * X = -(X * alternatingProjectorSum n T)) ∧
    (∀ X, IsAdEigenvector T X 2 → X * prob n 0 T = 0 ∧ (∀ k, X * prob n (k + 1) T = prob n k T * X) ∧ alternatingProjectorSum n T * X = -(X * alternatingProjectorSum n T)) ∧
    (∀ l : List A, (∀ X ∈ l, IsAdEigenvector T X (-2)) → n < l.length → l.prod = 0)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) (k : ℕ) (v : V), k ≤ n →
    ρ T v = sl2Weight n k • v → (∀ j, j ≤ n → ρ (prob n j T) v = if j = k then v else 0) ∧ ρ (alternatingProjectorSum n T) v = (-1 : ℂ) ^ k • v

def Sl2LowWeightVanishing : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (L Λ h X : A) (m : ℕ), IsSl2Triple2 L Λ h → Commute L X →
  IsAdEigenvector h X (-((m : ℂ) + 1)) → X = 0

section Period
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure Sl2VariationDatum {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A)
    (θ' : B → B →ₗ⋆[ℂ] A) : Prop where
  isOpen : IsOpen O
  hasSl2Weights_sumNumberOp : ∀ t ∈ O, HasSl2Weights n (N t)
  wt : ∀ t ∈ O, ∀ v, IsAdEigenvector (N t) (θ t v) (-2) ∧ IsAdEigenvector (N t) (θ' t v) 2
  deriv : ∀ s ∈ O, (fun t => N t - N s - (2 : ℂ) • (θ s (t - s) + θ' s (t - s))) =o[𝓝 s] fun t => t - s

structure ConjugatedSl2VariationDatum {A : Type} [Ring A] [Algebra ℂ A] [Star A] (small : (B → A) → B → Prop) (n : ℕ) (O : Set B) (N : B → A)
    (θ : B → B →ₗ[ℂ] A) (U U' : B → A) : Prop where
  isOpen : IsOpen O
  hasSl2Weights_sumNumberOp : ∀ t ∈ O, HasSl2Weights n (N t) ∧ star (N t) = N t
  wt : ∀ t ∈ O, ∀ v, IsAdEigenvector (N t) (θ t v) (-2)
  inv : ∀ t ∈ O, U t * U' t = 1 ∧ U' t * U t = 1
  flat : ∀ s ∈ O, ∀ t ∈ O, star (U' t) * alternatingProjectorSum n (N t) * U' t = star (U' s) * alternatingProjectorSum n (N s) * U' s
  deriv : ∀ s ∈ O, small (fun t => U t * N t * U' t - U s * N s * U' s -
    (2 : ℂ) • (U s * (θ s (t - s) - star (θ s (t - s))) * U' s)) s

def VanishesToFirstOrder {A : Type} [Norm A] (f : B → A) (s : B) : Prop := f =o[𝓝 s] fun t => t - s
def matrixIsLittleO {r : ℕ} (f : B → Matrix (Fin r) (Fin r) ℂ) (s : B) : Prop := ∀ i j, (fun t => f t i j) =o[𝓝 s] fun t => t - s

def IsHolomorphicNear {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : B → F) (s : B) : Prop := ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t

structure FormMatrixRepresentation (n r : ℕ) (O : Set B) (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) : Prop where
  isOpen : IsOpen O
  comm : ∀ t ∈ O, ∀ v w, Commute (θ t v) (θ t w)
  nil : ∀ t ∈ O, ∀ l : List B, n < l.length → (l.map (θ t)).prod = 0
  hasSl2Weights_sumNumberOp : ∀ t ∈ O, ∃ N, HasSl2Weights n N ∧ Nᴴ = N ∧ ∀ v, IsAdEigenvector N (θ t v) (-2)
  frame : ∀ s ∈ O, ∃ (C : ℝ) (A Y : B → Matrix (Fin r) (Fin r) ℂ), 0 ≤ C ∧ A s = 1 ∧ Y s = 1 ∧
    (∀ᶠ t in 𝓝 s, IsApproximateDualMatrixPair (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3)) ∧
    (∀ v i j, IsHolomorphicNear (fun t => ((Y t)ᴴ * θ t v * A t) i j) s) ∧ ∀ Ω ∈ 𝓗 s, IsHolomorphicNear (fun t => (Y t)ᴴ *ᵥ Ω t) s

inductive GeneralPosition2 {r : ℕ} (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) (s : B) :
    (B → Fin r → ℂ) → Prop
  | base (Ω) : Ω ∈ 𝓗 s → GeneralPosition2 θ 𝓗 s Ω
  | field (x) (v : B) : GeneralPosition2 θ 𝓗 s x → GeneralPosition2 θ 𝓗 s fun t => θ t v *ᵥ x t
  | add (x y) : GeneralPosition2 θ 𝓗 s x → GeneralPosition2 θ 𝓗 s y → GeneralPosition2 θ 𝓗 s (x + y)
  | smul (x) (f : B → ℂ) : IsHolomorphicNear f s → GeneralPosition2 θ 𝓗 s x → GeneralPosition2 θ 𝓗 s fun t => f t • x t

end Period

def forallBases (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], Prop) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], p B

def FiltrationProjectorDeriv : Prop := forallBases fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), Sl2VariationDatum n O N θ θ' → ∀ k, ∀ s ∈ O,
    VanishesToFirstOrder (fun t => partialProjectorSum n k (N t) - partialProjectorSum n k (N s) - ((1 - partialProjectorSum n k (N s)) * θ s (t - s) * partialProjectorSum n k (N s) +
      partialProjectorSum n k (N s) * θ' s (t - s) * (1 - partialProjectorSum n k (N s)))) s

def ProjectorHolomorphicFrame : Prop := forallBases fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (O : Set B) (P : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), IsOpen O → (∀ t ∈ O, P t * P t = P t) →
  (∀ s ∈ O, VanishesToFirstOrder (fun t => P t - P s - ((1 - P s) * θ s (t - s) * P s + P s * θ' s (t - s) * (1 - P s))) s) →
    ∀ s ∈ O, ∃ G : B → A, G s = P s ∧ (∀ v, fderiv ℂ G s v = (1 - P s) * θ s v * P s) ∧
      ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G t ∧ G t * P t = P t ∧ P t * G t = G t ∧ P s * G t = P s ∧ G t * P s = G t ∧
        ∀ v, (1 - P t) * fderiv ℂ G t v = (1 - P t) * θ t v * G t

def AdaptedFrameExistence : Prop := forallBases fun B _ _ _ => ∀ (A : Type) [CStarAlgebra A] (n : ℕ) (O : Set B) (N : B → A)
  (θ : B → B →ₗ[ℂ] A) (U U' : B → A), ConjugatedSl2VariationDatum VanishesToFirstOrder n O N θ U U' → ∀ s ∈ O, ∃ (C : ℝ) (X Y : B → A),
    0 ≤ C ∧ X s = 1 ∧ Y s = 1 ∧ (∀ v, IsHolomorphicNear (fun t => star (Y t) * θ t v * X t) s) ∧
    ∀ᶠ t in 𝓝 s, star (Y t) * X t = 1 ∧ star (Y t) * prob n 0 (N t) = prob n 0 (N s) * U' s * U t * prob n 0 (N t) ∧
      ‖star (X t) * X t - (1 + θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3 ∧
      ‖star (Y t) * Y t - (1 - θ s (t - s) * star (θ s (t - s)) + star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3

def HiggsFieldCommute : Prop := forallBases fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), Sl2VariationDatum n O N θ θ' → ∀ s ∈ O, ∀ v w,
    Commute (θ s v) (θ s w)

def HodgeBundleStructure : Prop := forallBases fun B _ _ _ => ∀ (n r : ℕ) (O : Set B) (N : B → Matrix (Fin r) (Fin r) ℂ)
  (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (U U' : B → Matrix (Fin r) (Fin r) ℂ), ConjugatedSl2VariationDatum matrixIsLittleO n O N θ U U' →
    FormMatrixRepresentation n r O θ fun s => {Ω | (∀ᶠ t in 𝓝 s, N t *ᵥ Ω t = (n : ℂ) • Ω t) ∧ IsHolomorphicNear (fun t => U t *ᵥ Ω t) s}

def forallVariationData (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (_n r : ℕ) (domain3 : Set B)
    (coordSum : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (localSections2 : B → Set (B → Fin r → ℂ)), Prop) : Prop :=
  forallBases fun B _ _ _ => ∀ n r O θ 𝓗, FormMatrixRepresentation n r O θ 𝓗 → p B n r O θ 𝓗

abbrev ev {r : ℕ} (x : Fin r → ℂ) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 x

def GeneratedSheafContinuity : Prop := forallVariationData fun _ _ _ _ n r O θ 𝓗 => FormMatrixRepresentation n r O θ (fun s => {x | GeneralPosition2 θ 𝓗 s x}) ∧ ∀ s ∈ O,
  (∀ v w, ContinuousAt (fun t => ⟪exists_bounded_bezout_coefficients (θ t v), exists_bounded_bezout_coefficients (θ t w)⟫_ℂ) s) ∧
    ∀ x ∈ 𝓗 s, ∀ y ∈ 𝓗 s, ContinuousAt (fun t => ⟪ev (x t), ev (y t)⟫_ℂ) s

def GramDetPluriLower : Prop := forallVariationData fun B _ _ _ _ r O θ 𝓗 => ∀ (p : ℕ) (Φ : ℂ → B) (t₀ : ℂ) (x : Fin p → B → Fin r → ℂ),
  AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, x a ∈ 𝓗 (Φ t₀) ∧ ∀ v, θ (Φ t₀) v *ᵥ x a (Φ t₀) = 0) →
  0 < gramDet (fun a => ev (x a (Φ t₀))) → HasLogSupport (fun t => gramDet fun a => ev (x a (Φ t))) t₀ 0

def NilpotentCommutatorBound : Prop := ∀ (n r p : ℕ) (N T : Matrix (Fin r) (Fin r) ℂ) (Y : Fin p → Matrix (Fin r) (Fin r) ℂ), HasSl2Weights n N →
  Nᴴ = N → IsAdEigenvector N T (-2) → Orthonormal ℂ (fun a => exists_bounded_bezout_coefficients (Y a)) → exists_bounded_bezout_coefficients T ∈ Submodule.span ℂ (Set.range fun a => exists_bounded_bezout_coefficients (Y a)) →
    4 / ((n : ℝ) + 1) ^ 2 * (‖exists_bounded_bezout_coefficients T‖ ^ 2 / r) ≤ ∑ a, ‖exists_bounded_bezout_coefficients (Tᴴ * Y a - Y a * Tᴴ)‖ ^ 2

def GramDetCurvatureBound : Prop := forallVariationData fun B _ _ _ n r O θ _ =>
  ∀ (p : ℕ) (Φ : ℂ → B) (ξ : Fin p → ℂ → B) (t₀ : ℂ), AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, AnalyticAt ℂ (ξ a) t₀) →
    0 < gramDet (fun a => exists_bounded_bezout_coefficients (θ (Φ t₀) (ξ a t₀))) →
      HasLogSupport (fun t => gramDet fun a => exists_bounded_bezout_coefficients (θ (Φ t) (ξ a t))) t₀ 0 ∧
      (θ (Φ t₀) (deriv Φ t₀) ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        HasLogSupport (fun t => gramDet fun a => exists_bounded_bezout_coefficients (θ (Φ t) (ξ a t))) t₀
          (4 / ((n : ℝ) + 1) ^ 2 * (‖exists_bounded_bezout_coefficients (θ (Φ t₀) (deriv Φ t₀))‖ ^ 2 / r)))

def HiggsSchwarzBound : Prop := forallVariationData fun B _ _ _ n r O θ _ =>
  ∀ (Φ : ℂ → B) (t₀ t : ℂ) (R : ℝ), DifferentiableOn ℂ Φ (ball t₀ R) → Set.MapsTo Φ (ball t₀ R) O → t ∈ ball t₀ R →
    4 / ((n : ℝ) + 1) ^ 2 * (‖exists_bounded_bezout_coefficients (θ (Φ t) (deriv Φ t))‖ ^ 2 / r) ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

end ProjectiveVarieties2.OperatorModel
