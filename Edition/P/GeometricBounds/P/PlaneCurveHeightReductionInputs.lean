/- Reading edition
Defines discriminant estimates, Laurent branch constructions, reduction criteria, and the
implications transferring pointed curve height bounds to homogeneous plane curves.
-/

import P.GeometricBounds.P.PlaneCurveHeightStatements
import P.GeometricBounds.G.GenusSystemsAndPointHeightBounds

noncomputable section

open NumberField MvPolynomial Matrix MeasureTheory
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open Genus2

variable {R : Type} [CommRing R]

abbrev CoordDual (R : Type) [CommRing R] : Type := MvPolynomial (Fin 3) R

def genus2 (δ : ℕ) : ℕ := (δ - 1).choose 2

def coeffInvariant (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : CoordDual R) : R := aeval (fun m => G.coeff m) Δ

def evalGradient {A : Type} [CommRing A] [Algebra R A] (G : CoordDual R) (x : Fin 3 → A) (i : Fin 3) : A := aeval x (pderiv i G)

def IsPlaneDiscriminant (δ : ℕ) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : Prop := Δ.IsHomogeneous (3 * (δ - 1) ^ 2) ∧
  ∑ m ∈ Δ.support, (Δ.coeff m).natAbs ≤ 2 ^ (3 * δ) ^ 5 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (G : CoordDual L),
    G.IsHomogeneous δ → (coeffInvariant Δ G = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), evalGradient G x = 0)

def IsNodal2 (G : CoordDual R) : Prop := ∀ (L : Type) [Field L] [Algebra R L] (x y : Fin 3 → L) (i : Fin 3), x i ≠ 0 → y i = 0 →
  aeval x G = 0 → evalGradient G x = 0 → (∀ j ≠ i, ∑ k, aeval x (pderiv k (pderiv j G)) * y k = 0) → y = 0

def IsLaurentParametrization2 (G : CoordDual R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩) (ρ : R⸨X⸩) : Prop := aeval X G = 0 ∧
  (∀ i, (X i).coeff 0 = x i ∧ ∀ n < 0, (X i).coeff n = 0) ∧ (∀ n < 0, ρ.coeff n = 0) ∧ IsUnit (ρ.coeff 0) ∧
    X ⨯₃ (fun i => LaurentSeries.derivative R (X i)) = ρ • evalGradient G X

def HasLocalRepresentation (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : Prop := ∀ l : Fin 3 → R, ∑ i, l i * (X i).coeff 0 = 0 →
  ∃ (n : ℕ) (H : CoordDual R), H.IsHomogeneous n ∧ y * (∑ i, l i • X i) ^ n = aeval X H

def regularSubalgebra3 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ := Algebra.adjoin R {y | HasLocalRepresentation X y}

def IsNormalizedPlaneBranch (δ : ℕ) (G : CoordDual R) (X : Fin 3 → R⸨X⸩) : Prop := G.IsHomogeneous δ ∧ DefinesSmoothPlaneCurve G ∧
  G.coeff (Finsupp.single 2 δ) = 1 ∧ X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ ∃ ρ, IsLaurentParametrization2 G ![0, 1, 0] X ρ

def PlaneIntersectionAndSyzygies : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L],
  (∀ (a b : ℕ) (G H : CoordDual L), 0 < a → 0 < b → G.IsHomogeneous a → H.IsHomogeneous b →
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0) ∧
  ∀ (m : ℕ) (F q : Fin 3 → CoordDual L), (∀ i, (F i).IsHomogeneous m) → (∀ x, (∀ i, eval x (F i) = 0) → x = 0) →
    (∀ i, (q i).totalDegree < m) → ∑ i, q i * F i = 0 → q = 0

def DeterminantIdealProperty : Prop := ∀ (L : Type) [Field L] (A : Matrix (Fin 3) (Fin 3) (CoordDual L)),
  (∀ A', A' *ᵥ X = A *ᵥ X → A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X))) ∧
    ∀ e : ℕ, (∀ i, X i ^ e ∈ Ideal.span (Set.range (A *ᵥ X))) → A.det ∉ Ideal.span (Set.range (A *ᵥ X))

def DiscriminantExists : Prop := ∀ δ, 2 ≤ δ → ∃ Δ, IsPlaneDiscriminant δ Δ

def DiscriminantIdealSquareCriterion : Prop := ∀ δ Δ, 3 ≤ δ → IsPlaneDiscriminant δ Δ → ∀ (R : Type) [CommRing R] (G : CoordDual R) (x : Fin 3 → R) (i : Fin 3)
  (I : Ideal R), G.IsHomogeneous δ → x i = 1 → (∀ j, evalGradient G x j ∈ I) → (eval x G = 0 → coeffInvariant Δ G ∈ I ^ 2) ∧
    ∀ (y : Fin 3 → R) (k : Fin 3), eval x G ∈ I → y i = 0 → y k = 1 →
      (∀ j ≠ i, ∑ k, eval x (pderiv k (pderiv j G)) * y k ∈ I) → coeffInvariant Δ G ∈ I ^ 2

def DiscriminantCoeffBound : Prop := ∀ δ Δ, 3 ≤ δ → IsPlaneDiscriminant δ Δ → ∀ (G : CoordDual ℂ) (x : Fin 3 → ℂ), G.IsHomogeneous δ →
  (∀ m, ‖G.coeff m‖ ≤ 1) → ‖coeffInvariant Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 ∧
    (‖x‖ = 1 → eval x G = 0 → ‖coeffInvariant Δ G‖ ≤ 2 ^ (3 * δ) ^ 7 * ‖evalGradient G x‖ ^ 2)

def NodalReductionOfDiscriminant : Prop := ∀ δ Δ, 3 ≤ δ → IsPlaneDiscriminant δ Δ → ∀ (O : Type) [CommRing O] [IsLocalRing O]
  [Finite (IsLocalRing.ResidueField O)] (G : CoordDual O), G.IsHomogeneous δ →
    coeffInvariant Δ G ∉ IsLocalRing.maximalIdeal O ^ 2 → IsNodal2 (map (IsLocalRing.residue O) G)

def BranchDifferentialIntegrality : Prop := ∀ δ Δ, 3 ≤ δ → IsPlaneDiscriminant δ Δ → ∀ (O E : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (G : CoordDual O) (x : Fin 3 → E)
  (X : Fin 3 → E⸨X⸩) (ρ c : E⸨X⸩) (i : Fin 3), G.IsHomogeneous δ → coeffInvariant Δ G ≠ 0 → x ≠ 0 →
  IsLaurentParametrization2 (map (algebraMap O E) G) x X ρ → c ≠ 0 → (∀ j, SupportedIn (algebraMap O E).range (c * X j)) →
    (x i ^ (δ - 3) * ρ.coeff 0) ^ 2 * algebraMap O E (coeffInvariant Δ G) ∈ (algebraMap O E).range ∧
      (IsNodal2 (map (IsLocalRing.residue O) G) → x i ^ (δ - 3) * ρ.coeff 0 ∈ (algebraMap O E).range)

def CurveAreaBound : Prop := ∀ (δ : ℕ) (G : CoordDual ℂ) (U : Set ℂ) (X : ℂ → Fin 3 → ℂ), 2 ≤ δ → G.IsHomogeneous δ → DefinesSmoothPlaneCurve G →
  IsOpen U → DifferentiableOn ℂ X U → (∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') →
    ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤ 100 * δ

def ComplexBranchDifferentialBound : Prop := ∀ (δ a n : ℕ) (G H H' : CoordDual ℂ) (x : Fin 3 → ℂ) (X : Fin 3 → ℂ⸨X⸩) (ρ c y z : ℂ⸨X⸩) (m : ℝ),
  3 ≤ δ → G.IsHomogeneous δ → DefinesSmoothPlaneCurve G → x ≠ 0 → IsLaurentParametrization2 G x X ρ → IsMonicPole a y → IsMonicPole (a + 1) z →
  SupportedIn {w | ‖w‖ ≤ 1} y → SupportedIn {w | ‖w‖ ≤ 1} z → c ≠ 0 → (∀ j, c * X j ∈ Algebra.adjoin ℂ {y, z}) →
  H.IsHomogeneous n → H'.IsHomogeneous n → aeval X H' ≠ 0 → y * aeval X H' = z * aeval X H →
  (∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖evalGradient G w‖) → ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ * m ≤ 10 ^ 4 * δ

def LaurentBranchProperties : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : CoordDual R), G.IsHomogeneous δ →
  (eval ![0, 1, 0] G = 0 → IsUnit (evalGradient G (![0, 1, 0] : Fin 3 → R) 2) →
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ IsLaurentParametrization2 G ![0, 1, 0] X ρ) ∧ ∀ x X ρ, IsLaurentParametrization2 G x X ρ →
  (∀ y, y ∈ regularSubalgebra3 X ↔ HasLocalRepresentation X y) ∧
  (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsLaurentParametrization2 (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ)) ∧
  (∀ μ Φ, IsLeadingScaledAuto μ Φ → (regularSubalgebra3 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = regularSubalgebra3 (Φ ∘ X) ∧
    ∃ ρ', IsLaurentParametrization2 G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0) ∧
  (∀ (M : GL (Fin 3) R) (c : Rˣ) (G' : CoordDual R), G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G' →
    regularSubalgebra3 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = regularSubalgebra3 X ∧
      ∃ ρ', IsLaurentParametrization2 G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ') ∧
  (IsField R → x ≠ 0 → evalGradient G x ≠ 0 → ∀ X' ρ', IsLaurentParametrization2 G x X' ρ' →
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), IsLeadingScaledAuto μ Φ ∧ (regularSubalgebra3 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = regularSubalgebra3 X')

def LocalPlaneBranchNormalization : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsLocalRing O] (G : CoordDual O) (x : Fin 3 → O),
  G.IsHomogeneous δ → DefinesSmoothPlaneCurve G → eval x G = 0 → (∃ i, IsUnit (x i)) → IsUnit ((δ + 2).factorial : O) →
    ∃ (M : GL (Fin 3) O) (c : Oˣ) (X : Fin 3 → O⸨X⸩), M.1 *ᵥ ![0, 1, 0] = x ∧
      IsNormalizedPlaneBranch δ (C (c : O) * aeval (M.1.map C *ᵥ MvPolynomial.X) G) X

def DivisibilityOfBranchVanishing : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] [IsDomain R] (G : CoordDual R) X, IsNormalizedPlaneBranch δ G X →
  ∀ n (H : CoordDual R), H.IsHomogeneous n → aeval X H = 0 → G ∣ H

def RegularFunctionBasisExists : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : CoordDual R) X, IsNormalizedPlaneBranch δ G X → ∃ θ : ℕ → Fin (genus2 δ) → R,
  ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'),
    (∀ c : ℕ →₀ R', (c.sum fun n a => a • (φ ∘ θ n)) = 0 ↔
      ∃ y ∈ regularSubalgebra3 fun i => (X i).map φ, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) ∧
    (∀ y ∈ regularSubalgebra3 fun i => (X i).map φ, (∀ n ≤ 0, y.coeff n = 0) → y = 0) ∧
    (IsField R' → Submodule.span R' (Set.range fun n => φ ∘ θ n) = ⊤)

def PlaneModel2 : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (G : CoordDual O) X, IsNormalizedPlaneBranch δ G X →
  ∃ D : SaturatedFiltration O (genus2 δ), D.IsStandard ∧ ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
    (D.map φ).ring = regularSubalgebra3 fun i => (X i).map φ

def BranchNormalityAndDenominators : Prop := ∀ (δ : ℕ) (L : Type) [Field L] (G : CoordDual L) X, IsNormalizedPlaneBranch δ G X →
  (IsAlgClosed L → IsIntegrallyClosed (regularSubalgebra3 X)) ∧ ∃ c ≠ (0 : L⸨X⸩), ∀ i, c * X i ∈ regularSubalgebra3 X

def SmoothnessOfNormalFiltration : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (g : ℕ) (D : SaturatedFiltration R g), 0 < g →
  IsUnit (small g : R) → D.IsStandard → D.DetectsGeometricGoodReduction (fun _ : Unit => 1) → Algebra.Smooth R D.ring

def GoodReductionOfNormalFiltration : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : FinitePlace F)
  (O : Subring F) (D : SaturatedFiltration O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), 0 < g → (∀ a, a ∈ O ↔ w a ≤ 1) → w (small g) = 1 → D.IsStandard →
  D.DetectsGeometricGoodReduction (fun _ : Unit => 1) → IsLeadingScaledAuto μ Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring → HasSmoothIntegralModel g A w.1

def GlobalLaurentParametrization : Prop := ∀ δ Δ, 3 ≤ δ → IsPlaneDiscriminant δ Δ → ∀ (F : Type) [Field F] [NumberField F] (G : CoordDual F)
  (x : Fin 3 → F), G.IsHomogeneous δ → DefinesSmoothPlaneCurve G → eval x G = 0 → x ≠ 0 → ∃ X ρ, IsLaurentParametrization2 G x X ρ ∧
    IsPointedCurve2 (genus2 δ) (regularSubalgebra3 X) ∧ (∀ (w : FinitePlace F) (a : F), w (small (genus2 δ)) = 1 →
      (∀ m, w (a * G.coeff m) ≤ 1) → w (coeffInvariant Δ (C a * G)) = 1 → HasSmoothIntegralModel (genus2 δ) (regularSubalgebra3 X) w.1) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (v : AbsoluteValue E ℝ) (ι : regularSubalgebra3 X →ₐ[F] E⸨X⸩) μ, IsSmoothFormDisk (genus2 δ) v ι μ →
      ∃ (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩) (n : ℕ) (H H' : CoordDual E),
        IsLaurentParametrization2 (map (algebraMap F E) G) (algebraMap F E ∘ x) X' ρ' ∧ ρ'.coeff 0 = μ * algebraMap F E (ρ.coeff 0) ∧
        IsMonicPole (2 * genus2 δ) y ∧ IsMonicPole (2 * genus2 δ + 1) z ∧ SupportedIn {w | v w ≤ 1} y ∧ SupportedIn {w | v w ≤ 1} z ∧ c ≠ 0 ∧
        (∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) ∧ H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X' H' ≠ 0 ∧
        y * aeval X' H' = z * aeval X' H

def PlaneHeightOfPointHeight : Prop := ∀ (δ r : ℕ) (ε B : ℝ), 3 ≤ δ → 0 ≤ ε → ε ≤ 1 → PointHeightAt2 (genus2 δ) r ε B →
  PlaneCurveHeightBound δ r (3 * (δ - 1) ^ 2 * ε) (max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (genus2 δ)))

def ExplicitBoundsAndTwoVarietyInputs : Prop := AckermannPointHeightBound → ExplicitPlaneCurveBound ∧ HigherGenusPlanePointHeight

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
