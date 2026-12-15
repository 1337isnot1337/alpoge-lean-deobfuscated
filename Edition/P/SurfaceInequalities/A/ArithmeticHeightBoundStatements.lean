/- Reading edition
States the target propositions for curves over number fields. These cover the ranks of
spaces of pluricanonical sections, a characterization of nodal models, explicit height
bounds depending on genus and degree, and finiteness or existence statements for curves
with thick nodes.
-/

import P.SurfaceInequalities.P.PluricanonicalModelsAndNodes

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurveData IsLocalRing

def ForAllCurveBaseChanges (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (_ : SmoothCurveData F)
    (C' : SmoothCurveData E) {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : SmoothCurveData F)
    (C' : SmoothCurveData E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    IsBaseChange2 p → P C C' f i

def RankEq2 : Prop := ForAllCurveBaseChanges fun {_ E} _ _ _ _ _ C C' _ f i => IsAdaptedModel C' f i → 2 ≤ C.genus2 →
  finrank (𝓞 E) (integralDifferentialLattice C' f i 1) = C.genus2 ∧ ∀ m ≥ 2, finrank (𝓞 E) (integralDifferentialLattice C' f i m) = (2 * m - 1) * (C.genus2 - 1)

def FibreIdentities2 : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurveData E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsAdaptedModel C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode2 (Limits.pullback.snd f o) y 0

def BoundsWith2 (g d : ℕ) (ε A : ℝ) : Prop := ForAllCurveBaseChanges fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.genus2 = g →
  IsStable2 C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → integralDifferentialLattice C' f i 1) (ξ₂ : Fin n₂ → integralDifferentialLattice C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), IsFrame2 C' f i 1 ξ₁ s₁ t₁ → IsFrame2 C' f i 2 ξ₂ s₂ t₂ →
  κ = detDegree2 C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree2 C' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum2 f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | minNodeCount C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * minNodeCount C l)).toNat * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : minNodeCount C l ≠ 0), N l) + A ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : minNodeCount C l ≠ 0), (localNodeContribution C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : minNodeCount C l ≠ 0), ((2 * g + 1) / (g - 1) * localNodeContribution C l + ε) * N l + A

def AdmissibleBounds : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A, BoundsWith2 g d ε A

def FinitelyManyCurvesWithThickNodes : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurveData F), ∀ C : SmoothCurveData F, C.genus2 = g → (∀ l, minNodeCount C l ≠ 0 → HasModelWithThickNodes C l m) →
    ∃ j, C.IsIsomorphic (T j)

def PointedCurveExistence : Prop := ∀ m : ℕ, ∃ (C : SmoothCurveData ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus2 ∧ minNodeCount C l ≠ 0 ∧
  HasModelWithThickNodes C l m

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
