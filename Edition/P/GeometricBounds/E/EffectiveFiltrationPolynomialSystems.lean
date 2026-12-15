/- Reading edition
Defines weighted polynomial relations, recursive filtration constructions and seminorm
bounds, together with bounded polynomial presentations for forms, discriminants and
changes of coordinates.
-/

import P.GeometricBounds.G.GenusSystemsAndPointHeightBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ex (s : ℕ) : ℕ := (s + 2) ^ (s + 2)

def HasBoundedCoeffs (ν : RingSeminorm R) (s : ℕ) (y : R⸨X⸩) : Prop :=
  (∀ n < -(s : ℤ), y.coeff n = 0) ∧ ∀ w : ℕ, ν (y.coeff ((w : ℤ) - s)) ≤ 2 ^ (s * (w + 1))

def HasWeightedLeadingTerms (a b : ℕ) (F : MvPolynomial (Fin 2) R) : Prop := ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def IsSemigroupRelation (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := HasWeightedLeadingTerms a b F ∧
  ∀ i j : ℕ, (aeval ![y, z] F).coeff (-(i * a + j * b : ℕ) : ℤ) = 0

structure SaturatedFiltration.IsRecursivelyGenerated (C : SaturatedFiltration R g) : Prop where
  base : C.f 0 = 1 ∧ (∀ j ∈ C.order_nonpos_and_gap_encard_eq, C.f j = 0) ∧ C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1
  chain : ∀ j ∈ Set.Icc (2 * g) (4 * g), IsMonicPole (j + 1) (C.f (j + 1)) ∧ ∃ F, IsMonicPairRelation j (j + 1) (C.f j) (C.f (j + 1)) F
  low : ∀ h < 2 * g, IsMonicPole (2 * g + 1) (C.f (2 * g + 1) + C.f h) ∧
    ∃ F, IsMonicPairRelation (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1) + C.f h) F
  high : ∀ j > 4 * g + 1, C.f j = C.f (2 * g) * C.f (j - 2 * g) -
    ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) • C.f l

def SaturatedFiltration.combined_hypotheses (C : SaturatedFiltration R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

def SaturatedFiltration.IsDerivativeDiscriminantWitness (C : SaturatedFiltration R g) (t : R) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (d : R) : Prop :=
  ∃ (F₁ F₂ F₃ : MvPolynomial (Fin 2) R) (y : R⸨X⸩), IsSemigroupRelation (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ ∧
    IsSemigroupRelation (4 * g + 2) (4 * g + 3) (C.subst_computed_inputs fun h => b h) (C.subst_computed_inputs fun h => b' h) F₂ ∧
    y = t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) ∧ IsSemigroupRelation (4 * g ^ 2 - 1) (13 * (4 * g ^ 2 - 1) + 1) y
      (aeval ![C.subst_computed_inputs fun h => b h, C.subst_computed_inputs fun h => b' h] (pderiv 1 F₂) + y * C.f (12 * (4 * g ^ 2 - 1) + 1)) F₃ ∧
    d = F₃.coeff 0

def PolynomialLiftAndDenominatorBounds : Prop := (∀ (R σ : Type) [CommRing R] (γ : σ → R), Function.Surjective (aeval γ : MvPolynomial σ ℤ → R) →
    ∃ ν : RingSeminorm R, ν 1 ≤ 1 ∧ (∀ i, ν (γ i) ≤ 2) ∧
      ∀ (a : R) (s : ℕ), ν a ≤ 2 ^ s → ∃ P, Bounded2 (s + 1) P ∧ aeval γ P = a) ∧
  ∀ (σ : Type) (N s : ℕ) (P : MvPolynomial (Option σ) ℤ), Bounded2 s P → ∃ P₀ : MvPolynomial σ ℤ, Bounded2 (s * (N + 1)) P₀ ∧
    ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 → aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P

def SeminormBoundRules : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R), ν 1 ≤ 1 →
  (∀ (s : ℕ) (n : ℤ) (a : R), -(s : ℤ) ≤ n → ν a ≤ 2 ^ s → HasBoundedCoeffs ν s (single n a)) ∧
  (∀ s y, HasBoundedCoeffs ν s y → (∀ s' ≥ s, HasBoundedCoeffs ν s' y) ∧ HasBoundedCoeffs ν s (-y) ∧ HasBoundedCoeffs ν (2 * s + 1) (LaurentSeries.derivative R y) ∧
    (∀ a : R, ν a ≤ 2 ^ s → HasBoundedCoeffs ν (2 * s) (a • y)) ∧ (∀ z, HasBoundedCoeffs ν s z → HasBoundedCoeffs ν (2 * s + 1) (y * z)) ∧
    ∀ n ≤ (s : ℤ), ν (y.coeff n) ≤ 2 ^ ex s) ∧
  (∀ (ι : Type) (A : Finset ι) (y : ι → R⸨X⸩) (s : ℕ), A.card ≤ 2 ^ s → (∀ i ∈ A, HasBoundedCoeffs ν s (y i)) →
    HasBoundedCoeffs ν (2 * s) (∑ i ∈ A, y i)) ∧
  (∀ (s : ℕ) y z (F : MvPolynomial (Fin 2) R), HasBoundedCoeffs ν s y → HasBoundedCoeffs ν s z → F.totalDegree ≤ s → (∀ m, ν (F.coeff m) ≤ 2 ^ s) →
    HasBoundedCoeffs ν (ex (ex s)) (aeval ![y, z] F)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (s : ℕ), Fintype.card ι ≤ s → (∀ i j, ν (M i j) ≤ 2 ^ s) →
    ν M.det ≤ 2 ^ ex s ∧ ∀ i j, ν (M.adjugate i j) ≤ 2 ^ ex s

def MonicPairRelationBounds : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → IsMonicPole a y →
  IsMonicPole b z → (∃! F, IsSemigroupRelation a b y z F) ∧ ∀ F, IsSemigroupRelation a b y z F →
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (y' z' : R'⸨X⸩), IsMonicPole a y' → IsMonicPole b z' → (∀ w ≤ a * b,
      y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧ z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) →
        IsSemigroupRelation a b y' z' (map ρ F)) ∧
    (∀ t : R, a * t = 1 → IsMonicPole ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F))) ∧
    ∀ (ν : RingSeminorm R) (s : ℕ), ν 1 ≤ 1 → HasBoundedCoeffs ν s y → HasBoundedCoeffs ν s z → a * b ≤ s → ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s

def LaurentRootExistenceAndBounds : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (t : R) (y : R⸨X⸩) (F : MvPolynomial (Fin 2) R), 0 < a →
  0 < b → a * t = 1 → IsMonicPole a y → HasWeightedLeadingTerms a b F → (∃! z, IsMonicPole b z ∧ IsMonicPairRelation a b y z F) ∧
    ∀ z (ν : RingSeminorm R) (s : ℕ), IsMonicPole b z → IsMonicPairRelation a b y z F → ν 1 ≤ 1 → ν t ≤ 2 ^ s → HasBoundedCoeffs ν s y → a * b ≤ s →
      (∀ m, ν (F.coeff m) ≤ 2 ^ s) → HasBoundedCoeffs ν (ex^[3] s) z

def RecursiveFiltrationConstruction : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R), 0 < g → IsGapSet g S →
  small g * t = 1 → ∃ C : SaturatedFiltration R g, C.order_nonpos_and_gap_encard_eq = S ∧ (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).IsRecursivelyGenerated ∧
      ∀ C' : SaturatedFiltration R' g, IsDomain R' → C'.IsStandard → C'.MatchedGenerated → C'.order_nonpos_and_gap_encard_eq = S → (∀ p ∈ coordinateBox g, C'.c p.1 p.2 = ρ (x p)) →
        C.map ρ = C') ∧
    ∀ ν : RingSeminorm R, ν 1 ≤ 1 → ν t ≤ 2 → (∀ p, ν (x p) ≤ 2) → ∀ j, HasBoundedCoeffs ν (ex^[20 * (g + j + 1)] g) (C.f j)

def WeightedMatrixEigenvalueOrderBound : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (h : L⸨X⸩) (e : ℕ)
  (A : Matrix ι ι L⸨X⸩), (∃ i, m i ≠ 0) → (∀ i, h * m i = ∑ j, A i j * m j) →
  (∀ i j n, (A i j).coeff n ≠ 0 → (w j : ℤ) - w i - e ≤ n ∧ n ≤ 0) → h.order ≤ Fintype.card ι * e

def CombinedOrderBound : Prop := ∀ (L : Type) [Field L] (g : ℕ) (C : SaturatedFiltration L g), 0 < g → C.IsRecursivelyGenerated →
  ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.combined_hypotheses i j).order ≤ ex (ex (4 * g))

def FiniteStandardnessCriterion : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g), 0 < g → IsGapSet g C.order_nonpos_and_gap_encard_eq → C.IsRecursivelyGenerated →
  (∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.order_nonpos_and_gap_encard_eq → i ∉ C.order_nonpos_and_gap_encard_eq → (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) →
  (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.combined_hypotheses i j = 0) → C.IsStandard

def UniversalStandardFiltration : Prop := ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → IsGapSet g S →
  Set.range co = coordinateBox g → ∃ (R : Type) (_ : CommRing R) (t : R) (C : SaturatedFiltration R g), small g * t = 1 ∧ C.IsStandard ∧ C.order_nonpos_and_gap_encard_eq = S ∧
    Function.Surjective (aeval (fun o : Option (Fin N) => o.elim t (C.coordValue3 co)) : MvPolynomial _ ℤ → R) ∧
    (∀ (L : Type) [Field L] (D : SaturatedFiltration L g), (small g : L) ≠ 0 → D.IsStandard → D.MatchedGenerated → D.order_nonpos_and_gap_encard_eq = S → ∃ ρ, C.map ρ = D) ∧
    ∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ t) ≤ 2 →
      (∀ p, ν (ρ (C.coordValue3 co p)) ≤ 2) → ∀ j, HasBoundedCoeffs ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j)

def MonomialNormalizationBound : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (a s : ℕ) (t : R) (y z : R⸨X⸩)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), 0 < a → a ≤ s → a * t = 1 → ν 1 ≤ 1 → ν t ≤ 2 ^ s → IsLeadingScaledAuto 1 Φ → Φ y = single (-(a : ℤ)) 1 →
    HasBoundedCoeffs ν s y → HasBoundedCoeffs ν s z → HasBoundedCoeffs ν (ex^[6] s) (Φ z)

def BasisChangeCoefficientBounds : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (g s : ℕ) (t : R) (C C' : SaturatedFiltration R g)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), ν 1 ≤ 1 → 4 * g + 2 ≤ s → C.IsStandard → C'.IsStandard → C.EquivariantBasisChanges C' 1 Φ → C.gapMinorDet Φ C'.order_nonpos_and_gap_encard_eq * t = 1 →
  ν t ≤ 2 ^ s → (∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν s (Φ (C.f j))) →
    (∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν (ex^[9 * (g + 1)] s) (C'.f j)) ∧ ν C'.base_scale_input ≤ 2 ^ ex^[9 * (g + 2)] s

def IntegralClosureWitnessCriterion : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g : ℕ) (C : SaturatedFiltration L g) (t : L), 0 < g →
  (small g : L) ≠ 0 → (2 * g : ℕ) * t = 1 → C.IsStandard → (IsIntegrallyClosed C.ring ↔ ∃ b b' d,
    (∀ h, b h ≤ (4 * g + 2) ^ 4) ∧ (∀ h, b' h ≤ (4 * g + 2) ^ 4) ∧ C.IsDerivativeDiscriminantWitness t b b' d ∧ d ≠ 0)

def genusBound2 (g : ℕ) : ℕ := ex^[ex^[9] g] g

def ForAllGenusCoordinateBoxes (P : ∀ (g : ℕ) {N : ℕ}, Finset ℕ → (Fin N → ℕ × ℤ) → Prop) : Prop :=
  ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → IsGapSet g S → Function.Injective co →
    Set.range co = coordinateBox g → P g S co

def BoundedFormEquations : Prop := ForAllGenusCoordinateBoxes fun g {N} S co => ∃ E : Fin (genusBound2 g) → MvPolynomial (Fin N) ℤ,
  (∀ i, Bounded2 (genusBound2 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ C : SaturatedFiltration L g, C.IsForm2 S ∧ C.coordValue3 co = x

def BoundedDiscriminantPolynomials : Prop := ForAllGenusCoordinateBoxes fun g {N} S co => ∃ δ : Fin (genusBound2 g) → MvPolynomial (Fin N) ℤ,
  (∀ l, Bounded2 (genusBound2 g) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : SaturatedFiltration R g), IsUnit (small g : R) → D.IsStandard → D.MatchedGenerated →
    D.order_nonpos_and_gap_encard_eq = S → D.DetectsGeometricGoodReduction fun l => aeval (D.coordValue3 co) (δ l)

def BoundedBasisChangeEquations : Prop := ForAllGenusCoordinateBoxes fun g {N} S₀ co => ∀ S, IsGapSet g S →
  ∃ P : Fin (genusBound2 g) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, Bounded2 (genusBound2 g) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : SaturatedFiltration L g), C.IsForm2 S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (C.map ρ).IsGlobalSection S b D ∧ D.coordValue3 co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

end ArithmeticCore.MilnorWood2.Genus2
