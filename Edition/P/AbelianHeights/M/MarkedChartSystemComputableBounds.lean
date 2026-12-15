/- Reading edition
Defines generator-based equation systems for cone charts and states computable bounds for
norm lifts, chart presentations, prime sets and norm ratios, assembling them into
computable height bounds for regular functions.
-/

module
public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates
public import P.AbelianHeights.N.NumberFieldComputableBoundInputs
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Height Module AtlasAssembly

section PeriodAnalysis

variable {𝒞 : Cone} {d₀ d' : ℕ}

variable (𝒞 d') in
abbrev ReducedEquationIndex (polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  Fin d' ⊕ ({G // G ∈ polys4} × Fin d') ⊕ Fin d'

variable (𝒞 d') in
abbrev GeneratorEquationIndex (polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  (Bool × ReducedEquationIndex 𝒞 d' polys4) ⊕ SharedEquationIndex 𝒞 d' ⊕ Fin 3

def reducedGeneratorEquation (polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g : ℕ) (c : Bool) :
    ReducedEquationIndex 𝒞 d' polys4 → CoordPoly 𝒞 d₀ d'
  | Sum.inl k => reducedCoords2 c ((baseMinpoly c).comp (embeddingPoly c)) k
  | Sum.inr (Sum.inl (G, k)) => reducedCoords2 c (aeval (coordinatePolynomial2 c) G.1) k
  | Sum.inr (Sum.inr k) => reducedCoords2 c
      (∑ f, formCoeffPoly c f * aeval (coordinatePolynomial2 c) (𝒞.W f) ^ g - homogenizerPoly c ^ g) k

def generatorEquations (polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g e a a' : ℕ) :
    GeneratorEquationIndex 𝒞 d' polys4 → CoordPoly 𝒞 d₀ d'
  | Sum.inl (c, i) => homogenizeAll (reducedGeneratorEquation polys4 g c i)
  | Sum.inr (Sum.inl i) => homogenizeAll (sharedEquation i)
  | Sum.inr (Sum.inr i) => stageEquation g e a a' i

end PeriodAnalysis

def GeneratorEquationsEquivalent : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    Ideal.span (polys4 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I →
    (∀ ζ : AtlasAssembly 𝒞 d₀ d' → ℤ, ζ (den true) ≠ 0 → ζ (den false) ≠ 0 → ζ sharedDen ≠ 0 →
      ((∀ i, eval ζ (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, eval ζ (generatorEquations (d₀ := d₀) (d' := d') polys4 g e a a' i) = 0)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
      (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S),
      IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      ((∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, aeval x (generatorEquations (d₀ := d₀) (d' := d') polys4 g e a a' i) = 0)

def GeneratorEquationsBoundedBy (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (polys4 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    polys4.card ≤ N → (∀ G ∈ polys4, G.totalDegree ≤ N ∧ ∀ m, |G.coeff m| ≤ N) →
    Fintype.card 𝒞.θ ≤ N → Fintype.card 𝒞.η ≤ N → Fintype.card 𝒞.Φ ≤ N → 𝒞.k₁ ≤ N →
    (∀ y, 𝒞.wt y ≤ N) → (∀ f, (𝒞.W f).totalDegree ≤ N ∧ ∀ m, |(𝒞.W f).coeff m| ≤ N) →
    (𝒞.Δ α).totalDegree ≤ N → (∀ m, |(𝒞.Δ α).coeff m| ≤ N) →
    d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N →
    isBoundedPolynomialFamily (generatorEquations (d₀ := d₀) (d' := d') polys4 g e a a') (F N a a') ∧
      (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).totalDegree ≤ F N a a' ∧
      ∀ m, |(nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).coeff m| ≤ F N a a'

def ComputableGeneratorEquationBounds : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => F x.1 x.2.1 x.2.2) ∧
    GeneratorEquationsBoundedBy F

def NormLiftPolyExistsWith (a' p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N → b ≤ N →
    ∀ (p : ℕ) [Fact p.Prime], p₀ N a < p → a * b ≤ p →
    ∀ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P →
      ∀ c : Bool, ∃ R, IsNormLiftPoly (d₀ := d₀) (d' := d') p g a b (a' N a) a₀ c P R

def ComputableNormLiftPolyExists : Prop :=
  ∃ a' p₀ : ℕ → ℕ → ℕ, Computable₂ a' ∧ Computable₂ p₀ ∧ NormLiftPolyExistsWith a' p₀

def NormLiftFrobeniusCompatible : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsAdmissibleForms p g e b P →
    ∀ R R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d'),
      IsNormLiftPoly p g a b a' a₀ true P R → IsNormLiftPoly p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S),
        (∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 1)) * R) =
          ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 0)) * R')

def NormLiftNonvanishing : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsAdmissibleForms p g e b P →
    ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d'), IsNormLiftPoly p g a b a' a₀ true P R →
    ∀ (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') (PrimeCoordinates.PrimeFieldClosure p)) (ρ : Fin d' → WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      (∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (extMinpoly true).map (evalAtPoint3 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (copyPointAt true x (ρ σ)) (P f) ≠ 0) →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x R ≠ 0

def MarkedPointHeightBoundsWith (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d n : ℕ), 𝒞.HasComplexityAtMost N → 0 < g → g ≤ N → e ≤ N → d ≤ N →
    ∀ a : ℕ, a₁ n ≤ a → ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A),
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) → aeval (𝒞.combineConeCoordinates t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + 1 / (n + 1 : ℝ)) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) +
          C N n a a' < g * (logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / d') →
      ∃ ζ : AtlasAssembly 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (stageFactor 2) ∧
        (∀ l, ArithmeticCore.integerLogHeight (ζ l) ≤ C N n a a' * (logHeight t / d₀ + 1)) ∧
        (∀ l, InComponent true l → ArithmeticCore.integerLogHeight (ζ l) ≤ ArithmeticCore.integerLogHeight (ζ (den true)) + C N n a a') ∧
        a' * ArithmeticCore.integerLogHeight (ζ (den true)) + a * (logHeight t / d₀) / (2 * (n + 1)) ≤
          Real.log ((ζ (stageFactor 2) : ℤ) : ℝ)

def ComputableMarkedPointHeightBounds : Prop :=
  ∃ (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable a₁ ∧
    Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ MarkedPointHeightBoundsWith a₁ C

section Auxiliary44

open AuxiliaryPointData

def ScaledChartExistsWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.HasComplexityAtMost N → g ≤ N → d ≤ N → K ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.isAdmissibleChartPoint d K a₀ α t y →
      ∃ D : AuxiliaryPointData 𝒞 L L', D.isValidScaledChart g t y ∧ D.hasArchimedeanBounds (F N) t y ∧
        logHeight ![(1 : L'), D.scalar5] / finrank ℚ L' ≤ F N * (normalizedLogHeight3 t + 1) ∧
        logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ F N * (normalizedLogHeight3 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ F N * (normalizedLogHeight3 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ F N * (normalizedLogHeight3 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ F N * (normalizedLogHeight3 t + 1)

def ChartPresentationExistsWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.HasComplexityAtMost N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : AuxiliaryPointData 𝒞 L L'), 𝒞.isAdmissibleChartPoint d K a₀ α t y →
      D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      logHeight ![(1 : L'), D.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      ∃ ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.EncodesScaledChart _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ F N * (normalizedLogHeight3 t + 1) ∧
        ∀ l, InComponent true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp (F N)

def GoodPrimeSetExistsWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.HasComplexityAtMost N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : AuxiliaryPointData 𝒞 L L') (n : ℤ), 𝒞.isAdmissibleChartPoint d K a₀ α t y →
      D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      logHeight ![(1 : L'), D.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      0 < n → Real.log n ≤ C₀ * (normalizedLogHeight3 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.GoodOutsidePrimes S n t y ∧
        ∑ q ∈ S, Real.log q ≤ F N * (normalizedLogHeight3 t + 1)

def LocalChartExistsWith (c₀ F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.HasComplexityAtMost N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N → 0 < c₀ N ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : AuxiliaryPointData 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.isAdmissibleChartPoint d K a₀ α t y → D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.GoodOutsidePrimes S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (normalizedLogHeight3 t + 1) →
      ∃ liftData4 : AuxiliaryPointData 𝒞 L L', liftData4.isValidScaledChart g t y ∧ liftData4.hasLocalBoundsOn S (c₀ N) t y ∧
        logHeight ![(1 : L'), liftData4.scalar5] / finrank ℚ L' ≤ F N * (normalizedLogHeight3 t + 1) ∧
        logHeight ![(1 : L), liftData4.primElt] / finrank ℚ L ≤ F N * (normalizedLogHeight3 t + 1) ∧
        logHeight ![(1 : L), liftData4.s / D.s] / finrank ℚ L ≤ F N * (normalizedLogHeight3 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), liftData4.trivialAbelianVariety t y v] / finrank ℚ L' ≤ F N * (normalizedLogHeight3 t + 1)) ∧
        logHeight ![(1 : L'), liftData4.G] / finrank ℚ L' ≤ F N * (normalizedLogHeight3 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), liftData4.A f] / finrank ℚ L' ≤ F N * (normalizedLogHeight3 t + 1)

def LocalPresentationBoundsWith (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.HasComplexityAtMost N → g ≤ N → d ≤ N →
    K ≤ N → C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (liftData4 : AuxiliaryPointData 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.isAdmissibleChartPoint d K a₀ α t y → liftData4.isValidScaledChart g t y → liftData4.hasLocalBoundsOn S c₀ t y →
      logHeight ![(1 : L'), liftData4.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), liftData4.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ v, logHeight ![(1 : L'), liftData4.trivialAbelianVariety t y v] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      logHeight ![(1 : L'), liftData4.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      (∀ f, logHeight ![(1 : L'), liftData4.A f] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1)) →
      ∃ ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, liftData4.EncodesScaledChart _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ F N c₀ * (normalizedLogHeight3 t + 1) ∧
        ∀ l, InComponent false l → ArithmeticCore.integerLogHeight (ζ l) ≤ F N c₀ * (normalizedLogHeight3 t + 1)

def ChartTransitionEncodingWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.HasComplexityAtMost N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D liftData4 : AuxiliaryPointData 𝒞 L L'), 𝒞.isAdmissibleChartPoint d K a₀ α t y →
      D.isValidScaledChart g t y → liftData4.isValidScaledChart g t y →
      logHeight ![(1 : L'), D.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L'), liftData4.scalar5] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), liftData4.s / D.s] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      ∃ ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, encodesChartTransition _ _ D liftData4 ζ ∧
        ∀ l : SharedCoord (finrank ℚ L) (finrank ℚ L'), ArithmeticCore.integerLogHeight (ζ (Sum.inr (Sum.inl l))) ≤
          F N * (normalizedLogHeight3 t + 1)

def ChartNormRatioHeightWith (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.HasComplexityAtMost N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D liftData4 : AuxiliaryPointData 𝒞 L L') (n denomNat : ℤ),
      𝒞.isAdmissibleChartPoint d K a₀ α t y → D.isValidScaledChart g t y → liftData4.isValidScaledChart g t y →
      logHeight ![(1 : L), D.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), liftData4.primElt] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L'), liftData4.G] / finrank ℚ L' ≤ C₀ * (normalizedLogHeight3 t + 1) →
      logHeight ![(1 : L), liftData4.s / D.s] / finrank ℚ L ≤ C₀ * (normalizedLogHeight3 t + 1) →
      0 < n → 0 < denomNat → Real.log n ≤ C₀ * (normalizedLogHeight3 t + 1) →
      Real.log denomNat ≤ C₀ * (normalizedLogHeight3 t + 1) →
      chartNormRatio D liftData4 n denomNat g e a a' ≠ 0 ∧
        logHeight₁ (chartNormRatio D liftData4 n denomNat g e a a') ≤ F N * (a + a' + 1) * (normalizedLogHeight3 t + 1)

def ChartNormRatioPrimeLowerWith (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.HasComplexityAtMost N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ, 0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D liftData4 : AuxiliaryPointData 𝒞 L L') (n denomNat : ℤ) (S : Finset ℕ),
      𝒞.isAdmissibleChartPoint d K a₀ α t y → D.isValidScaledChart g t y → D.hasArchimedeanBounds C₀ t y →
      (∀ q ∈ S, q.Prime) → D.GoodOutsidePrimes S n t y → 0 < n →
      liftData4.isValidScaledChart g t y → liftData4.hasLocalBoundsOn S c₀ t y → 0 < denomNat →
      (∀ q ∈ S, padicValInt q denomNat ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L') - e * normalizedLogHeight3 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * normalizedLogHeight3 t -
          F N c₀ * (a + a' + 1) ≤
        Real.log (primeSetPart S (chartNormRatio D liftData4 n denomNat g e a a').num)

def ComputableScaledChartExists : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ScaledChartExistsWith F

def ComputableChartPresentation : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ChartPresentationExistsWith F

def ComputableGoodPrimeSet : Prop := ∃ F : ℕ → ℕ, Computable F ∧ GoodPrimeSetExistsWith F

def ComputableLocalChart : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ LocalChartExistsWith c₀ F

def ComputableLocalPresentation : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ LocalPresentationBoundsWith F

def ComputableTransitionEncoding : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ChartTransitionEncodingWith F

def ComputableNormRatioHeight : Prop := ∃ F : ℕ → ℕ, Computable F ∧ ChartNormRatioHeightWith F

def ComputableNormRatioPrimeBound : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ ChartNormRatioPrimeLowerWith F

def ScaledChartFromInputs : Prop :=
  ComputableSeparatedPrimitive → ComputableArchimedeanScaling → ComputableArchimedeanBezout → ComputableConeIntegrality →
    ComputableDiscriminantBound → ComputableScaledChartExists

def ChartPresentationFromInputs : Prop :=
  ComputablePowerBasisBound → ComputableMinpolyHeight → ComputableChartPresentation

def GoodPrimeSetFromInputs : Prop := ComputableMinpolyHeight → ComputableGoodPrimeSet

def LocalChartFromInputs : Prop :=
  ComputableSmallIndexPrimitive → ComputableLocalUnitScaling → ComputablePrimeBezout → ComputableConeIntegrality →
    ComputableDiscriminantBound → ComputableLocalChart

def LocalPresentationFromInputs : Prop := ComputablePowerBasisBound → ComputableMinpolyHeight → ComputableLocalPresentation

def TransitionEncodingFromInputs : Prop := ComputableMinpolyHeight → ComputableTransitionEncoding

def NormRatioHeightFromInputs : Prop := ComputableMinpolyHeight → ComputableNormRatioHeight

def MarkedPointBoundsFromInputs : Prop :=
  ComputableWeightHeightBound → ComputableScaledChartExists → ComputableChartPresentation → ComputableGoodPrimeSet →
    ComputableLocalChart → ComputableLocalPresentation → ComputableTransitionEncoding → RatioBezoutEncodingBound → ComputableNormRatioHeight →
    ComputableNormRatioPrimeBound → ChartEncodingEquationValidity → ComputableMarkedPointHeightBounds

end Auxiliary44

def RegularFunctionHeightBoundWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b N : ℕ) (p₀ : ℕ → ℕ), 𝒞.HasComplexityAtMost N → 0 < g → g ≤ N → e ≤ N → b ≤ N →
    𝒞.RegularFunctionsWithPrimeBound g e b p₀ → ∀ d n : ℕ, p₀ d ≤ N →
      𝒞.NormalizedHeightBound2 g e d (1 / (n + 1 : ℝ)) fun D _ => g * D + C N d n

def ComputableRegularFunctionHeightBound : Prop :=
  ∃ C : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) ∧
    RegularFunctionHeightBoundWith C

def RegularFunctionBoundFromInputs : Prop :=
  computableHeightGapExists → GeneratorEquationsEquivalent → ComputableGeneratorEquationBounds →
    splittingRootsExist → ComputableNormLiftPolyExists → NormLiftFrobeniusCompatible → NormLiftNonvanishing →
    rootGivesConePoint → ComputableMarkedPointHeightBounds → heightBoundOfDiscrInequality → ComputableWeightHeightBound →
    ComputableRegularFunctionHeightBound

def RationalFunctionBoundFromInputs : Prop :=
  ComputableThetaConeBounds → ComputableRegularFunctionHeightBound → ComputableThetaConeRealization → RelativeLogHeightProjectiveInvariance →
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ rationalFunctionHeightBoundWith M₀ C

end ArithmeticCore.AbelianHeights2
