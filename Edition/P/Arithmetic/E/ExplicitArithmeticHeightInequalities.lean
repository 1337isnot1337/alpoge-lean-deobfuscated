/- Reading edition
Defines explicit bounds for preperiodic configurations, heights, discriminants and
exceptional polynomials, together with reductions extending restricted preperiodic point
counts to general maps.
-/

module
public import P.Arithmetic.U.UniformBoundAssemblyStatements
public import P.Arithmetic.H.HeightAndFinitenessInputs
public import P.Arithmetic.C.CrossRatioHeightInequality
public import P.Arithmetic.C.CrossRatioHeightSumUpperBound
public import P.Arithmetic.P.PreperiodicConfigurationRadicalBound
public import P.Arithmetic.B.BoundedFibersAndGenericSequences

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def PreperiodicRadicalBound (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), pairwiseNonproportional x → (∀ i, f.isPreperiodic (x i)) →
      badPrimeConductor x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size

def PreperiodicHeightBound2 (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ) (x : Fin 2 → F),
    f.isPreperiodic x → logHeight x ≤ (C δ : ℝ) * f.size

def GeneratorDiscriminantBound (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J

def BoundedHeightCountBy (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def CrossRatioHeightSumBound2 (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), pairwiseNonproportional x →
    crossRatioHeightSum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (cyclicDeterminantInverse x) - badPrimeConductor x) +
      10 * k ^ 2 * badPrimeConductor x + (C k : ℝ) * finrank ℚ F

def CrossRatioHeightBoundWithConstant (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ),
    f.MatchedGenerated → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.isPreperiodic (u i)) → (∀ s, pairwiseNonproportional (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ crossRatioHeightSum (choice f u s)

def MinimalMapValuativeChartBound (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ),
    isSizeMinimal f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.isPreperiodic (u i)) → (∀ s, pairwiseNonproportional (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ crossRatioHeightSum (choice f u s)

def PreperiodicPolynomialAvoidanceBound (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, isMultihomogeneousNonzero G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ), ¬ f.preperiodicCountAtMost (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.isPreperiodic (u i)) ∧ ∀ s, pairwiseNonproportional (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

def cumulativePreperiodicBound (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'

def MatchedGeneratedCountReduction : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : HomogeneousMap2 F δ, f.MatchedGenerated → f.preperiodicCountAtMost (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : HomogeneousMap2 F δ, f.preperiodicCountAtMost (cumulativePreperiodicBound B δ d)

def MinimalMapCountReduction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : HomogeneousMap2 F δ, isSizeMinimal f → f.preperiodicCountAtMost (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : HomogeneousMap2 F δ, f.preperiodicCountAtMost (B δ + 2)

def ExceptionalCycleHeightBound (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ isMultihomogeneousNonzero G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwiseNonproportional x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (cyclicDeterminantInverse x) ≤ badPrimeConductor x + 1 / ((n : ℝ) + 1) * crossRatioHeightSum x + log |(discr F : ℝ)| +
          (C k d n : ℝ)

def WeightedDiscriminantCycleHeightBound (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ isMultihomogeneousNonzero G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwiseNonproportional x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (cyclicDeterminantInverse x) ≤ badPrimeConductor x + 1 / ((n : ℝ) + 1) * crossRatioHeightSum x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
