/- Reading edition
Defines weighted differential operators and reductions from discriminant estimates, local
valuation bounds and spanning sets for functions with bounded poles to effective integral
basis bounds.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

section Defs
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def riemannRochSpace (F : Type) [Field F] [Algebra F K] (t : K) (d : ℕ) : Set K :=
  {f | IsIntegral (Algebra.adjoin F {t}) f ∧ IsIntegral (Algebra.adjoin F {t⁻¹}) (f / t ^ d)}

def weightedDerivative (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (f : K) : K :=
  (e : K) * (aeval t r * D f) + (i : K) * (aeval t (derivative r) * f)

def iteratedWeightedDerivative2 (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K → K
  | 0 => id
  | n + 1 => weightedDerivative D t r (n + 1) i ∘ iteratedWeightedDerivative2 D t r i n

def poleClearingOperator (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K → K
  | 0 => id
  | M + 1 => poleClearingOperator D t r n M ∘ iteratedWeightedDerivative2 D t r (M + 1) n

end Defs

variable (G : ℕ → ℕ)

def MonicModelReduction : Prop := ∀ G : ℕ → ℕ, Good G → ∀ (F K : Type) [Field F] [NumberField F]
  [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K) (g : ℕ) (H : ℝ), IsCurveFunctionField F K →
  importedIsModel P₀ t₀ y₀ → DegreeLe2 P₀ g → height2 P₀ ≤ H →
    ∃ (t y : K) (P : F[X][X]) (e : ℕ), importedIsModel P t y ∧ P.Monic ∧ DegreeLe2 P (G^[3] g) ∧
      height2 P ≤ G^[3] g * (1 + H) ∧ e ≤ G^[3] g ∧
      DegreeCompatible F t y (G^[3] g) (G^[3] g * (1 + H)) t₀ ∧ DegreeCompatible F t y (G^[3] g) (G^[3] g * (1 + H)) y₀ ∧
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
        aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j

def EffectiveBasisFromMonicModel : Prop := GrowthClosureProperties → TwoChartIntegralBasisExistence → TraceDualCriterion → ∀ G : ℕ → ℕ, Good G →
  FunctionArithmeticAndValueBounds G → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (P : F[X][X]) (e g : ℕ) (H : ℝ), IsCurveFunctionField F K → importedIsModel P t y → P.Monic → DegreeLe2 P (G^[3] g) →
  height2 P ≤ G^[3] g * (1 + H) → e ≤ G^[3] g → 0 ≤ H →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
    ∃ 𝓑 : IntegralBasisData F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      Fintype.card 𝓑.Index2 ≤ jump2 G g ∧ (∀ l, 𝓑.d l ≤ jump2 G g) ∧
      (∀ l, DegreeCompatible F t y (jump2 G g) (jump2 G g * (1 + H)) (𝓑.ω l) ∧
        DegreeCompatible F t y (jump2 G g) (jump2 G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ jump2 G g * (1 + H)

def DiscriminantAndSquarefreeBounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ), importedIsModel P t y → P.Monic → DegreeLe2 P g →
  height2 P ≤ H → P.discr ≠ 0 ∧ P.discr.natDegree ≤ 2 * g ^ 2 ∧
    (∀ j, ht (P.discr.coeff j) ≤ G g * (1 + H)) ∧ ∃ r : F[X], Squarefree r ∧ r ∣ P.discr ∧
      P.discr ∣ r ^ P.discr.natDegree ∧ ∀ j, ht (r.coeff j) ≤ G g * (1 + H)

def LocalDerivativeValuationBounds : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k : ℕ) (O : ValuationSubring K),
  IsCurveFunctionField F K → importedIsModel P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  (∀ c : F, algebraMap F K c ∈ O) → t ∈ O →
    (O.valuation (aeval t r) = 1 → ∀ f ∈ O, D f ∈ O) ∧
    (O.valuation (aeval t r) < 1 → ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f)

def PoleClearingIntegrality : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), IsCurveFunctionField F K →
  importedIsModel P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ (f : K) (A : F[X][X]),
    aeval t P.discr * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y →
      IsIntegral (Algebra.adjoin F {t}) (poleClearingOperator D t r P.natDegree M f)

def IntegralSpanByClearedMonomials : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), IsCurveFunctionField F K →
  importedIsModel P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x →
    ∃ (A : F[X][X]) (c : ℕ → ℕ → F), x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      ∑ j ∈ Finset.range P.natDegree, ∑ i ∈ Finset.range (2 * P.discr.natDegree),
        algebraMap F K (c j i) * poleClearingOperator D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr)

def ClearedMonomialSizeBounds : Prop := ∀ G : ℕ → ℕ, Good G → FunctionArithmeticAndValueBounds G → ∀ (F K : Type) [Field F]
  [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K)
  (g M : ℕ) (H : ℝ), importedIsModel P t y → D t = 1 → DegreeLe2 P g → height2 P ≤ H → 0 ≤ H →
  P.discr ≠ 0 → P.discr.natDegree ≤ g → r.natDegree ≤ g → M ≤ g →
  (∀ j, ht (P.discr.coeff j) ≤ H) → (∀ j, ht (r.coeff j) ≤ H) →
    ∀ i j, i < 2 * P.discr.natDegree → j < P.natDegree →
      DegreeCompatible F t y (G^[(g + 2) ^ 9] g) (G^[(g + 2) ^ 9] g * (1 + H))
        (poleClearingOperator D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr))

def BoundedPoleSpaceSpanningSets : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (e g : ℕ) (H : ℝ) (ι : Type) [Fintype ι] (f : ι → K), IsCurveFunctionField F K →
  importedIsModel P t y → P.Monic → DegreeLe2 P g → height2 P ≤ H → e ≤ g → Fintype.card ι ≤ g →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
  (∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ DegreeCompatible F t y g H (f i)) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
    x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i) →
    ∀ d : ℕ, ∃ s : Finset K, s.card ≤ G (g + d) ∧
      (∀ b ∈ s, b ∈ riemannRochSpace F t d ∧ DegreeCompatible F t y (G (g + d)) (G (g + d) * (1 + H)) b) ∧
      ∀ x ∈ riemannRochSpace F t d, x ∈ Submodule.span F (s : Set K)

def TwoChartBasisFromPoleSpaces : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : ℕ) (s : ℕ → Finset K), IsCurveFunctionField F K → importedIsModel P t y → P.Monic →
  (∀ j < P.natDegree, IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ D)) →
  (∀ d ≤ D, (∀ b ∈ s d, b ∈ riemannRochSpace F t d) ∧
    ∀ x ∈ riemannRochSpace F t d, x ∈ Submodule.span F (s d : Set K)) →
    ∃ 𝓑 : IntegralBasisData F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      (∀ l, 𝓑.d l ≤ D) ∧ 𝓑.ω 0 = 1 ∧ ∀ l, l ≠ 0 → ∃ b ∈ s (𝓑.d l),
        𝓑.ω l = b - ((Algebra.trace F⟮t⟯ K b : F⟮t⟯) : K) / (P.natDegree : K)

def TraceAndDualBasisHeightBounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : IntegralBasisData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), IsCurveFunctionField F K → importedIsModel P 𝓑.t y →
  P.Monic → DegreeLe2 P g → height2 P ≤ H → (∀ l, 𝓑.d l ≤ g) →
    (∀ b, DegreeCompatible F 𝓑.t y g H b → DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H))
      (b - ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) / (P.natDegree : K))) ∧
    ((∀ l, DegreeCompatible F 𝓑.t y g H (𝓑.ω l)) → (∀ l, DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ G g * (1 + H))

def LiftedDiscriminantBounds : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → DiscriminantAndSquarefreeBounds G'
def LocalDerivativeFromTraceDual : Prop := TraceDualCriterion → LocalDerivativeValuationBounds
def PoleClearingFromLocalBounds : Prop := LocalDerivativeValuationBounds → PoleClearingIntegrality
def IntegralSpanFromLocalBounds : Prop := LocalDerivativeValuationBounds → IntegralSpanByClearedMonomials
def LiftedPoleSpaceSpanningBounds : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → BoundedPoleSpaceSpanningSets G'
def PoleSpaceBasisFromTwoChartExistence : Prop := TwoChartIntegralBasisExistence → TwoChartBasisFromPoleSpaces
def LiftedTraceAndDualBasisBounds : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → TraceAndDualBasisHeightBounds G'

def EffectiveBasisBoundsAssembly : Prop := LiftedDiscriminantBounds → LocalDerivativeFromTraceDual →
  PoleClearingFromLocalBounds → IntegralSpanFromLocalBounds → ClearedMonomialSizeBounds → LiftedPoleSpaceSpanningBounds → PoleSpaceBasisFromTwoChartExistence →
  LiftedTraceAndDualBasisBounds → EffectiveBasisFromMonicModel

def EffectiveBasisFromModelReduction : Prop := MonicModelReduction → EffectiveBasisFromMonicModel → SmoothBasisBounds

end ArithmeticResults.Curves2
