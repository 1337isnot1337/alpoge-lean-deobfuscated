/- Reading edition
Defines finiteness conjectures for four-term integer equations and formulates reductions
through generalized abc, radical bounds, specialization and valuation restrictions on
rational or cubic models.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section
namespace ArithmeticCore.DiophantineExamples
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial IntermediateField

section Auxiliary69
def radical2 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def ZeroSumRadicalBoundOutsideHypersurface : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, MvPolynomial.X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → MvPolynomial.eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (radical2 (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
def homogeneousEval3 (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)
def BinaryFormRadicalLowerBound2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * homogeneousEval3 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (radical2 (b * homogeneousEval3 f a b).natAbs : ℝ)
end Auxiliary69

def NondegenerateZeroSum {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

def OddPrimitiveSevenFullFiniteness : Prop := {s : Fin 4 → ℤ | NondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧ (∀ i, Odd (s i)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def PairwiseCoprimeSevenFullFiniteness : Prop := {s : Fin 4 → ℤ | ∑ i, s i = 0 ∧ (∀ i j, i ≠ j → IsCoprime (s i) (s j)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def BasicProperties : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | NondegenerateZeroSum s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∀ i j, k i = 8 → k j = 8 → i = j) ∨ ∀ i, Odd (s i))}.Finite

def Cone (T : Fin 4 → Set ℕ) : Prop := ∀ i, 0 ∈ T i ∧ ∀ n ∈ T i, (n = 0 ∨ 7 ≤ n) ∧ ∀ e, e * n ∈ T i
def primitiveSolutions (M : ℕ) (T : Fin 4 → Set ℕ) : Set (Fin 4 → ℤ) := {s | NondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → padicValInt l (s i) ∈ T i}
def HasInfiniteSpecializations {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (S : Set (Fin 4 → ℤ)) : Prop :=
  NondegenerateZeroSum u ∧ u 0 = 1 ∧ {r : Fin 4 → ℚ | (∃ s ∈ S, r = fun i => (s i : ℚ) / s 0) ∧
    ∃ O ∈ points2 ℚ L, ∀ i, O.valuation (u i - algebraMap ℚ L (r i)) < 1}.Infinite
def NormalizedOrdersIn {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (T : Fin 4 → Set ℕ) : Prop :=
  ∀ v : Valuation L Γ, IsGeometricValuation ℚ v → ∀ i, (normalizedCoordOrder v u i).toNat ∈ T i
def OnSquarefreeCubicModels (Q : ∀ {L : Type} [Field L] [Algebra ℚ L], (Fin 4 → L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (f : ℚ[X]) (t y : L) (u : Fin 4 → L), Squarefree f → f.natDegree = 3 →
    QuadraticPolynomialModel f t y → Q u

def CubicExclusionLargeReciprocalSum : Prop := OnSquarefreeCubicModels fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i ∧ k i ≤ 14) →
  (∀ i j, k i = 8 → k j = 8 → i = j) → (1 : ℚ) / 2 ≤ ∑ i, 1 / (k i : ℚ) →
  NormalizedOrdersIn u (fun i => {n | k i ∣ n}) → ¬ HasInfiniteSpecializations u Set.univ
def CubicOddSevenFullExclusion : Prop := OnSquarefreeCubicModels fun u => NormalizedOrdersIn u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ HasInfiniteSpecializations u {s | ∀ i, Odd (s i)}
def CubicExclusionSmallReciprocalSum : Prop := OnSquarefreeCubicModels fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i) → ∑ i, 1 / (k i : ℚ) < 1 / 2 →
  NormalizedOrdersIn u (fun i => {n | n = 0 ∨ k i ≤ n}) → ¬ HasInfiniteSpecializations u Set.univ

def InfiniteQuadruplesGiveSpecializationFamily : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (S : Set (Fin 4 → ℤ)), M ≠ 0 → Cone T → S ⊆ primitiveSolutions M T →
  S.Infinite → ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (u : Fin 4 → L), HasSimpleOrCubicModel ℚ L ∧ HasInfiniteSpecializations u S
def RationalModelConeExclusion : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (L : Type) [Field L] [Algebra ℚ L] (t : L) (u : Fin 4 → L),
  M ≠ 0 → Cone T → ℚ⟮t⟯ = ⊤ → ¬ HasInfiniteSpecializations u (primitiveSolutions M T)
def NormalizedOrderTransfer : Prop := OnSquarefreeCubicModels fun u => ∀ (M : ℕ) (T : Fin 4 → Set ℕ), M ≠ 0 → Cone T → HasInfiniteSpecializations u (primitiveSolutions M T) →
  NormalizedOrdersIn u T

def AbcToInfiniteFamilyModel : Prop := ZeroSumRadicalBoundOutsideHypersurface → UniformPointBoundByGenus → LowGenusModelExistence → InfiniteQuadruplesGiveSpecializationFamily
def RadicalToRationalModelExclusion : Prop := BinaryFormRadicalLowerBound2 → CharZeroFourPolynomialDegreeBound → RationalModelConeExclusion
def OrderTransferFromRadicalBound : Prop := BinaryFormRadicalLowerBound2 → NormalizedOrderTransfer
def LargeReciprocalSumReduction : Prop := DyadicFlowAndComplexTransfer → NoAdmissibleOrderDivisibility → CubicExclusionLargeReciprocalSum
def OddSevenFullReduction : Prop := DyadicFlowAndComplexTransfer → FinitePrincipalDivisorSupport → NoOcticSpecialPlace → CubicOddSevenFullExclusion
def SmallReciprocalSumReduction : Prop := DyadicFlowAndComplexTransfer → CubicExclusionSmallReciprocalSum
def FinitenessFromFunctionFieldReduction : Prop := InfiniteQuadruplesGiveSpecializationFamily → RationalModelConeExclusion → NormalizedOrderTransfer → CubicOddSevenFullExclusion → OddPrimitiveSevenFullFiniteness ∧ PairwiseCoprimeSevenFullFiniteness
def MixedPowerFinitenessReduction : Prop := InfiniteQuadruplesGiveSpecializationFamily → RationalModelConeExclusion → NormalizedOrderTransfer → CubicOddSevenFullExclusion → CubicExclusionLargeReciprocalSum → CubicExclusionSmallReciprocalSum → BasicProperties

end ArithmeticCore.DiophantineExamples
