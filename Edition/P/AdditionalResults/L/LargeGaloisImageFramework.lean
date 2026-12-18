/- Reading edition
Set up lattice frames and Galois conditions for the large image argument. In
TracelessNonCMWitness the field cm records the absence of complex multiplication.
The reduction bounds the prime weight using heights and the root discriminant.
-/

module
public import P.AdditionalResults.U.UniformGaloisImageFromAbcBounds
public import P.Consequences.T.TwoVariableProductAndCoefficientData
public import P.Consequences.F.FrickeFunctionStatementsDuplicate

@[expose] public section

open ArithmeticResults StatementData UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open scoped MatrixGroups Classical

namespace LargeGaloisImages
noncomputable section

abbrev EntrywiseBound := Matrix (Fin 2) (Fin 2) ℤ
abbrev reduceMod (N : ℕ) (X : EntrywiseBound) : ModMatrix N := X.map ((↑) : ℤ → ZMod N)
abbrev Sub (p : ℕ) := Submodule (ZMod p) (ModMatrix p)

section PrimeLevel
variable {p : ℕ} [Fact p.Prime]

def OrthogonalToSubspace (U : Sub p) (X : ModMatrix p) : Prop := ∀ Y ∈ U, traceAdjugatePairing X Y = 0
def conjugateSubspace (g h : ModMatrix p) (U : Sub p) : Sub p := U.map (LinearMap.mulLeftRight (ZMod p) (g, h))
def IsAdmissibleSubspace (i : ℕ) (U : Sub p) : Prop := finrank (ZMod p) U = i ∧
  (i = 3 ∧ (∀ X, OrthogonalToSubspace U X → X.det = 0) ∨ i = 2 ∧ ∃ X ∈ U, X.det ≠ 0)
def wt (i y : ℕ) (U : Sub p) (X : ModMatrix p) (m : ℝ) : ℝ :=
  (if X ∈ U then exp (-2 * π * m / √y) else 0) +
    if OrthogonalToSubspace U X then y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2) else 0

structure WeightedFourierData (i y N m₀ : ℕ) (c : Sub p → ℤ → ModMatrix p → ℤ) (F : Sub p → ModMatrix p → ℍ → ℂ) (U : Sub p) : Prop where
  expansion : ∀ X, HasShiftedQExpansion p m₀ (F U X) fun k => (c U ((k : ℤ) - m₀) X : ℂ)
  inversion : ∀ X τ, F U X (ModularGroup.S • τ) = ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (traceAdjugatePairing X Y) * F U Y τ
  dvd : ∀ m X, (2 * p : ℤ) ∣ c U m X
  low : ∀ m X, m < -(m₀ : ℤ) → c U m X = 0
  off : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c U m X = 0
  const : ∀ X, X.det = 0 → X ≠ 0 → c U 0 X = N * wt i y U X 0
  polar : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    N * wt i y U X m / 2 ≤ c U (-(m : ℤ)) X ∧ c U (-(m : ℤ)) X ≤ 2 * N * wt i y U X m
  move : ∀ g h : ModMatrix p, g.det * h.det = 1 → ∀ m X, c (conjugateSubspace g h U) m (g * X * h) = c U m X
  adj : ∀ U' : Sub p, (∀ X, X.adjugate ∈ U' ↔ X ∈ U) → ∀ m X, c U' m X.adjugate = c U m X

def upperHalfOrder (f : ℍ → ℂ) (τ : ℍ) : ℕ∞ := analyticOrderAt (fun z => f (ofComplex z)) τ
def weightedIsogenySum (i y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℝ := ∑' X : {X // IsMobiusTransform X τ₁ τ₂}, wt i y U (reduceMod p X.1) X.1.det
def IsSmallMatrix (y : ℕ) (U : Sub p) (X : EntrywiseBound) : Prop := reduceMod p X ≠ 0 ∧ reduceMod p X ∈ U ∧ X.det ^ 2 ≤ y
def lo (y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℕ := {X | IsMobiusTransform X τ₁ τ₂ ∧ IsSmallMatrix y U X}.ncard

structure Core (i N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → cyclotomicIntegers p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → cyclotomicIntegers p) (R : Sub p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ k, HasShiftedQExpansion p A (b k) fun e => β k e
  base12 : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ
  level : ∀ (g : SL(2, ℤ)) k, reduceMod p g.1 = 1 → ∀ τ, b k (g • τ) = b k τ
  tensor : ∀ U τ₁ τ₂, IsAdmissibleSubspace i U → n * R U τ₁ τ₂ = ∑ k, ∑ k', m U k k' * b k τ₁ * b k' τ₂
  twist : ∀ σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p, ∃ u : Equiv.Perm (Fin r),
    (∀ k e, σ (β k e) = β (u k) e) ∧ ∀ U, IsAdmissibleSubspace i U → ∃ U', IsAdmissibleSubspace i U' ∧ ∀ τ₁ τ₂,
      n * R U' τ₁ τ₂ = ∑ k, ∑ k', (σ (m U k k') : ℂ) * b (u k) τ₁ * b (u k') τ₂
  transport7 : ∀ U (g h : SL(2, ℤ)) τ₁ τ₂, IsAdmissibleSubspace i U →
    R (conjugateSubspace (reduceMod p g.1) (reduceMod p h.1) U) τ₁ (g • τ₂) = R U (h • τ₁) τ₂
  integral : ∀ U, IsAdmissibleSubspace i U → ∀ e e', (n : cyclotomicIntegers p) ∣ ∑ k, ∑ k', m U k k' * β k e * β k' e'

structure Lift (i y N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → cyclotomicIntegers p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → cyclotomicIntegers p) (R : Sub p → ℍ → ℍ → ℂ) : Prop
    extends Core i N A r b β n m R where
  order : ∀ U τ₁ τ₂, IsAdmissibleSubspace i U → ∃ μ : ℕ, upperHalfOrder (R U τ₁) τ₂ = μ ∧ N * lo y U τ₁ τ₂ ≤ 100 * μ ∧
    μ ≤ 100 * N * weightedIsogenySum i y U τ₁ τ₂
  size : ∀ U τ₁ τ₂, IsAdmissibleSubspace i U → log ‖R U τ₁ τ₂‖ ≤ 10 ^ 30 * N * (log⁺ ‖modularJ τ₁‖ + log⁺ ‖modularJ τ₂‖ + log p ^ 3)
end PrimeLevel

def AuxiliaryFunctionExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N m₀ c F, 0 < N ∧ p ^ 2 ≤ m₀ ∧ ∀ U : Sub p, IsAdmissibleSubspace i U → WeightedFourierData i y N m₀ c F U
def LiftStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N A r b β n m R, Lift (p := p) i y N A r b β n m R

structure SixthRootPoint where
  τ : ℍ
  u : ℂ
  u_pow_six : u ^ 6 = latticeDiscriminant τ

def SixthRootPoint.c₄ (P : SixthRootPoint) : ℂ := latticeC4 P.τ / P.u ^ 2
def SixthRootPoint.c₆ (P : SixthRootPoint) : ℂ := latticeC6 P.τ / P.u ^ 3
def SixthRootPoint.x (P : SixthRootPoint) (N : ℕ) (a : Fin 2 → ZMod N) : ℂ := torsionWeierstrassP N a P.τ / P.u
def WithoutComplexMultiplication2 (τ : ℍ) : Prop := ∀ X, IsMobiusTransform X τ τ → ∃ k : ℤ, X = k • 1
def IsPrimitiveMatrix (X : EntrywiseBound) : Prop := ∀ (k : ℤ) (Y : EntrywiseBound), X = k • Y → IsUnit k
def GaloisTorsionMatrix (σ : ℂ ≃+* ℂ) (P P' : SixthRootPoint) (N : ℕ) (M : ModMatrix N) : Prop :=
  σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ ∧ IsUnit M.det ∧ ∀ a, a ≠ 0 → σ (P.x N a) = P'.x N (M *ᵥ a)
def CongruentModPlace (O : ValuationSubring ℂ) (N : ℕ) (P P' : SixthRootPoint) : Prop :=
  P.c₄ - P'.c₄ ∈ O.nonunits ∧ P.c₆ - P'.c₆ ∈ O.nonunits ∧ ∀ a, a ≠ 0 → P.x N a - P'.x N a ∈ O.nonunits

def TorsionIntegralDistinct : Prop := ∀ (O : ValuationSubring ℂ) (N : ℕ) (P : SixthRootPoint), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → P.c₄ ∈ O →
  ∀ a, a ≠ 0 → P.x N a ∈ O ∧ ∀ a', a' ≠ 0 → P.x N a - P.x N a' ∈ O.nonunits → a = a' ∨ a = -a'
def Loc : Prop := ∀ (O : ValuationSubring ℂ) (p A : ℕ) [Fact p.Prime] (f : ℍ → ℂ), 37 ≤ p → (6 * p : ℂ)⁻¹ ∈ O →
  (∀ g : SL(2, ℤ), (reduceMod p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ HasShiftedQExpansion p A (fun τ => f (g • τ)) β) →
  ∀ (P : SixthRootPoint) (s : Finset SixthRootPoint) (m : SixthRootPoint → ℕ) (δ : SixthRootPoint → ℂ) (μ : ℕ) (ρ : ℂ), P.c₄ ∈ O → P ∉ s →
  (∀ Q ∈ insert P s, WithoutComplexMultiplication2 Q.τ) → Set.InjOn (fun Q : SixthRootPoint => (Q.c₄, Q.c₆)) (insert P s : Finset SixthRootPoint) →
  (∀ Q ∈ s, CongruentModPlace O p Q P ∧ m Q ≤ upperHalfOrder f Q.τ ∧ δ Q ≠ 0 ∧ (Q.c₄ - P.c₄) / δ Q ∈ O ∧ (Q.c₆ - P.c₆) / δ Q ∈ O) →
  Tendsto (fun τ => f τ / (modularJ τ - modularJ P.τ) ^ μ) (𝓝[≠] P.τ) (𝓝 ρ) →
  ρ * (modularJ P.τ * (modularJ P.τ - 1728)) ^ μ / ∏ Q ∈ s, δ Q ^ m Q ∈ O

section Field
variable {L : Type} [Field L] [NumberField L]
def hEvalSingle (w : HeightOneSpectrum (𝓞 L)) : ℤ := projectiveVanishingOrder w (ringChar (𝓞 L ⧸ w.asIdeal) : L)
def finiteHeightSum (b : HeightOneSpectrum (𝓞 L) → ℝ) : ℝ := (∑ᶠ w, b w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L
def badReductionHeight (p : ℕ) (j : L) : ℝ := finiteHeightSum fun w => if projectiveVanishingOrder w j < 0 ∧ projectiveVanishingOrder w (6 * p : L) = 0 then hEvalSingle w else 0
def IsInertia (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1
variable (L) in
def rootDiscriminant : ℝ := log |(discr L : ℝ)| / finrank ℚ L
def CongruentAtPlace (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (k : ℕ) (z z' : ℂ) : Prop :=
  ∃ a, ι a = z - z' ∧ w.valuation L a ≤ WithZero.exp (-k : ℤ)
end Field

def ComputableBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ) (U : Sub p), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) → IsAdmissibleSubspace i U →
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (τ : ℍ) (P : SixthRootPoint) (j j' : L), ι j = modularJ τ → ι j' = modularJ P.τ →
  WithoutComplexMultiplication2 τ → WithoutComplexMultiplication2 P.τ → ∀ (s : HeightOneSpectrum (𝓞 L) → Finset SixthRootPoint) (k : HeightOneSpectrum (𝓞 L) → SixthRootPoint → ℕ),
  (∀ w, P ∉ s w ∧ Set.InjOn (fun Q : SixthRootPoint => (Q.c₄, Q.c₆)) (insert P (s w) : Finset SixthRootPoint) ∧ ∀ Q ∈ s w,
    projectiveVanishingOrder w (6 * p : L) = 0 ∧ 0 ≤ projectiveVanishingOrder w j ∧ 0 ≤ projectiveVanishingOrder w j' ∧ 1 ≤ k w Q ∧ CongruentAtPlace ι w (k w Q) Q.c₄ P.c₄ ∧
      CongruentAtPlace ι w (k w Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → CongruentAtPlace ι w 1 (Q.x p a) (P.x p a)) →
  finiteHeightSum (fun w => ∑ Q ∈ s w, lo y U τ Q.τ * k w Q) ≤
    10 ^ 40 * (1 + weightedIsogenySum i y U τ P.τ) * (ht j + ht j' + log p ^ 3 + badReductionHeight p j + badReductionHeight p j')

def GaloisConjugateTorsion : Prop := ∀ (σ : ℂ ≃+* ℂ) (P : SixthRootPoint), (∃ P' : SixthRootPoint, σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆) ∧
  ∀ P' : SixthRootPoint, WithoutComplexMultiplication2 P.τ → σ P.c₄ = P'.c₄ → σ P.c₆ = P'.c₆ → WithoutComplexMultiplication2 P'.τ ∧ ∀ (N : ℕ) [NeZero N], 1 < N →
    ∃ M, GaloisTorsionMatrix σ P P' N M ∧ σ (rootOfUnity N) = rootOfUnity N ^ M.det.val
def GaloisTransportOfMatrices : Prop := ∀ (σ : ℂ ≃+* ℂ) (P Q P' Q' : SixthRootPoint) (X : EntrywiseBound), WithoutComplexMultiplication2 P.τ → IsMobiusTransform X P.τ Q.τ →
  σ (modularJ P.τ) = modularJ P'.τ → σ (modularJ Q.τ) = modularJ Q'.τ → ∃ X', IsMobiusTransform X' P'.τ Q'.τ ∧ X'.det = X.det ∧
    (IsPrimitiveMatrix X → IsPrimitiveMatrix X') ∧ ∀ N M M', 1 < N → GaloisTorsionMatrix σ P P' N M → GaloisTorsionMatrix σ Q Q' N M' →
      reduceMod N X' * M = M' * reduceMod N X ∨ reduceMod N X' * M = -(M' * reduceMod N X)

def Ext : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ),
  (∀ ι' : K →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x) ∧
    ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) → z ∈ ι.range

def GaloisNormalizes {p : ℕ} (σ : ℂ ≃+* ℂ) (τ : ℍ) (φ : ModMatrix p) : Prop :=
  ∃ (P P' : SixthRootPoint) (M : ModMatrix p) (c : ZMod p), P.τ = τ ∧ P'.τ = τ ∧ GaloisTorsionMatrix σ P P' p M ∧ M * φ = c • (φ * M)
structure TracelessNonCMWitness {p : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) (τ : ℍ) (φ : ModMatrix p) : Prop where
  cm : WithoutComplexMultiplication2 τ
  ne : φ ≠ 0
  tr : φ.trace = 0
  fix : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → GaloisNormalizes σ τ φ
def detCoprimePart (p : ℕ) (X : EntrywiseBound) : ℕ := ordCompl[p] X.det.natAbs
def IsogenyDegreeCompatible (p : ℕ) (τ : ℍ) : Prop := ∀ (t : Fin 3 → ℍ) (X Y Z : EntrywiseBound), (∀ k, ∃ σ : ℂ ≃+* ℂ, σ (modularJ τ) = modularJ (t k)) →
  IsPrimitiveMatrix X → IsPrimitiveMatrix Y → IsPrimitiveMatrix Z → IsMobiusTransform X (t 0) (t 1) → IsMobiusTransform Y (t 1) (t 2) → IsMobiusTransform Z (t 0) (t 2) →
  Squarefree (detCoprimePart p X) ∧ detCoprimePart p Z * (detCoprimePart p X).gcd (detCoprimePart p Y) ^ 2 = detCoprimePart p X * detCoprimePart p Y

def CompatibleNonCMWitnessExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : ModMatrix p),
  37 ≤ p → TracelessNonCMWitness ι τ φ → ∃ (τ' : ℍ) (φ' : ModMatrix p), TracelessNonCMWitness ι τ' φ' ∧ φ'.det = φ.det ∧ IsogenyDegreeCompatible p τ'
def SquarefreeReciprocalSumBound : Prop := ∀ s : Finset ℕ, (∀ a ∈ s, Squarefree a ∧ ∀ b ∈ s, a * b / a.gcd b ^ 2 ∈ s) →
  ∑ a ∈ s, (a : ℝ) ^ (-1 / 4 : ℝ) ≤ exp (2 * (1 + log s.card) ^ (3 / 4 : ℝ))
def Dual : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : ModMatrix p),
  37 ≤ p → TracelessNonCMWitness ι τ φ → φ.det = 0 → IsogenyDegreeCompatible p τ → ∃ (τ' : ℍ) (φ' : ModMatrix p) (X : EntrywiseBound), TracelessNonCMWitness ι τ' φ' ∧ φ'.det = 0 ∧
    IsogenyDegreeCompatible p τ' ∧ IsMobiusTransform X τ τ' ∧ X.det = p

def DiscriminantBoundByInertia : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L]
  (b : HeightOneSpectrum (𝓞 L) → ℝ), b.support.Finite →
  (∀ w, hEvalSingle w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) (finrank ℚ K)) ≤ b w ∨ ∃ t : L, w.valuation L t ≤ 1 ∧
    (∀ σ, IsInertia w σ → σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧
    ∑ᶠ t' ∈ {t' | ∃ σ, IsInertia w σ ∧ σ t = t'}, (projectiveVanishingOrder w (t' - t) : ℝ) ≤ b w) → rootDiscriminant K ≤ finiteHeightSum b
def IsRamanujanSystem : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L],
  {w : HeightOneSpectrum (𝓞 L) | ∃ σ, IsInertia w σ ∧ σ ≠ 1}.Finite ∧
  finiteHeightSum (fun w : HeightOneSpectrum (𝓞 L) => if ∃ σ, IsInertia w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
    then hEvalSingle w else 0) ≤ 2 * rootDiscriminant K
def FinitePlaceFacts2 : Prop := ∀ (L : Type) [Field L] [NumberField L], (∀ w : HeightOneSpectrum (𝓞 L), 1 ≤ hEvalSingle w ∧ hEvalSingle w ≤ finrank ℚ L) ∧
  (∀ l : ℕ, l.Prime → finiteHeightSum (fun w : HeightOneSpectrum (𝓞 L) => if projectiveVanishingOrder w (l : L) = 0 then 0 else hEvalSingle w) = log l) ∧
  (∀ (K : Type) [Field K] [NumberField K] (f : K →+* L) (p : ℕ) (j : K), badReductionHeight p (f j) = badReductionHeight p j) ∧
  ∀ (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)), ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1)
def ModularPolynomialCongruence : Prop := ∀ l : ℕ, l.Prime → ∃ Ψ : MvPolynomial (Fin 2) ℤ, (∀ k, Ψ.degreeOf k ≤ l) ∧ Ψ.totalDegree < 2 * l ∧
  ∀ (τ : ℍ) (z : ℂ), ∏ B, (z - modularJ (heckeAction l B τ)) =
    (z - modularJ τ ^ l) * (z ^ l - modularJ τ) + l * MvPolynomial.aeval ![modularJ τ, z] Ψ
def BadReductionHeightBound2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (j : K), 37 ≤ p →
  ι j = modularJ τ → (∀ φ : ModMatrix p, TracelessNonCMWitness ι τ φ → φ.det ≠ 0 → p * badReductionHeight p j ≤ finrank ℚ K * ht j) ∧
    ∀ τ' (j' : K) (X : EntrywiseBound), ι j' = modularJ τ' → IsMobiusTransform X τ τ' → X.det = p → p * badReductionHeight p j ≤ finrank ℚ K * (ht j + ht j')

def primeWeight2 {p : ℕ} (φ : ModMatrix p) : ℝ := (p : ℝ) ^ (if φ.det = 0 then 1 / 4 else 1 / 2 : ℝ)
def LogRootDiscriminantBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : SixthRootPoint) (φ : ModMatrix p)
  (j : K), 37 ≤ p → ι j = modularJ P.τ → TracelessNonCMWitness ι P.τ φ → IsogenyDegreeCompatible p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ GaloisNormalizes σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  rootDiscriminant K ≤ 10 ^ 50 * (finrank ℚ K / primeWeight2 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + badReductionHeight p j) + 10 * log p * (1 + badReductionHeight p j)
def NonCMPrimeWeightBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : ModMatrix p)
  (j : K), 37 ≤ p → ι j = modularJ τ → TracelessNonCMWitness ι τ φ → IsogenyDegreeCompatible p τ →
  primeWeight2 φ ^ 2 ≤ 10 ^ 50 * (finrank ℚ K + primeWeight2 φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + badReductionHeight p j) + 100 * rootDiscriminant K
def NonCMGaloisImageReduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ)
  [Fact p.Prime], 37 ≤ p → GaloisImages2.WithoutComplexMultiplication2 W → (GaloisImages2.ContainsSpecialLinear2 W p → ¬(p : ℤ) ∣ discr F → GaloisImages2.Full2 W p) ∧
  (¬GaloisImages2.ContainsSpecialLinear2 W p ∨ GaloisImages2.HasNormalizerImage W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ) (τ : ℍ) (φ : ModMatrix p),
    finrank ℚ K ≤ 60 * finrank ℚ F ∧ TracelessNonCMWitness ι τ φ ∧ (φ.det = 0 → GaloisImages2.hasStableCyclicSubgroup W p ∧ ¬GaloisImages2.HasNormalizerImage W p))
def GaloisImageImplication : Prop := FinitePlaceFacts2 → Ext → GaloisConjugateTorsion → NonCMGaloisImageReduction → CompatibleNonCMWitnessExists → Dual → BadReductionHeightBound2 → LogRootDiscriminantBound → NonCMPrimeWeightBound → GaloisImages2.UniformBoundStatement5

end
end LargeGaloisImages
