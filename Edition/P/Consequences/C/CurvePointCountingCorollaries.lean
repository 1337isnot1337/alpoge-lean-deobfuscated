/- Reading edition
Defines function fields of curves, genus, degree-one places and plane models, then states
uniform point bounds, small-height models and finiteness results as consequences of
radical height bounds.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def regularDifferentials : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}

def genus2 : ℕ := finrank k (regularDifferentials k K)

def points2 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

variable {k K}

structure importedIsModel (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def DegreeLe2 (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def height2 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, StatementData.ht ((G.coeff i).coeff j)

def UniformPlaceCountBound : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → genus2 F K = g → (points2 F K).encard ≤ B

def SmallHeightModelExists : Prop := ∀ g, 2 ≤ g → ∃ N n : ℕ, ∀ d, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → genus2 F K = g → N < (points2 F K).encard →
      ∃ (G : F[X][X]) (t y : K), importedIsModel G t y ∧ DegreeLe2 G n ∧ height2 G ≤ C * (1 + Real.log |(discr F : ℝ)|)

def LargeCurvesFinitelyMany : Prop := ∀ g, 2 ≤ g → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Fin (B + 1) → Type) [∀ i, Field (K i)] [∀ i, Algebra F (K i)],
    (∀ i, IsCurveFunctionField F (K i) ∧ genus2 F (K i) = g ∧ N < (points2 F (K i)).encard) →
      ∃ i j, i ≠ j ∧ Nonempty (K i ≃ₐ[F] K j)

def DegreeUniformPlaceBound : Prop := ∀ g, 2 ≤ g → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → genus2 F K = g → (points2 F K).encard ≤ B

def PlaneModelZeroCountBound : Prop := ∀ n d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K), IsCurveFunctionField F K → 2 ≤ genus2 F K → importedIsModel G t y →
    DegreeLe2 G n → G.IsPrimitive → {p : F × F | G.evalEval p.1 p.2 = 0}.encard ≤ B

def HyperellipticGenusFormula : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → importedIsModel (X ^ 2 - C f) t y → IsCurveFunctionField k K ∧ genus2 k K = (f.natDegree - 1) / 2

def PoleSpaceDimensionFormula : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + genus2 k K = n * finrank k⟮t⟯ K + 1

open ArithmeticCore.V in
def IntegralAndThueCorollaries : Prop :=
  ((∀ d, LogJacobianHeightBound3 {d} fun C L => C * (1 + L)) → UniformPlaceCountBound) ∧
  ((LogJacobianHeightBound3 Set.univ fun C L => C * (1 + L)) → SmallHeightModelExists ∧ LargeCurvesFinitelyMany) ∧
  ((∀ d, LogJacobianHeightBound3 {d} fun C L => L + C) → DegreeUniformPlaceBound ∧ PlaneModelZeroCountBound)

end ArithmeticResults.Curves2
