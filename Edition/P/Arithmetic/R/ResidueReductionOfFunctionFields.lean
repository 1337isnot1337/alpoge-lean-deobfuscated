/- Reading edition
Defines a reduction datum for a function field extension via a valuation subring with
surjective residue maps, plus good parameters, good-reduction conditions, separating
reductions and compatibility with places over number fields.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorAndSpaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module

structure FrobeniusPointReduction (k L hFirstCoord2 ExtendedLabel : Type) [Field k] [Field L] [Algebra k L] [Field hFirstCoord2] [Field ExtendedLabel]
    [Algebra hFirstCoord2 ExtendedLabel] where
  W : ValuationSubring L
  modularAddHom : W →+* ExtendedLabel
  coefficientHom2 : W.comap (algebraMap k L) →+* hFirstCoord2
  modularAddHom_surjective : Function.Surjective modularAddHom
  redEqZeroIff : ∀ f : W, modularAddHom f = 0 ↔ W.valuation (f : L) < 1
  baseRedSurjective : Function.Surjective coefficientHom2
  redAlgebraMap : ∀ a : W.comap (algebraMap k L),
    modularAddHom ⟨algebraMap k L a, a.2⟩ = algebraMap hFirstCoord2 ExtendedLabel (coefficientHom2 a)

namespace FrobeniusPointReduction

variable {k L hFirstCoord2 ExtendedLabel : Type} [Field k] [Field L] [Algebra k L] [Field hFirstCoord2] [Field ExtendedLabel] [Algebra hFirstCoord2 ExtendedLabel]
  (R : FrobeniusPointReduction k L hFirstCoord2 ExtendedLabel)

abbrev baseValuationSubring : ValuationSubring k := R.W.comap (algebraMap k L)

abbrev valuation4 : Valuation L R.W.ValueGroup := R.W.valuation

open Classical in
def localBallFamily (f : L) : ExtendedLabel := if h : f ∈ R.W then R.modularAddHom ⟨f, h⟩ else 0

open Classical in
def reduceBase (a : k) : hFirstCoord2 := if h : a ∈ R.baseValuationSubring then R.coefficientHom2 ⟨a, h⟩ else 0

def reducedSubmodule (E : Submodule k L) : Submodule hFirstCoord2 ExtendedLabel := Submodule.span hFirstCoord2 (R.localBallFamily '' (E : Set L))

structure IsGoodReductionParameter (x : L) : Prop where
  mem : x ∈ R.W
  transcendental : Transcendental hFirstCoord2 (R.localBallFamily x)
  finrank_eq : finrank hFirstCoord2⟮R.localBallFamily x⟯ ExtendedLabel = finrank k⟮x⟯ L

structure IsGoodReduction : Prop where
  exists_base_element : ∃ x, R.IsGoodReductionParameter x
  genus_eq_sum_basis_degrees_sub_one : genus2 k L = genus2 hFirstCoord2 ExtendedLabel

structure IsGoodReductionOver (K : Type) [Field K] [Algebra K L] : Prop where
  exists_base_element : ∃ x : K, R.IsGoodReductionParameter (algebraMap K L x)
  genus_eq_sum_basis_degrees_sub_one : genus2 k L = genus2 hFirstCoord2 ExtendedLabel
  adjoin_eq_top2 : adjoin hFirstCoord2 (Set.range fun f : K => R.localBallFamily (algebraMap K L f)) = ⊤

def LiesOverFinitePlace {F : Type} [Field F] [NumberField F] [Algebra F L]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∀ a : F, algebraMap F L a ∈ R.W ↔ l.valuation F a ≤ 1

structure HasIndependentReductions {ι : Type} (u : ι → L) : Prop where
  mem : ∀ i, u i ∈ R.W
  linearIndependent : LinearIndependent hFirstCoord2 fun i => R.localBallFamily (u i)

structure IsFrame2 {ι : Type} (x : L) (y : ι → L) : Prop where
  regular4 : R.IsGoodReductionParameter x
  mem : ∀ j, y j ∈ R.W
  linearIndependent : LinearIndependent hFirstCoord2⟮R.localBallFamily x⟯ fun j => R.localBallFamily (y j)
  span_eq_top : Submodule.span hFirstCoord2⟮R.localBallFamily x⟯ (Set.range fun j => R.localBallFamily (y j)) = ⊤

structure IsSeparatingReduction (z : L) : Prop where
  mem : z ∈ R.W
  isSeparating : isSeparatingParameter k z
  reductionCondition : isSeparatingParameter hFirstCoord2 (R.localBallFamily z)
  derivMem : ∀ f ∈ R.W, derivWithRespectTo k z f ∈ R.W
  mapDeriv : ∀ f ∈ R.W, R.localBallFamily (derivWithRespectTo k z f) = derivWithRespectTo hFirstCoord2 (R.localBallFamily z) (R.localBallFamily f)

def preservesStageValues (sp : Place2 k L → Place2 hFirstCoord2 ExtendedLabel) : Prop :=
  ∀ D : Divisor3 k L, ∀ f ∈ combinedStageValue D, R.localBallFamily f ∈ combinedStageValue (D.mapDomain sp)

end FrobeniusPointReduction

def HasGoodFrobeniusReduction {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∃ (hFirstCoord2 ExtendedLabel : Type) (_ : Field hFirstCoord2) (_ : Field ExtendedLabel) (_ : Algebra hFirstCoord2 ExtendedLabel) (_ : IsAlgClosed hFirstCoord2) (_ : hasGraphSizeBound hFirstCoord2 ExtendedLabel)
    (R : FrobeniusPointReduction k L hFirstCoord2 ExtendedLabel), R.LiesOverFinitePlace l ∧ R.IsGoodReductionOver K

end ArithmeticCore.FrobeniusProjectiveFiltration
