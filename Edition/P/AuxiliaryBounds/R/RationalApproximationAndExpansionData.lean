/- Reading edition
Defines a height as a negative integral of scores, rational approximability of points,
local point data, and expansion data with determinant‑one integral matrices and house
bounds.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.Auxiliary.S.SupportDataAndPolynomialFamiliesPart2
public import Mathlib.NumberTheory.NumberField.House

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem isDense : h.W.IsDense :=
  ⟨fun κ _ => Set.eq_univ_of_forall fun S ε hε => h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

def negativeDegreeIntegral (y : h.W.M.F) : ℝ := -∫ a, h.normalizedDegreeScore (y.step a)

structure IsRat (y : h.W.M.F) (R B : ℝ) : Prop where
  fin : h.isFiniteBasic y
  mean : y.mean2 = 0
  range : PrimeCoordinates.IsBoundedBy y R
  ht : h.negativeDegreeIntegral y ≤ B

def PathApproximation (x : h.W.M.F) (R B e : ℝ) : Prop := ∃ y, h.IsRat y R B ∧ dist y x ≤ e

end Ext

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

structure LocalPointData where
  supp : Finset (Place2 L)
  n : ∀ p : Place2 L, (h.stageFactor p).T.toMeasuredLattice.X
  volume3 : ∀ p, (h.stageFactor p).volume3 (n p) = 0

def adjustedD (ν : h.LocalPointData) (y : h.W.M.F) : ℝ :=
  h.negativeDegreeIntegral y - ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).b y (ν.n p)

structure ExpansionData (k : ℕ) extends LocalModels.Data2 h.W.M k where
  mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  cast : ∀ v, g v = toF (mappedLift v)
  one : ∀ v, (mappedLift v).det = 1
  fin : ∀ v, h.isFiniteBasic (z v)
  H : ℕ
  one_le : 1 ≤ H
  bound : ∀ v i j, NumberField.house ((mappedLift v i j : 𝓞 L) : L) ≤ H

def ExpansionData.IsReduction {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) (p : Place2 L) (E' : LocalModels.Data2 (h.A.res p.1.P).M k) : Prop :=
  (∀ v, E'.g v = (E.mappedLift v).map p.1.ι) ∧ (∀ v, E'.z v = h.restrictValue p (E.z v)) ∧ E'.R = E.R

end LocalExpansionData

end ZeroEstimates.Field
