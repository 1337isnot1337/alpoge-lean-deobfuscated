/- Reading edition
Defines the layered power-of-P moduli indexed by depth, the digitwise difference of two
arrays, and two lift constructions assembling a matrix reduction with a high-order part or
a matrix correction.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

def levelModulus (E : ZeroDensityData2 L) (j : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - j * E.υ)

instance levelModulus_neZero (E : ZeroDensityData2 L) (j : ℕ) : NeZero (levelModulus E j) :=
  ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def subCastVal {D : Type} {q q' : ℕ} (X : SampleDomain → ResidueVector D q) (Y : SampleDomain → ResidueVector D q') : SampleDomain → ResidueVector D q :=
  fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)

def hGApprox (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ}
    (D : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)) : ι → SampleDomain → ResidueVector E.w.D E.top :=
  fun i ω j => (((E.matrixCombine G r D i ω j).val + E.P ^ r * (H i ω j).val : ℕ) : ZMod E.top)

def shiftByMatrix (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {q : ι → ℕ}
    (Y : ι → SampleDomain → ResidueVector E.w.D E.top) (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) : ι → SampleDomain → ResidueVector E.w.D E.top :=
  fun i ω j => Y i ω j + ∑ l, (G i l : ZMod E.top) * (((X l ω j).val : ℕ) : ZMod E.top)

end Moduli

end ZetaTheory.ZeroDensityData2

end
