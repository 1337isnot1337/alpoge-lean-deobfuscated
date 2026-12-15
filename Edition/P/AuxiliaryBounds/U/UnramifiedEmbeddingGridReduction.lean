/- Reading edition
Proves that the embedding kernel is prime and uses chosen auxiliary data at an unramified
prime to construct grid geometry and residue reduction.
-/

module
public import P.AuxiliaryBounds.I.IdempotentLiftsAtPrimeIdeals
public import P.AuxiliaryBounds.R.ResidueReductionOfSubobjects

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem embeddingPrime_isPrime (p : Place2 L) : p.1.kernelIdeal2.IsPrime := RingHom.ker_isPrime p.1.ι

def placeDataOfPrime {P : Nat.Primes} (hP : Good L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPMem2 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    h.PrimeIdempotentData P 𝔓 :=
  (PrimeIdempotentData.nonempty_of_card_le2 h hP 𝔓 hPMem2).some

def embeddingPrimeData (p : Place2 L) : h.PrimeIdempotentData p.1.P p.1.kernelIdeal2 :=
  haveI := embeddingPrime_isPrime p
  h.placeDataOfPrime p.2 p.1.kernelIdeal2 (natCast_mem_ker p.1.ι)

def embeddingGridGeometry (p : Place2 L) : IntegralModelData L (𝓞 L) h.W.M p.1.P p.1.kernelIdeal2 :=
  h.frobeniusLiftData p (h.embeddingPrimeData p).placeData (h.embeddingPrimeData p).ε (h.embeddingPrimeData p).hε (h.embeddingPrimeData p).hkAux4 (h.embeddingPrimeData p).hε0 (h.embeddingPrimeData p).hu
    (h.embeddingPrimeData p).hu' (h.embeddingPrimeData p).hcard

def embeddingReduction (p : Place2 L) : ReductionData6 (h.embeddingGridGeometry p) p.1.ι (h.A.res p.1.P).M :=
  h.reductionMapData p (h.embeddingPrimeData p).placeData (h.embeddingPrimeData p).ε (h.embeddingPrimeData p).hε (h.embeddingPrimeData p).hkAux4 (h.embeddingPrimeData p).hε0 (h.embeddingPrimeData p).hu
    (h.embeddingPrimeData p).hu' (h.embeddingPrimeData p).hcard

end Ext

end ZeroEstimates.Field
