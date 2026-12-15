/- Reading edition
Defines reduction of subspaces at a residue embedding and proves compatibility with block
sums and an inclusion for integral matrix images.
-/

module
public import P.AuxiliaryBounds.G.GaloisAutomorphismMatrices

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def reduceSub2 {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (blockDiagonalMatrix h.ω ι κ)

variable {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P)

theorem reduceSub_blockSum2 (hP : Good L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.reduceSub2 ι (S.blockSum S') = (h.reduceSub2 ι S).blockSum (h.reduceSub2 ι S') :=
  h.red_add P hP ι S S'

theorem map_reduceSub_le_reduceSub_map (hP : Good L P) (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.reduceSub2 ι S).map (t.map ι) ≤ h.reduceSub2 ι (S.map (toF t)) :=
  h.red_shift_bounds P hP ι t S

end Ext

end ZeroEstimates.Field
