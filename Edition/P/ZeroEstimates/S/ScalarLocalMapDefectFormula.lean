/- Reading edition
Computes the local map defect at a prime of scalar multiplication by a nonzero algebraic
integer as the prime valuation of its norm times submodule dimension.
-/

module
public import P.ZeroEstimates.G.GaloisActionOnSubmodules

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem local_defect_scalar_matrix (ℓ : Nat.Primes) (S : h.W.M.Sub κ) (a : 𝓞 L) (ha : a ≠ 0) :
    h.A.localMapDefect ℓ (reg2 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteRankModel.size2 S) :=
  h.scalar ℓ S a ha

end Ext

end ZeroEstimates.Field
