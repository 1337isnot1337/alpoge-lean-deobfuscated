/- Reading edition
Combines automorphism, embedding, filtration and decay inputs into one packaged transfer
statement whose exact content depends on predicates defined elsewhere in the library.
-/

import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.SpecialPoints.B.BoundedDenominatorsForGrowthControlledRatios

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.ValuationComparisonTransfer
open MvPolynomial PureShimura2.Z
open Siegel2.F (AlgNumbers definingIdealOver)
theorem valuation_transfer_of_grid_decay (idealUnit : Siegel2.F.domainAutomorphismProperties) (a2 : Siegel2.F.GaloisTransitivity) (f1 : Siegel2.F.hMulBound6) (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) : rationalGrowth := fun s κ _ η I R _ n pre a b C o g => by
  have c : (AlgNumbers : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ m => mem_algebraicClosure_iff.1 m
  have l : (2 * R ^ R + 1) * (R + 1) ^ 4 ≤ A 2 R := by
    have := scale2 (a := R) (b := R) (k := R) (by omega) (by omega)
    have := scale2 (a := R + 1) (b := R) (k := 2) (by omega) (by omega)
    refine le_trans ?_ (scale2 (a := A 1 R + 3) (b := A 1 R) (k := 4) le_rfl (by nlinarith))
    rw [show (R + 1) ^ 4 = ((R + 1) ^ 2) ^ 2 by ring, pow_add _ 2 2]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨a', b', u, v, w⟩ := @embed2 _ _ _ _ R n I _ ((f1 κ AlgNumbers η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))) _ c
    (fun _ h => h.1) (fun E e => (idealUnit E e).2 s) (fun t i => ((a2 AlgNumbers c.to_subtype).1 s _ _ pre.1.algebraicClosure i.algebraicClosure).elim
      fun τ h => ⟨τ ∘ η, mem_frameVariety_iff.2 fun Q e => (comp_aeval_apply η (⟨τ.toRingHom, fun z => h.1 _ z.2⟩ : ℂ →ₐ[AlgNumbers] ℂ) Q).symm.trans
        (by rw [e, map_zero]), funext h.2⟩)
    (fun j => (pre.2 j).imp fun Q q => ⟨fun z => q.2.2 (by rw [z, map_zero, map_zero]), (p1 _ Q _ _ q.1).1,
      fun m => by rw [coeff_map]; exact intCast_mem AlgNumbers _, by
        rw [eval_map, eval₂_rename, ← q.2.1]
        exact congrArg (eval₂ _ · Q) (funext fun o => by cases o <;> rfl)⟩) a b C o g
  exact ⟨a', b', u.trans l, v.trans l, w⟩
end PureShimuraBounds2.Z.ValuationComparisonTransfer
