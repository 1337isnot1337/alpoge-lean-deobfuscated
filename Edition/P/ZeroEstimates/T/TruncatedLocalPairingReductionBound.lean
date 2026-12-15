/- Reading edition
Bounds the truncated local pairing of a saturated filtration along a unimodular matrix
chart by the reduced filtration fiber Gram pairing plus a chart correction term.
-/

module
public import P.ZeroEstimates.T.TruncatedLocalPairingReductionBounds
public import P.ZeroEstimates.R.ReductionOfIntegerStepsAndJets
public import P.Auxiliary.J.JetIntersectionAndLocalPairingBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem truncatedLocalPairing_le_gram_add (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {y : M.F} {n : ℕ} (hy : IsIntegerStep y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.truncatedLocalPairing (toF g) y n ≤ pairing2 (Z.restrictValue y) (Z.filtrationFiber c (kernelVector (chartMatrix x))) + Z.filtrationDefect c x q := by
  have hG := Z.filtration_truncatedLocalPairing_le c hg hgx hy hq
  have hd : (chartMatrix x).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hyR := Z.isIntegerStep_reduce hy
  rw [← SaturatedFiltration.localPairing_eq_truncated hd (Z.reduceSaturatedFiltration c) hyR] at hG
  have hf := SaturatedFiltration.local_pairing_le_fiber_gram hd (Z.reduceSaturatedFiltration c) (Z.restrictValue y)
  have he : Z.filtrationFiber c (kernelVector (chartMatrix x)) = (Z.reduceSaturatedFiltration c).eval2 (kernelVector (chartMatrix x)) := rfl
  rw [he]
  linarith

end ReductionData6

end ZeroEstimates.Field
