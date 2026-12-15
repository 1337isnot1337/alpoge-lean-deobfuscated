/- Reading edition
Bounds the truncated local pairing of an integer-step filtration and the full local
pairing of a bounded-support filtration against a saturated filtration by the reduced
projective local pairing plus an integrated local defect.
-/

module
public import P.ZeroEstimates.P.ProjectiveFiltrationReduction
public import P.ZeroEstimates.L.LocalPairingReductionUpperBounds
public import P.ZeroEstimates.R.ReductionOfIntegerStepsAndJets
public import P.Auxiliary.L.LocalPairingProperties

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem truncatedLocalPairing_le_projRed (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {y : M.F} {n : ℕ} (hy : IsIntegerStep y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.truncatedLocalPairing (toF g) y n ≤ ProjectiveFiltration.localPairing x (Z.restrictValue y) (Z.projectiveReduction c) + Z.filtrationDefect c x q := by
  have hd : (chartMatrix x).det ≠ 0 := by cases x <;> simp [chartMatrix, Matrix.det_fin_two]
  rw [Z.localPairing_projectiveReduction, SaturatedFiltration.localPairing_eq_truncated hd (Z.reduceSaturatedFiltration c) (Z.isIntegerStep_reduce hy)]
  exact Z.filtration_truncatedLocalPairing_le c hg hgx hy hq

theorem localPairing_le_projRed (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.localPairing (toF g) z ≤ ProjectiveFiltration.localPairing x (Z.restrictValue z) (Z.projectiveReduction c) + Z.filtrationDefect c x q := by
  rw [Z.localPairing_projectiveReduction]
  exact Z.filtration_localPairing_le_reduced c hg hgx hlo hhi hq

end ReductionData6
end ZeroEstimates.Field
