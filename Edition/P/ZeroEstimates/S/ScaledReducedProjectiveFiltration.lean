/- Reading edition
Defines the rescaled reduced projective filtration attached to a saturated filtration and
derives scaling formulas for its fibers, local pairings, norm from zero, finite-degree
property, and degree.
-/

module
public import P.ZeroEstimates.P.ProjectiveFiltrationReduction
public import P.Auxiliary.P.ProjectiveFiltrationLocalPairing

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

def normalizedProjectiveFiltration (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) : ProjectiveFiltration (primeFrobeniusData P) R := ((k : ℝ≥0) * a₀)⁻¹ • Z.projectiveReduction c

theorem scaledReduced_genericFiber (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (algClosureZMod P)) :
    (Z.normalizedProjectiveFiltration c k a₀).eval2 s = ((k : ℝ≥0) * a₀)⁻¹ • Z.filtrationFiber c (point2 s) := by
  simp only [normalizedProjectiveFiltration, ProjectiveFiltration.eval_smul_of_ne_zero, Z.genericFiber_projectiveReduction]

theorem localPairing_scaledReduced (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (algClosureZMod P)) (z : R.F) :
    ProjectiveFiltration.localPairing s z (Z.normalizedProjectiveFiltration c k a₀) = ProjectiveFiltration.localPairing s z (Z.projectiveReduction c) / ((k : ℝ) * a₀) := by
  rw [normalizedProjectiveFiltration, ProjectiveFiltration.local_pairing_smul_right, div_eq_inv_mul]
  push_cast
  ring

theorem normFromZero_scaledReduced (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) :
    norm2 (Z.normalizedProjectiveFiltration c k a₀) = norm2 (Z.projectiveReduction c) / ((k : ℝ) * a₀) := by
  rw [normalizedProjectiveFiltration, normOf_smul, div_eq_inv_mul]
  push_cast
  ring

theorem scaledReduced_hasFiniteDegree (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) : (Z.normalizedProjectiveFiltration c k a₀).HasFiniteDegree2 := by
  unfold ProjectiveFiltration.HasFiniteDegree2
  rw [normalizedProjectiveFiltration, ProjectiveFiltration.extended_degree_smul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Z.projectiveReduction_finite_degree_le c).1

theorem scaledReduced_degree (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) :
    (Z.normalizedProjectiveFiltration c k a₀).degree4 = (Z.projectiveReduction c).degree4 / ((k : ℝ) * a₀) := by
  unfold ProjectiveFiltration.degree4
  rw [normalizedProjectiveFiltration, ProjectiveFiltration.extended_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, div_eq_inv_mul]
  push_cast
  ring

end ReductionData6

end ZeroEstimates.Field
