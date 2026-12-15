/- Reading edition
Bounds the degree of a rescaled projective reduction and derives lower bounds for its
local pairings, degree-adjusted local pairings, and Gram pairings with constant lifts of
reduced filtrations.
-/

module
public import P.ZeroEstimates.S.ScaledReducedProjectiveFiltration
public import P.ZeroEstimates.P.ProjectiveReductionDegreeDeficiency
public import P.ZeroEstimates.L.LocalPairingProjectiveReductionBounds
public import P.ZeroEstimates.P.ProjectiveReductionGramInequalities

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem degree_scaledReduction_le (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) : (Z.normalizedProjectiveFiltration c k a₀).degree4 ≤ c.degree4 / ((k : ℝ) * a₀) := by
  rw [Z.scaledReduced_degree]
  exact div_le_div_of_nonneg_right (Z.degree_projectiveReduction_le c) (by positivity)

theorem le_localPairing_scaledReduction (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {y : M.F} {n : ℕ} (hy : IsIntegerStep y n) {w : R.F}
    (hw : dist w (Z.restrictValue y) ≤ 3) {q : ℕ} (hq : 2 * n ≤ q) {Or : ℝ} (hOr : Z.filtrationDefect c x q ≤ Or) :
    (c.truncatedLocalPairing (toF g) y n - Or - 6 * norm2 (Z.projectiveReduction c)) / ((k : ℝ) * a₀) ≤ ProjectiveFiltration.localPairing x w (Z.normalizedProjectiveFiltration c k a₀) := by
  have h1 := Z.truncatedLocalPairing_le_projRed c hg hgx hy hq
  have h2 := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (ξ := Z.projectiveReduction c) (s := x) (z := Z.restrictValue y) (z' := w)
  have h3 : dist (Z.restrictValue y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := MetricCone.normOf_nonneg (Z.projectiveReduction c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.localPairing_scaledReduced]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem le_localPairing_sub_degree (c : SaturatedFiltration M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {y : M.F} {n : ℕ} (hy : IsIntegerStep y n) {w : R.F}
    (hw : dist w (Z.restrictValue y) ≤ 3) :
    (c.truncatedLocalPairing (toF g) y n - c.degree4 - 6 * norm2 (Z.projectiveReduction c)) / ((k : ℝ) * a₀) ≤
      ProjectiveFiltration.localPairing x w (Z.normalizedProjectiveFiltration c k a₀) - (Z.normalizedProjectiveFiltration c k a₀).degree4 := by
  have hb := Z.degree_projectiveReduction_add_sum_le c {x} (2 * n)
  rw [Finset.sum_singleton] at hb
  have h1 := Z.truncatedLocalPairing_le_projRed c hg hgx hy (le_refl (2 * n))
  have h2 := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (ξ := Z.projectiveReduction c) (s := x) (z := Z.restrictValue y) (z' := w)
  have h3 : dist (Z.restrictValue y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := MetricCone.normOf_nonneg (Z.projectiveReduction c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.localPairing_scaledReduced, Z.scaledReduced_degree, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem sum_gram_div_le_gram_constantLift {m : ℕ} (D : LocalModels.Data2 M m) (k : ℕ) (a₀ : ℝ≥0) (y : M.F) :
    (∑ v, pairing2 (D.z v) y) / ((k : ℝ) * a₀) ≤ pairing2 (Z.normalizedProjectiveFiltration D.supportFiltration k a₀) (ProjectiveFiltration.constantLift (primeFrobeniusData P) (Z.restrictValue y)) := by
  have h := Z.sum_gram_le_projectiveReduction_const D y
  rw [normalizedProjectiveFiltration, MetricCone.inner_smul_left2, div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end ReductionData6

end ZeroEstimates.Field
