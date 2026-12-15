/- Reading edition
Proves that an invertible matrix has a nonzero first row kernel vector and bounds the
squared distance between normalized reduced and chart filtrations.
-/

module
public import P.ZeroEstimates.L.LocalPairingReductionUpperBounds
public import P.ZeroEstimates.R.ReducedFiberInvariantEquality
public import P.Auxiliary.S.SupportDataAndPolynomialFamiliesPart2
import P.AuxiliaryBounds.U.UnitMassFiltrationBounds
import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
import P.ZeroEstimates.R.ReductionOfFiltrationOperations
import P.Auxiliary.G.GenericFiberFrobeniusScaling
import P.Auxiliary.S.SaturatedFiltrationLocalPairing

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem kernel_vector_ne_zero_of_det_ne_zero {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    kernelVector g ≠ 0 := by
  intro h0
  simp only [kernelVector, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
  exact hg (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem dist_sq_reduced_chart_le_order_bound {k : ℕ} (D : LocalModels.Data2 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x)
    (hoff : D.IsAdapted (kernelVector (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) :
    dist (Z.restrictValue ((k : ℝ≥0)⁻¹ • D.supportFiltration.eval2 (kernelVector (toF g)))) ((k : ℝ≥0)⁻¹ • Z.filtrationFiber D.supportFiltration (kernelVector (chartMatrix x))) ^ 2 ≤
      2 * Z.filtrationDefect D.supportFiltration x q / k := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hDetToFNeZero : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    have h := (algebraMap O 𝔽).map_det g
    rw [hg, map_one] at h
    rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
    exact one_ne_zero
  have hd : (chartMatrix x).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hp0 : kernelVector (toF (𝔽 := 𝔽) g) ≠ 0 := kernel_vector_ne_zero_of_det_ne_zero hDetToFNeZero
  have hChartKernelNeZero : kernelVector (chartMatrix x) ≠ 0 := kernel_vector_ne_zero_of_det_ne_zero hd
  set H := D.supportFiltration.eval2 (kernelVector (toF (𝔽 := 𝔽) g)) with hH
  set F := Z.filtrationFiber D.supportFiltration (kernelVector (chartMatrix x)) with hF
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hKNe : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hInvKNeZero : (k : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero hKNe
  have h1 := degree_div_le_eval D hk hDetToFNeZero hoff (k : ℝ≥0) (by push_cast; linarith) hKNe D.supportFiltration
  have hSupportSpec := D.supportFiltration_eval_boundedBy hp0
  have hDParamLeKR : (D.degree2 : ℝ) ≤ k * R₀ := by exact_mod_cast totalRadius_le_mul D hR
  have hTwoLeK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a : ℝ, ((k : ℝ≥0)⁻¹ • H).step a = H.step (a * k) := by
    intro a
    rw [Filtration2.smul_step_of_ne_zero hInvKNeZero]
    congr 1
    simp [div_eq_mul_inv]
  have hlo : ((k : ℝ≥0)⁻¹ • H).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [hs]
    refine top_le_iff.1 ?_
    rw [← hSupportSpec.2.1]
    apply H.anti
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • H).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [hs]
    refine le_bot_iff.1 ?_
    rw [← hSupportSpec.2.2]
    apply H.anti
    push_cast
    nlinarith
  have h2 := Z.filtration_localPairing_le_reduced D.supportFiltration hg hgx hlo hhi (q := q) (by omega)
  have h3 := SaturatedFiltration.local_pairing_le_fiber_gram hd (Z.reduceSaturatedFiltration D.supportFiltration) (Z.restrictValue ((k : ℝ≥0)⁻¹ • H))
  have hGenericFiberEqF : (Z.reduceSaturatedFiltration D.supportFiltration).eval2 (kernelVector (chartMatrix x)) = F := rfl
  rw [hGenericFiberEqF] at h3
  have hSupportSelfEqNormSq : D.supportFiltration.genericInner D.supportFiltration = norm2 H ^ 2 := SaturatedFiltration.generic_self_eq_fiber_norm_sq D.supportFiltration hp0
  have hNormSqEq : norm2 F ^ 2 = norm2 H ^ 2 := by
    rw [Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, hF, Z.reducedFiltration_groupLaw_eq D.supportFiltration hChartKernelNeZero hp0]
  have hny : norm2 (Z.restrictValue ((k : ℝ≥0)⁻¹ • H)) = norm2 ((k : ℝ≥0)⁻¹ • H) := (Z.degree_reduce _).2
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, hny, normOf_smul, normOf_smul, inner_smul_right2]
  rw [hSupportSelfEqNormSq] at h1
  set y := Z.restrictValue ((k : ℝ≥0)⁻¹ • H)
  have hCoeInvK : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
  rw [hCoeInvK]
  have hCoeK : (((k : ℝ≥0) : ℝ≥0) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [hCoeK] at h1
  have hip : norm2 H ^ 2 / k - Z.filtrationDefect D.supportFiltration x q ≤ pairing2 y F := by linarith
  have hInvKMulK : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ hKPos.ne'
  have key : ((k : ℝ)⁻¹ * norm2 H) ^ 2 + ((k : ℝ)⁻¹ * norm2 F) ^ 2 - 2 * ((k : ℝ)⁻¹ * pairing2 y F) =
      (k : ℝ)⁻¹ * (2 * (norm2 H ^ 2 / k - pairing2 y F)) := by
    rw [mul_pow, mul_pow, hNormSqEq]; field_simp; ring
  rw [key]
  have hki : 0 < (k : ℝ)⁻¹ := inv_pos.2 hKPos
  calc (k : ℝ)⁻¹ * (2 * (norm2 H ^ 2 / k - pairing2 y F)) ≤ (k : ℝ)⁻¹ * (2 * Z.filtrationDefect D.supportFiltration x q) := by
        apply mul_le_mul_of_nonneg_left _ hki.le; linarith
    _ = 2 * Z.filtrationDefect D.supportFiltration x q / k := by field_simp

end ReductionData6

end ZeroEstimates.Field
