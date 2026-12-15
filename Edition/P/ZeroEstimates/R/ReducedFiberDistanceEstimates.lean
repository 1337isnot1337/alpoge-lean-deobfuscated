/- Reading edition
Combines a general squared-distance inequality in terms of local pairings with a lower
bound on the local pairing of a scaled projective reduction to control the squared
distance between a reduced fiber and an approximating filtration.
-/

module
public import P.ZeroEstimates.S.ScaledReductionPairingAndDegreeBounds
import P.Auxiliary.G.GenericFiberFrobeniusScaling
import P.Auxiliary.S.SaturatedFiltrationLocalPairing
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.F.FiltrationConeAndOppositePairs
import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem ProjectiveFiltration.dist_genericFiber_sq_le {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {N : FiniteRankModel.{0} K} (ξ : ProjectiveFiltration Λ N)
    (x : OnePoint K) (Φ : N.F) {a₀ : ℝ≥0} (ha : 0 < a₀) :
    dist (ξ.eval2 x) Φ ^ 2 ≤ norm2 Φ ^ 2 + norm2 ξ ^ 2 - 2 * ProjectiveFiltration.localPairing x (a₀ • Φ) ξ / a₀ := by
  have h1 := ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := ξ) (s := x) (z := a₀ • Φ)
  rw [MetricCone.inner_smul_left2] at h1
  have ha' : (0 : ℝ) < a₀ := ha
  have h2 : ProjectiveFiltration.localPairing x (a₀ • Φ) ξ / a₀ ≤ pairing2 Φ (ξ.eval2 x) := by
    rw [div_le_iff₀ ha']; linarith
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, ProjectiveFiltration.normFromZero_genericFiber, MetricCone.inner_comm (ξ.eval2 x) Φ, mul_div_assoc]
  linarith

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem le_localPairing_scaledReduction_smul {k : ℕ} (D : LocalModels.Data2 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) (a₀ : ℝ≥0)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x)
    (hoff : D.IsAdapted (kernelVector (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ} (hOr : Z.filtrationDefect D.supportFiltration x q ≤ Or)
    {Φ : R.F} {e₁ : ℝ} (he : dist (Z.restrictValue ((k : ℝ≥0)⁻¹ • D.supportFiltration.eval2 (kernelVector (toF g)))) (a₀ • Φ) ≤ e₁)
    {t : ℝ≥0} (ht : t ≤ a₀) :
    t * (norm2 (D.supportFiltration.eval2 (kernelVector (toF g))) ^ 2 / k - Or - e₁ * norm2 (Z.projectiveReduction D.supportFiltration)) / ((k : ℝ) * a₀ ^ 2) ≤
      ProjectiveFiltration.localPairing x (t • Φ) (Z.normalizedProjectiveFiltration D.supportFiltration k a₀) := by
  have hOneLeK : 1 ≤ k := by omega
  have hkNeZero : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hDetNe : (toF g : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    rw [show (toF g : Matrix (Fin 2) (Fin 2) 𝔽) = (algebraMap O 𝔽).mapMatrix g from rfl, ← RingHom.map_det, hg,
      map_one]
    exact one_ne_zero
  have hct := degree_div_le_eval D hk hDetNe hoff (k : ℝ≥0) (by push_cast; linarith) hkNeZero D.supportFiltration
  rw [SaturatedFiltration.generic_self_eq_fiber_norm_sq (c := D.supportFiltration) hoff.1, NNReal.coe_natCast] at hct
  have hI := D.supportFiltration_eval_boundedBy hoff.1
  have hRadiusLe : (D.degree2 : ℝ) ≤ k * R₀ := by
    have : D.degree2 ≤ k * R₀ := by
      unfold LocalModels.Data2.degree2
      calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
        _ = k * R₀ := by simp
    exact_mod_cast this
  have hinv : ((k : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero hkNeZero
  have hlo : ((k : ℝ≥0)⁻¹ • D.supportFiltration.eval2 (kernelVector (toF g))).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [Filtration2.smul_step_of_ne_zero hinv]
    apply top_unique
    rw [← hI.2.1]
    apply (D.supportFiltration.eval2 (kernelVector (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • D.supportFiltration.eval2 (kernelVector (toF g))).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [Filtration2.smul_step_of_ne_zero hinv]
    apply bot_unique
    rw [← hI.2.2]
    apply (D.supportFiltration.eval2 (kernelVector (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK
    nlinarith
  have hZEst := Z.localPairing_le_projRed D.supportFiltration hg hgx hlo hhi (q := q) (by omega)
  have hlip := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (ξ := Z.projectiveReduction D.supportFiltration) (s := x)
    (z := Z.restrictValue ((k : ℝ≥0)⁻¹ • D.supportFiltration.eval2 (kernelVector (toF g)))) (z' := a₀ • Φ)
  have hn := MetricCone.normOf_nonneg (Z.projectiveReduction D.supportFiltration)
  have h5 := mul_le_mul_of_nonneg_right he hn
  have hA : norm2 (D.supportFiltration.eval2 (kernelVector (toF g))) ^ 2 / k - Or - e₁ * norm2 (Z.projectiveReduction D.supportFiltration) ≤
      ProjectiveFiltration.localPairing x (a₀ • Φ) (Z.projectiveReduction D.supportFiltration) := by linarith
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a₀ by simp) with ha | ha
  · have htZero : t = 0 := le_antisymm (by rw [ha]; exact ht) (by simp)
    subst htZero
    rw [MetricCone.zero_smul2, ProjectiveFiltration.local_pairing_zero_left]
    simp
  · have ha' : (0 : ℝ) < a₀ := ha
    set s : ℝ≥0 := t / a₀ with hs
    have hs1 : s ≤ 1 := div_le_one_of_le₀ ht (by simp)
    have hFlowEq : CompleteCATZeroSpace.interp (0 : R.F) (a₀ • Φ) (s : ℝ) = t • Φ := by
      rw [MetricCone.MetricCone2.geodesic_zero_left _ hs1, smul_smul, hs, div_mul_cancel₀ t ha.ne']
    have hFlowAux := ProjectiveFiltration.local_pairing_concave (ξ := Z.normalizedProjectiveFiltration D.supportFiltration k a₀) (s := x) 0 (a₀ • Φ) (s : ℝ)
      ⟨s.2, by exact_mod_cast hs1⟩
    simp only at hFlowAux
    rw [hFlowEq, ProjectiveFiltration.local_pairing_zero_left, mul_zero, zero_add, Z.localPairing_scaledReduced] at hFlowAux
    have hsEq : (s : ℝ) = t / a₀ := by rw [hs, NNReal.coe_div]
    rw [hsEq] at hFlowAux
    have hka : (0 : ℝ) < k * a₀ := mul_pos hKPos ha'
    calc (t : ℝ) * (norm2 (D.supportFiltration.eval2 (kernelVector (toF g))) ^ 2 / k - Or - e₁ * norm2 (Z.projectiveReduction D.supportFiltration)) / (k * a₀ ^ 2)
        = (t / a₀) * ((norm2 (D.supportFiltration.eval2 (kernelVector (toF g))) ^ 2 / k - Or - e₁ * norm2 (Z.projectiveReduction D.supportFiltration)) /
            (k * a₀)) := by field_simp
      _ ≤ (t / a₀) * (ProjectiveFiltration.localPairing x (a₀ • Φ) (Z.projectiveReduction D.supportFiltration) / (k * a₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hka.le) (by positivity)
      _ ≤ ProjectiveFiltration.localPairing x (t • Φ) (Z.normalizedProjectiveFiltration D.supportFiltration k a₀) := hFlowAux

theorem dist_scaledReduction_fiber_sq_le {k : ℕ} (D : LocalModels.Data2 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {a₀ : ℝ≥0} (ha : 0 < a₀) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (algClosureZMod P)}
    (hgx : g.map ι = chartMatrix x) (hoff : D.IsAdapted (kernelVector (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ}
    (hOr : Z.filtrationDefect D.supportFiltration x q ≤ Or) {Φ : R.F} {e₁ : ℝ}
    (he : dist (Z.restrictValue ((k : ℝ≥0)⁻¹ • D.supportFiltration.eval2 (kernelVector (toF g)))) (a₀ • Φ) ≤ e₁) :
    dist ((Z.normalizedProjectiveFiltration D.supportFiltration k a₀).eval2 x) Φ ^ 2 ≤ norm2 Φ ^ 2 + norm2 (Z.normalizedProjectiveFiltration D.supportFiltration k a₀) ^ 2 -
      2 * ((norm2 (D.supportFiltration.eval2 (kernelVector (toF g))) ^ 2 / k - Or - e₁ * norm2 (Z.projectiveReduction D.supportFiltration)) / ((k : ℝ) * a₀ ^ 2)) := by
  have h := Z.le_localPairing_scaledReduction_smul D hk hR a₀ hg hgx hoff hq hOr he (le_refl a₀)
  have h2 := ProjectiveFiltration.dist_genericFiber_sq_le (Z.normalizedProjectiveFiltration D.supportFiltration k a₀) x Φ ha
  have ha' : (0 : ℝ) < a₀ := ha
  have h3 : (norm2 (D.supportFiltration.eval2 (kernelVector (toF g))) ^ 2 / k - Or - e₁ * norm2 (Z.projectiveReduction D.supportFiltration)) / ((k : ℝ) * a₀ ^ 2) ≤
      ProjectiveFiltration.localPairing x (a₀ • Φ) (Z.normalizedProjectiveFiltration D.supportFiltration k a₀) / a₀ := by
    rw [le_div_iff₀ ha']
    calc _ = (a₀ : ℝ) * (norm2 (D.supportFiltration.eval2 (kernelVector (toF g))) ^ 2 / k - Or - e₁ * norm2 (Z.projectiveReduction D.supportFiltration)) /
          ((k : ℝ) * a₀ ^ 2) := by ring
      _ ≤ _ := h
  rw [mul_div_assoc] at h2
  linarith

end ReductionData6

end ZeroEstimates.Field
