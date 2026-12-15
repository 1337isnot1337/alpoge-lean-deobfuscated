/- Reading edition
Builds a projective limit of rescaled generated filtrations along Frobenius iterates,
identifies its generic fibers with support-fiber limits, and proves norm, pairing and
pushforward inequalities under dimension-preserving maps.
-/

module
public import P.Auxiliary.S.SupportingFiltrationsForProjective
public import P.PrimeCoordinates.S.SupportFiberLimitReparametrization
import P.PrimeCoordinates.F.FrobeniusRescaledSupportLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev FrobeniusProjectiveFiltration (M : FiniteRankModel.{0} K) := ProjectiveFiltration (FrobeniusData.iterateFrobenius2 K p) M
def projectiveLimit (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) : FrobeniusProjectiveFiltration p M :=
  haveI : Nonempty (FrobeniusProjectiveFiltration p M) := ⟨0⟩
  limUnder atTop fun f => ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • (scaledSupportData (FrobeniusData.iterateFrobenius2 K p) N z f).supportFiltration.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → TriBits M)
theorem tendsto_projective_limit : Tendsto (fun f => ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ •
    (scaledSupportData (FrobeniusData.iterateFrobenius2 K p) N z f).supportFiltration.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f) atTop (𝓝 (projectiveLimit p N z)) :=
  (AuxiliaryTheory.LocalModels.FrobeniusTheory.cauchySeq_of_pointwise_tendsto (fun f => FrobeniusTheory.rescaled_generated_satisfies_condition _ N z f)
    fun v _ => FrobeniusTheory.tendsto_rescaled_truncation _ (Fact.out : p.Prime).one_lt (z v)).tendsto_limUnder
theorem generic_fiber_projective_limit (s : OnePoint K) : (projectiveLimit p N z).eval2 s = supportFiberLimit p N z s := by
  have hf : LipschitzWith 1 (fun ξ : FrobeniusProjectiveFiltration p M => ξ.eval2 s) := LipschitzWith.mk_one fun ξ η => ProjectiveFiltration.dist_genericFiber_le ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (tendsto_projective_limit p N z)).congr
    fun f => FrobeniusTheory.generic_fiber_rescaled_generated _ N z f s) (tendsto_supportFiberLimit p N z s)
theorem projective_limit_condition : ProjectiveFiltration.IsSupportingFiltration N z (projectiveLimit p N z) :=
  AuxiliaryTheory.LocalModels.FrobeniusTheory.filtration_condition_of_tendsto (fun f => FrobeniusTheory.rescaled_generated_satisfies_condition _ N z f)
    (fun v _ => FrobeniusTheory.tendsto_rescaled_truncation _ (Fact.out : p.Prime).one_lt (z v)) (tendsto_projective_limit p N z)
theorem norm_projective_limit_eq_fiber (s : OnePoint K) : norm2 (projectiveLimit p N z) = norm2 (supportFiberLimit p N z s) := by
  rw [← generic_fiber_projective_limit p N z s, ProjectiveFiltration.normFromZero_genericFiber]
theorem projective_limit_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    projectiveLimit p {a, b} z = ProjectiveFiltration.constantLift _ (z a ⊞₂ z b) :=
  ProjectiveFiltration.ext_genericFiber _ _ fun s => by rw [generic_fiber_projective_limit, supportFiberLimit_pair p z s h, ProjectiveFiltration.genericFiber_constantLift]
theorem local_pairing_pair_sub_degree_le_gram {a b : OnePoint K} (h : a ≠ b) (x y : TriBits M) {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) :
    ProjectiveFiltration.localPairing a x ξ + ProjectiveFiltration.localPairing b y ξ - ξ.degree4 ≤ pairing2 ξ (ProjectiveFiltration.constantLift _ (x ⊞₂ y)) := by
  classical
  have H := (projective_limit_condition p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [projective_limit_pair p _ h] at H
  simpa [ProjectiveFiltration.filtrationScore, Finset.sum_pair h, h.symm] using H
theorem projective_limit_map_filtration {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) :
    projectiveLimit p N (fun v => FiniteRankModel.mapFiltration φ hφ (z v)) = (projectiveLimit p N z).hom φ hφ :=
  ProjectiveFiltration.ext_genericFiber _ _ fun s => by rw [generic_fiber_projective_limit, supportFiberLimit_map, ProjectiveFiltration.generic_fiber_hom, generic_fiber_projective_limit]
theorem projective_limit_add_cancelling_smul {n n' : TriBits M} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (a : OnePoint K → ℝ≥0) :
    projectiveLimit p N (fun v => z v ⊞₂ a v • n) = projectiveLimit p N z ⊞₂ ProjectiveFiltration.constantLift _ ((∑ v ∈ N, a v) • n) := by
  have hSumGramLeLimitGram : ∑ v ∈ N, pairing2 (z v) n ≤ pairing2 (projectiveLimit p N z) (ProjectiveFiltration.constantLift _ n) := by
    rw [inner_comm, ← ProjectiveFiltration.filtrationScore_constantLift]; exact (projective_limit_condition p N z).le _ (by simp [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift])
  refine ProjectiveFiltration.ext_genericFiber _ _ fun s => ?_
  rw [ProjectiveFiltration.genericFiber_box_of_gram_le _ _ s ?_, generic_fiber_projective_limit, generic_fiber_projective_limit, ProjectiveFiltration.genericFiber_constantLift, support_fiber_add_smul p N z s hn hk a]
  rw [ProjectiveFiltration.genericFiber_constantLift, generic_fiber_projective_limit, ProjectiveFiltration.constantLift_smul, inner_smul_right2, inner_smul_right2]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hSumGramLeLimitGram) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v hWitness => (Filtration2.IsOpposite.compatible_iff_params_ok hn).1 (hk v hWitness))
  linarith [sum_gram_le_supportFiberLimit p N z s n', Filtration2.IsOpposite.inner_add_inner_nonpos hn (supportFiberLimit p N z s)]

theorem gram_div_le_local_pairing (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : FrobeniusProjectiveFiltration p M) : pairing2 (projectiveLimit p N z) η / ξ ≤ ProjectiveFiltration.localPairing s (ξ⁻¹ • supportFiberLimit p N z s) η :=
  FrobeniusTheory.gram_div_le_local_pairing_limit _ N z (tendsto_projective_limit p N z) h2 hs (tendsto_supportFiberLimit p N z s) hξ h0 η
theorem dist_pushforward_limit_sq_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') :
    dist ((projectiveLimit p N z).pushforward2 d) (projectiveLimit p N fun v => d.toFiltration3 (z v)) ^ 2 ≤
      norm2 (projectiveLimit p N fun v => d.toFiltration3 (z v)) ^ 2 - norm2 (projectiveLimit p N z) ^ 2 := by
  have H := projective_limit_condition p N z
  obtain ⟨hfin, hIndexWeightEq⟩ := ProjectiveFiltration.finiteDegree_pushforward_and_score_le N z d H.fin
  have hs := (projective_limit_condition p N fun v => d.toFiltration3 (z v)).twice_score_sub_norm_sq_le hfin
  rw [(ProjectiveFiltration.pushforward_gram_le_and_norm_eq (projectiveLimit p N z) (projectiveLimit p N z) d).2] at hs
  linarith [H.eq]
private theorem gram_pushforward_fiber_lower_bound {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : norm2 (projectiveLimit p N z) ^ 2 - (N.card - 2) * (norm2 (projectiveLimit p N z) *
      (norm2 (projectiveLimit p N fun v => d.toFiltration3 (z v)) - norm2 (projectiveLimit p N z))) ≤
        pairing2 (d.toFiltration3 (supportFiberLimit p N z s)) (((projectiveLimit p N z).pushforward2 d).eval2 s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have hProjectiveLimitBound := gram_div_le_local_pairing p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (projectiveLimit p N z)
  rw [inner_self, div_le_iff₀ hcpos] at hProjectiveLimitBound
  have e : ∀ v ∈ N, Function.update z s (c⁻¹ • supportFiberLimit p N z s) v = z v := fun v hWitness =>
    Function.update_of_ne (by rintro rfl; exact hs hWitness) _ _
  have H := projective_limit_condition p N z
  have D1 := AuxiliaryTheory.LocalModels.FrobeniusTheory.filtration_score_insert hs e (projectiveLimit p N z)
  obtain ⟨hfin, hIndexWeightEq⟩ := ProjectiveFiltration.finiteDegree_pushforward_and_score_le (insert s N) (Function.update z s (c⁻¹ • supportFiberLimit p N z s)) d H.fin
  have D2 := AuxiliaryTheory.LocalModels.FrobeniusTheory.filtration_score_insert hs (fun v hWitness => congrArg d.toFiltration3 (e v hWitness)) ((projectiveLimit p N z).pushforward2 d)
  simp only [Function.update_self] at D1 D2
  have cf := ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := (projectiveLimit p N z).pushforward2 d) (s := s) (z := d.toFiltration3 (c⁻¹ • supportFiberLimit p N z s))
  rw [d.transfer_smul, inner_smul_left2, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (projective_limit_condition p N fun v => d.toFiltration3 (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (abs_inner_le_norm_mul_norm ((projectiveLimit p N z).pushforward2 d) (projectiveLimit p N fun v => d.toFiltration3 (z v)))
  rw [(ProjectiveFiltration.pushforward_gram_le_and_norm_eq (projectiveLimit p N z) (projectiveLimit p N z) d).2] at hcs
  rw [d.transfer_smul] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
theorem mapped_fiber_comparison {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := norm2 (supportFiberLimit p N z s)
    let S' := norm2 (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s)
    dist (d.toFiltration3 (supportFiberLimit p N z s)) (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have hip := gram_pushforward_fiber_lower_bound p N z d h3 hs
  have h2 := dist_pushforward_limit_sq_le p N z d
  rw [norm_projective_limit_eq_fiber p N z s, norm_projective_limit_eq_fiber p N _ s] at hip h2
  have h1 : dist (d.toFiltration3 (supportFiberLimit p N z s)) (((projectiveLimit p N z).pushforward2 d).eval2 s) ^ 2 ≤ 2 * (N.card - 2) * (S * (S' - S)) := by
    rw [dist_sq_eq_norm_sq_sub_inner, d.normOf_transfer, ProjectiveFiltration.normFromZero_genericFiber, (ProjectiveFiltration.pushforward_gram_le_and_norm_eq (projectiveLimit p N z) (projectiveLimit p N z) d).2, norm_projective_limit_eq_fiber p N z s]
    linarith
  refine (dist_triangle _ _ _).trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt h1)) ?_)
  rw [← generic_fiber_projective_limit]
  exact (ProjectiveFiltration.dist_genericFiber_le _ _ s).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
theorem map_fiber_eq_of_norm_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : norm2 (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s) ≤ norm2 (supportFiberLimit p N z s)) :
    d.toFiltration3 (supportFiberLimit p N z s) = supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s := by
  have he : norm2 (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s) = norm2 (supportFiberLimit p N z s) := le_antisymm h (norm_support_fiber_le_of_map p N z s d s)
  simpa [he] using mapped_fiber_comparison p N z d h3 hs
end AuxiliaryTheory.PrimeCoordinates
