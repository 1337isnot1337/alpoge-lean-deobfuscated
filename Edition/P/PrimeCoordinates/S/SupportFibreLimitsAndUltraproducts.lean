/- Reading edition
Bounds truncation and quotient errors for support fibre limits and proves compatibility
with ultralimits and graded filtrations under the respective approximation and Gram
hypotheses.
-/

module
public import P.Auxiliary.S.SubquotientFiltrationContraction
public import P.PrimeCoordinates.S.SupportFiberLimitReparametrization
import P.PrimeCoordinates.S.SupportFiberLimitRescaling

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → TriBits M) (s : OnePoint K)

private theorem two_mul_nat_mul_div_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 2 * (n * (ε / (2 * (n + 1)))) ≤ ε := by
  have h : (0 : ℝ) < 2 * (n + 1) := by positivity
  have e := div_mul_cancel₀ ε h.ne'
  nlinarith [div_pos hε h]

theorem gram_step_indicator_le_of_gram_le {V : TriBits M} (h : pairing2 V (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 V (z v)) (a : ℝ) :
    pairing2 (Filtration2.indicator2 (V.step a)) (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 (Filtration2.indicator2 (V.step a)) (z v) :=
  Filtration2.gram_indicator_le_sum N (fun _ => Approximation11.sum_gram_le_gram_support_fiber p N z s _) (firstMoment_supportFiberLimit p N z s) h a
theorem graded_filtration_support_fiber_limit (C : M.DescendingFlag)
    (h : ∀ j, pairing2 (Filtration2.indicator2 (C.c j)) (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 (Filtration2.indicator2 (C.c j)) (z v)) :
    C.gradedFiltration (supportFiberLimit p N z s) = supportFiberLimit p N (fun v => C.gradedFiltration (z v)) s := by
  obtain ⟨ρ, hρ⟩ := exists_gradedMap_component_maps C
  have hm : ∀ x : M.F, (C.gradedFiltration x).mean2 = x.mean2 := fun x => Filtration2.degree_map2 _ _ _ x
  refine Filtration2.eq_of_le_of_degree_ge (fun a => Approximation11.support_fiber_step_le_of_joint_maps p N z s (fun j : Fin C.n => C.c j.castSucc) ρ
    (C.gradedMap Unit) hρ (fun j => h j.castSucc) _ (fun _ _ => rfl) a) ?_
  simp only [hm, firstMoment_supportFiberLimit, le_refl]
theorem support_fiber_small_quotient_dist_le {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : UnitSubobject M, FiniteRankModel.size2 O ≤ δ →
    dist (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top (z v)) s) (subquotientFiltration ⊤ O le_top (supportFiberLimit p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := Approximation11.exists_truncate_rep_stepsIn N z (ε := ε / 4) (by positivity)
  set B := 2 * (N.card * (A : ℝ)) * (2 * ∑ v ∈ N, norm2 ((z v).truncate2 A))
  have hB : 0 ≤ B := by have := Finset.sum_nonneg fun v (_ : v ∈ N) => normOf_nonneg ((z v).truncate2 A); positivity
  refine ⟨(ε ^ 2 / (4 * (B + 1))) ^ 2, by positivity, fun O hO => ?_⟩
  have hr : √(FiniteRankModel.size2 O) ≤ ε ^ 2 / (4 * (B + 1)) :=
    (Real.sqrt_le_sqrt hO).trans_eq (Real.sqrt_sq (by positivity))
  have hq : B * (ε ^ 2 / (4 * (B + 1))) ≤ (ε / 2) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
  have hmid := (Approximation11.quotient_support_fiber_dist_sq_le p N (fun v => (z v).truncate2 A) s A.coe_nonneg
    (fun v _ => Filtration2.truncate_supportedIn (z v) A) O).trans ((mul_le_mul_of_nonneg_left hr hB).trans hq)
  rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero] at hmid
  have h1 := (dist_supportFiberLimit_le p N (fun v => subquotientFiltration ⊤ O le_top (z v)) (fun v => subquotientFiltration ⊤ O le_top ((z v).truncate2 A)) s).trans
    (Finset.sum_le_sum fun v _ => dist_subquotient_le ⊤ O le_top (z v) ((z v).truncate2 A))
  have h3 := (dist_subquotient_le ⊤ O le_top _ _).trans (dist_supportFiberLimit_le p N (fun v => (z v).truncate2 A) z s)
  simp only [dist_comm ((z _).truncate2 A)] at h3
  linarith [dist_triangle4 (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top (z v)) s)
    (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top ((z v).truncate2 A)) s) (subquotientFiltration ⊤ O le_top (supportFiberLimit p N (fun v => (z v).truncate2 A) s))
    (subquotientFiltration ⊤ O le_top (supportFiberLimit p N z s)), dist_comm (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top ((z v).truncate2 A)) s)
    (subquotientFiltration ⊤ O le_top (supportFiberLimit p N (fun v => (z v).truncate2 A) s))]
theorem support_fiber_truncation_error_le (A : ℝ≥0) : dist (supportFiberLimit p N z s) ((supportFiberLimit p N z s).truncate2 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).truncate2 A) := by
  have hw : (supportFiberLimit p N (fun v => (z v).truncate2 A) s).SupportedIn ((N.card * A : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact Approximation11.bounded_supportFiberLimit p N _ s fun v _ => Filtration2.truncate_supportedIn (z v) A
  exact (Filtration2.dist_truncate_le_two_mul hw).trans (by gcongr; exact dist_supportFiberLimit_le p N z _ s)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{0} K} {M' : FiniteRankModel.{0} K} (U : FiniteRankModel.UltraLimit 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).mass2 ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem uniformly_approx_support_fiber_limit (hx : ∀ v ∈ N, uniformlyApproximableAlong 𝒰 (x v)) : uniformlyApproximableAlong 𝒰 fun i => supportFiberLimit p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := exists_common_truncation_finset N hx (ε := ε / (2 * (N.card + 1))) (by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (support_fiber_truncation_error_le p N _ s A).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) zero_le_two).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact two_mul_nat_mul_div_le hε _
theorem ultraproduct_filtration_support_fiber (hx : ∀ v ∈ N, uniformlyApproximableAlong 𝒰 (x v)) (y : OnePoint K → TriBits M') (hy : ∀ v ∈ N, isUltraproductFiltration U (x v) (y v)) :
    isUltraproductFiltration U (fun i => supportFiberLimit p N (fun v => x v i) s) (supportFiberLimit p N y s) := by
  obtain ⟨L, hL⟩ := uniformlyApproximableAlong.exists_ultraproduct_filtration U hC (uniformly_approx_support_fiber_limit p N s hC x hx)
  suffices e : L = supportFiberLimit p N y s from e ▸ hL
  refine eq_of_forall_dist_le fun ε hε => ?_
  set δ := ε / (2 * (N.card + 1))
  obtain ⟨e, R, w, hw, hApproxSpec⟩ := Approximation11.exists_eventually_reindex_sequence p N hC hx (ε := δ) (by positivity)
  have hc : ((p : ℝ≥0) ^ e)⁻¹ ≠ 0 := inv_ne_zero
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have hUniformApprox2 : ∀ v, uniformlyApproximableAlong 𝒰 (w v) := fun v => uniformly_approximable_of_bounded fun i => Approximation11.supported_in_of_is_integer_step (hw v i)
  have hScaledUniformApprox : ∀ v, uniformlyApproximableAlong 𝒰 fun i => ((p : ℝ≥0) ^ e)⁻¹ • w v i := fun v =>
    uniformly_approximable_of_bounded (R := ((p : ℝ≥0) ^ e)⁻¹ * R) fun i => by
      rw [NNReal.coe_mul]; exact (Approximation11.supported_in_of_is_integer_step (hw v i)).smul _
  choose y' hy' using fun v => uniformlyApproximableAlong.exists_ultraproduct_filtration U hC (hUniformApprox2 v)
  have d1 : dist L (supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) ≤ N.card * δ := by
    refine isUltraproductFiltration.dist_le2 hC (uniformly_approx_support_fiber_limit p N s hC x hx) (uniformly_approx_support_fiber_limit p N s hC _ fun v _ => hScaledUniformApprox v) hL
      (Approximation11.ultraproduct_scaled_support_fiber p N s (fun v _ i => hw v i) (fun v _ => hy' v) e) (hApproxSpec.mono fun i hi => ?_)
    refine (dist_supportFiberLimit_le p N _ _ s).trans ((Finset.sum_le_sum hi).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have d2 : dist (supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (supportFiberLimit p N y s) ≤ N.card * δ := by
    refine (dist_supportFiberLimit_le p N _ _ s).trans
      ((Finset.sum_le_sum fun v hWitness => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [dist_comm]
    exact isUltraproductFiltration.dist_le2 hC (hx v hWitness) (hScaledUniformApprox v) (hy v hWitness) ((hy' v).smul hc) (hApproxSpec.mono fun i hi => hi v hWitness)
  linarith [dist_triangle L (supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y' v) s) (supportFiberLimit p N y s),
    two_mul_nat_mul_div_le hε N.card]
omit hC [Infinite K] in
theorem _root_.AuxiliaryTheory.LocalModels.is_ultraproduct_iff_eq_limit {x : ∀ i, (M i).F} (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (y : M'.F) : isUltraproductFiltration U x y ↔ y = U.ultralimitFiltration x := by
  have h : isUltraproductFiltration U x (U.ultralimitFiltration x) := is_ultraproduct_filtration_iff.2 fun a => (U.ultraLimitSub Unit).ultraproduct_step hx a
  exact ⟨fun h' => h'.unique2 h, fun e => e ▸ h⟩
theorem support_fiber_limit_ultralimit (hx : ∀ v ∈ N, Filtration2.uniformlyApproximableAlong 𝒰 (x v)) :
    supportFiberLimit p N (fun v => U.ultralimitFiltration (x v)) s = U.ultralimitFiltration fun i => supportFiberLimit p N (fun v => x v i) s :=
  (is_ultraproduct_iff_eq_limit U (uniformly_approx_support_fiber_limit p N s hC x hx) _).1
    (ultraproduct_filtration_support_fiber p N s U hC x hx _ fun v hWitness => (is_ultraproduct_iff_eq_limit U (hx v hWitness) _).2 rfl)
end Ultra
theorem flag_pushforward_support_fiber_limit {I : Type} {𝒰 : Ultrafilter I} (C : I → M.DescendingFlag) {M' : FiniteRankModel.{0} K}
    (U : FiniteRankModel.UltraLimit 𝒰 (fun i => (C i).inducedMap) M') {V : TriBits M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : pairing2 V (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 V (z v)) :
    (U.pushforward2 fun i => (C i).pushforward2).toFiltration3 (supportFiberLimit p N z s) =
      supportFiberLimit p N (fun v => (U.pushforward2 fun i => (C i).pushforward2).toFiltration3 (z v)) s := by
  have hgr : ∀ i, (C i).pushforward2.toFiltration3 (supportFiberLimit p N z s) = supportFiberLimit p N (fun v => (C i).pushforward2.toFiltration3 (z v)) s := fun i =>
    graded_filtration_support_fiber_limit p N z s (C i) fun j => by
      rcases hC i j with hj | hj | ⟨t, hj⟩ <;> rw [hj]
      · simp only [Filtration2.inner_indicator_top, firstMoment_supportFiberLimit, le_refl]
      · simp only [Filtration2.indicator_bot, gram_zero_left4, Finset.sum_const_zero, le_refl]
      · exact gram_step_indicator_le_of_gram_le p N z s h t
  have hDegLe : ∀ i, (C i).inducedMap.mass2 ≤ M.mass2 := fun i => by
    have hlg := (C i).pushforward2.rank_split_eq Unit ⊤; rw [(C i).pushforward2.graph_subgroup_top_eq Unit] at hlg; exact hlg.le
  rw [FiniteRankModel.UltraLimit.induced_eq_graded_filtration U _ (supportFiberLimit p N z s), funext hgr, ← support_fiber_limit_ultralimit p N s U hDegLe (fun v i => (C i).pushforward2.toFiltration3 (z v))
    fun v _ => FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration (𝒰 := 𝒰) (fun i => (C i).pushforward2) (z v)]
  exact supportFiberLimit_congr p N _ _ s fun v _ => (FiniteRankModel.UltraLimit.induced_eq_graded_filtration U _ (z v)).symm
end AuxiliaryTheory.PrimeCoordinates
