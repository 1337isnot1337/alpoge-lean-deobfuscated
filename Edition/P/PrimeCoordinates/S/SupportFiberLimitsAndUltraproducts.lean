/- Reading edition
Proves supportFiberLimit commutes with flag gradedFiltration and flag ultralimit pushforwards
under upper Gram bounds, and with ultralimits of uniformly approximable families in
bounded-mass2 models. Bounds truncation and small-relativeDimension quotient distances.
-/

module

public import P.Auxiliary.S.SubquotientMapsAndFiltrationLimits
public import P.PrimeCoordinates.S.SupportFiberLimitAdditivity
import P.PrimeCoordinates.U.UltraproductSupportFiberApproximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → UnitFiltration M) (s : OnePoint K)
theorem gram_step_indicator_le_of_gram_le {V : UnitFiltration M} (h : pairing2 V (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 V (z v)) (a : ℝ) :
    pairing2 (Filtration2.indicator2 (V.step a)) (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 (Filtration2.indicator2 (V.step a)) (z v) :=
  Filtration2.gram_indicator_le_sum N (fun _ => SupportFiberLimits.sum_gram_le_gram_support_fiber p N z s _) (firstMoment_supportFiberLimit p N z s) h a
theorem graded_filtration_support_fiber_limit (C : M.DescendingFlag)
    (h : ∀ j, pairing2 (Filtration2.indicator2 (C.c j)) (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 (Filtration2.indicator2 (C.c j)) (z v)) :
    C.gradedFiltration (supportFiberLimit p N z s) = supportFiberLimit p N (fun v => C.gradedFiltration (z v)) s := by
  obtain ⟨ρ, hρ⟩ := exists_gradedMap_component_maps C
  refine Filtration2.eq_of_step_le_of_firstMoment_ge (SupportFiberLimits.support_fiber_step_le_of_joint_maps p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.gradedFiltration x).firstMoment = x.firstMoment := fun x => Filtration2.firstMoment_map2 _ _ _ x
  simp only [firstMoment_supportFiberLimit, mean, le_refl]
theorem support_fiber_small_quotient_dist_le {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : UnitSubobject M, FiniteRankModel.relativeDimension O ≤ δ →
    dist (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top (z v)) s) (subquotientFiltration ⊤ O le_top (supportFiberLimit p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := SupportFiberLimits.exists_truncation_approx N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → UnitFiltration M, w = fun v => (z v).truncate2 A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, norm2 (w v)) := ⟨_, rfl⟩
  have hBNonneg : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => normOf_nonneg _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (dist_supportFiberLimit_le p N (fun v => subquotientFiltration ⊤ O le_top (z v)) (fun v => subquotientFiltration ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => dist_subquotient_le _ _ _ _ _)
  have h₂ := (dist_subquotient_le ⊤ O le_top _ _).trans (dist_supportFiberLimit_le p N z w s)
  have h₃ : dist (subquotientFiltration ⊤ O le_top (supportFiberLimit p N w s)) (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((SupportFiberLimits.quotient_support_fiber_dist_sq_le p N w s A.coe_nonneg (fun v _ => hw ▸ Filtration2.truncate_supportedIn _ _) O).trans ?_)
    have root : √(FiniteRankModel.relativeDimension O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (FiniteRankModel.relativeDimension O)]
  have h₄ := dist_triangle4 (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top (z v)) s)
    (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top (w v)) s) (subquotientFiltration ⊤ O le_top (supportFiberLimit p N w s)) (subquotientFiltration ⊤ O le_top (supportFiberLimit p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem support_fiber_truncation_error_le (A : ℝ≥0) : dist (supportFiberLimit p N z s) ((supportFiberLimit p N z s).truncate2 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).truncate2 A) := by
  have hTruncBound : (supportFiberLimit p N (fun v => (z v).truncate2 A) s).SupportedIn (N.card * A : ℝ≥0) := by
    simpa using SupportFiberLimits.bounded_supportFiberLimit p N (fun v => (z v).truncate2 A) s fun v _ => Filtration2.truncate_supportedIn (z v) A
  exact (Filtration2.dist_truncate_le_two_mul hTruncBound).trans (mul_le_mul_of_nonneg_left (dist_supportFiberLimit_le p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{0} K} {M' : FiniteRankModel.{0} K} (U : FiniteRankModel.UltraLimit 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).mass2 ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem uniformly_approx_support_fiber_limit (hx : ∀ v ∈ N, uniformlyApproximableAlong 𝒰 (x v)) : uniformlyApproximableAlong 𝒰 fun i => supportFiberLimit p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := exists_common_truncation_finset N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (support_fiber_truncation_error_le p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem ultraproduct_filtration_support_fiber (hx : ∀ v ∈ N, uniformlyApproximableAlong 𝒰 (x v)) (y : OnePoint K → UnitFiltration M') (hy : ∀ v ∈ N, isUltraproductFiltration U (x v) (y v)) :
    isUltraproductFiltration U (fun i => supportFiberLimit p N (fun v => x v i) s) (supportFiberLimit p N y s) := by
  obtain ⟨H, hH⟩ := (uniformly_approx_support_fiber_limit p N s hC x hx).exists_ultraproduct_filtration U hC
  suffices h : ∀ ε > 0, dist H (supportFiberLimit p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, hWProp⟩ := SupportFiberLimits.exists_scaled_integerStep_approx p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have hQNeZero : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (uniformly_approximable_of_bounded fun i => SupportFiberLimits.bounded_of_integerStep (hw v i)).exists_ultraproduct_filtration U hC
  have lim := SupportFiberLimits.ultraproduct_scaled_support_fiber p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at hWProp lim
  have hScaledMem : ∀ v, uniformlyApproximableAlong 𝒰 fun i => Q • w v i := fun v =>
    uniformly_approximable_of_bounded (R := Q * R) fun i => (SupportFiberLimits.bounded_of_integerStep (hw v i)).smul Q
  have h₁ : dist H (supportFiberLimit p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.dist_le2 hC (uniformly_approx_support_fiber_limit p N s hC x hx) (uniformly_approx_support_fiber_limit p N s hC _ fun v _ => hScaledMem v) lim <| hWProp.mono fun i hi =>
      (dist_supportFiberLimit_le p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (supportFiberLimit p N y s) (supportFiberLimit p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (dist_supportFiberLimit_le p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v hWitness =>
      (hy v hWitness).dist_le2 hC (hx v hWitness) (hScaledMem v) ((hW v).smul hQNeZero) (hWProp.mono fun i hi => hi v hWitness)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (supportFiberLimit p N y s) (supportFiberLimit p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.AuxiliaryTheory.LocalModels.is_ultraproduct_iff_eq_limit {x : ∀ i, (M i).F} (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) (y : M'.F) : isUltraproductFiltration U x y ↔ y = U.ultralimitFiltration x := by
  have key : ∀ A : ℝ → (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.submoduleClass fun i => (x i).step b := fun A hA b => by
    rw [show A b = SubmoduleModel.piSub fun i => (x i).step b from SubmoduleModel.Sub.ext fun w => (hA b w).trans SubmoduleModel.mem_piSub.symm]; rfl
  constructor
  · intro h
    refine Filtration2.ext (funext fun a => ?_)
    rw [h (fun b => SubmoduleModel.piSub fun i => (x i).step b) (fun _ _ => SubmoduleModel.mem_piSub) a, (U.latticeUltraproduct Unit).ultraproduct_step hx]
    rfl
  · rintro rfl A hA a
    rw [(U.latticeUltraproduct Unit).ultraproduct_step hx]
    simp only [key A hA, FiniteRankModel.UltraLimit.lattice_ultraproduct_class]
theorem support_fiber_limit_ultralimit (hx : ∀ v ∈ N, Filtration2.uniformlyApproximableAlong 𝒰 (x v)) :
    supportFiberLimit p N (fun v => U.ultralimitFiltration (x v)) s = U.ultralimitFiltration fun i => supportFiberLimit p N (fun v => x v i) s :=
  (is_ultraproduct_iff_eq_limit U (uniformly_approx_support_fiber_limit p N s hC x hx) _).1
    (ultraproduct_filtration_support_fiber p N s U hC x hx _ fun v hWitness => (is_ultraproduct_iff_eq_limit U (hx v hWitness) _).2 rfl)
end Ultra
theorem flag_pushforward_support_fiber_limit {I : Type} {𝒰 : Ultrafilter I} (C : I → M.DescendingFlag) {M' : FiniteRankModel.{0} K}
    (U : FiniteRankModel.UltraLimit 𝒰 (fun i => (C i).gradedModel) M') {V : UnitFiltration M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : pairing2 V (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 V (z v)) :
    (U.pushforward2 fun i => (C i).pushforward2).toFiltration3 (supportFiberLimit p N z s) =
      supportFiberLimit p N (fun v => (U.pushforward2 fun i => (C i).pushforward2).toFiltration3 (z v)) s := by
  simp only [U.pushforward_eq_ultralimitFiltration]
  rw [support_fiber_limit_ultralimit p N s U (fun i => (C i).pushforward2.mass2.le) (fun v i => (C i).pushforward2.toFiltration3 (z v))
    fun v _ => FiniteRankModel.UltraLimit.uniformlyApproximable_mapFiltration _ _]
  congr 1
  funext i
  refine graded_filtration_support_fiber_limit p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [Filtration2.indicator_top, Filtration2.inner_const_left, one_mul, firstMoment_supportFiberLimit, le_refl]
  · simp only [Filtration2.indicator_bot, inner_zero_left2, Finset.sum_const_zero, le_refl]
  · exact gram_step_indicator_le_of_gram_le p N z s h t
end AuxiliaryTheory.PrimeCoordinates
