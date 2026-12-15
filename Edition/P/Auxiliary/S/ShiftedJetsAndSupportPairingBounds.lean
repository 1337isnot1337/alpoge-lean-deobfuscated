/- Reading edition
Computes first moments of coordinate and jet filtrations and uses shifted jet identities
to derive lower bounds for local pairings with support filtrations.
-/

module
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
import P.Auxiliary.H.HasseDerivativeSectionBounds
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem firstMoment_sum {J : Type} [Fintype J] (x : J → M.F) : (coordinateFiltration x).mean2 = ∑ j, (x j).mean2 := by
  have h1 : (coordinateFiltration fun _ : J => (Filtration2.const 1 : M.F)) = Filtration2.const 1 := by
    refine Filtration2.ext (funext fun a => (IsFiltration.toFiltration_step (isFiltration_sigmaTensor_steps _) a).trans ?_)
    simp only [Filtration2.step_const]
    split_ifs <;> simp [sigmaTensor_top, sigmaTensor_bot]
  have h2 := inner_coordinateFiltration (fun _ : J => (Filtration2.const 1 : M.F)) x
  rw [h1, Filtration2.inner_const_left, one_mul] at h2
  simp [h2, Filtration2.inner_const_left]

theorem mass_sub_fin (q : ℕ) : mass2 (M.Sub (Fin q)) = q * M.mass2 := by
  have h : mass2 (M.Sub (Fin q)) = FiniteRankModel.size2 (productSub fun _ : Fin q => (⊤ : M.Sub Unit)) := by
    rw [sigmaTensor_top]
    rfl
  rw [h, rank_sigmaTensor]
  simp [FiniteRankModel.mass2]

theorem firstMoment_shiftedJet (z : M.F) (q : ℕ) : (shiftedJetFiltration z q).mean2 = (shiftedJetFiltration (0 : M.F) q).mean2 + q * z.mean2 := by
  show (coordinateFiltration _).mean2 = (coordinateFiltration _).mean2 + _
  rw [firstMoment_sum, firstMoment_sum]
  simp [Filtration2.degree_translate, Filtration2.first_moment_eq_zero2, Finset.sum_add_distrib]
  ring

theorem shiftedJetFiltration_step (z : M.F) (q : ℕ) (a : ℝ) : (shiftedJetFiltration z q).step a = productSub fun i : Fin q => z.step (a - (i : ℕ)) := by
  refine (IsFiltration.toFiltration_step (isFiltration_sigmaTensor_steps _) a).trans ?_
  simp only [Filtration2.step_translate]

theorem shiftedJet_translate (z : M.F) (c : ℝ) (q : ℕ) : shiftedJetFiltration (z.translate2 c) q = (shiftedJetFiltration z q).translate2 c := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [Filtration2.step_translate, shiftedJetFiltration_step, shiftedJetFiltration_step]
  simp only [Filtration2.step_translate, sub_right_comm]

theorem smul_translate2 {L : Type*} [CompleteValuedLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : Filtration2 L) (c : ℝ) :
    t • x.translate2 c = (t • x).translate2 (t * c) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [Filtration2.smul_step_of_ne_zero ht, Filtration2.step_translate, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero ht]
  rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast ht)]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem firstMoment_jets (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.jets g hg q).mean2 = q * (c.eval2 p).mean2 := by
  rw [Filtration2.firstMoment_eq_integral_val_step, Filtration2.firstMoment_eq_integral_val_step, ← integral_const_mul]
  congr 1
  funext a
  have h1 : (c.jets g hg q).step a = (c.step a).jets g q := IsFiltration.toFiltration_step _ a
  have h2 : (c.eval2 p).step a = (c.step a).eval2 p := IsFiltration.toFiltration_step _ a
  have h3 : val ((c.step a).jets g q) = q * val ((c.step a).eval2 p) := by
    show FiniteRankModel.size2 _ = _ * FiniteRankModel.size2 _
    rw [SaturatedFamily.val_jet _ hg, SaturatedFamily.dim_eval_eq_growthRate _ hp]
  have h4 : mass2 (M.Sub Unit) = M.mass2 := rfl
  rw [h1, h2, h3, mass_sub_fin, h4]
  split_ifs <;> ring

include hg in
theorem tail_mem_jets_of_zero_prefix (𝔟 : SaturatedFamily M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.jets g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.jets g m).1 := by
  rw [← SaturatedFamily.comap_X_pow_jets 𝔟 hg m n]
  refine SubmoduleModel.Sub.mem_comap2.2 ?_
  convert hy using 1
  funext i
  simp only [act2, LinearMap.coe_mk, AddHom.coe_mk, multMatrix, ← pow_add, Polynomial.coeff_X_pow]
  by_cases hi : (i : ℕ) < n
  · rw [h i hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨i - n, by omega⟩ (fun j _ hj => by
      rw [ite_eq_right (fun e => hj (Fin.ext (by simp only; omega))), zero_smul]) (by simp)]
    rw [ite_eq_left (by simp only; omega), one_smul]
    congr 1
    ext
    simp only
    omega

variable [Infinite K] (D : Data2 M k) (hk : 2 ≤ k) (hoff : D.IsAdapted (kernelVector g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem shiftedJet_zero_add_jets (q : ℕ) : shiftedJetFiltration (0 : M.F) q ⊞₂ ξ⁻¹ • D.supportFiltration.jets g hg q = shiftedJetFiltration (ξ⁻¹ • D.supportFiltration.eval2 (kernelVector g)) q := by
  refine Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) ?_
  · rw [SubmoduleModel.Sub.le_iff_pointwise]
    rintro y ⟨hy0, hYSecond⟩
    rw [shiftedJetFiltration_step] at hy0
    rw [shiftedJetFiltration_step, mem_sigmaTensor_iff]
    have hSmulJetsStepEq : (ξ⁻¹ • D.supportFiltration.jets g hg q).step b = (D.supportFiltration.step (b * ξ)).jets g q := by
      rw [Filtration2.smul_step_of_ne_zero (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
      exact IsFiltration.toFiltration_step _ _
    rw [hSmulJetsStepEq] at hYSecond
    have hz : ∀ i : Fin q, (i : ℝ) < a → y i = 0 := fun i hi => by
      have := (mem_sigmaTensor_iff _ y).1 hy0 i
      rw [Filtration2.zero_step, ite_eq_right (by linarith), SubmoduleModel.Sub.val_bot2] at this
      exact congrFun ((Submodule.mem_bot K).1 this) ()
    obtain ⟨n, hnq, hYZeroBeforeN, hYTailSpec⟩ : ∃ n ≤ q, (∀ i : Fin q, (i : ℕ) < n → y i = 0) ∧
        ∀ i : Fin q, n ≤ (i : ℕ) → a ≤ n := by
      refine ⟨min ⌈a⌉₊ q, min_le_right _ _, fun i hi => hz i ?_, fun i hi => ?_⟩
      · exact Nat.lt_ceil.1 (lt_of_lt_of_le hi (min_le_left _ _))
      · rw [min_eq_left (by omega)]
        exact Nat.le_ceil a
    obtain ⟨m, rfl⟩ : ∃ m, q = m + n := ⟨q - n, by omega⟩
    have ht := tail_mem_jets_of_zero_prefix hg (D.supportFiltration.step (b * ξ)) hYSecond hYZeroBeforeN
    have hl := (mem_sigmaTensor_iff _ _).1 (SubmoduleModel.Sub.le_iff_pointwise.1 (jets_step_le_kernel D hk hg hoff (b * ξ) m) ht)
    intro i
    rw [Filtration2.smul_step_of_ne_zero (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
    by_cases hi : (i : ℕ) < n
    · rw [hYZeroBeforeN i hi]
      exact Submodule.zero_mem _
    · have hnCastLeI : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      have han := hYTailSpec i (not_lt.1 hi)
      have hj := hl ⟨i - n, by omega⟩
      have hyi : y ⟨n + (i - n), by     omega⟩ = y i := congrArg y (Fin.ext (by simp only; omega))
      rw [hyi] at hj
      refine SubmoduleModel.Sub.le_iff_pointwise.1 ((D.supportFiltration.eval2 (kernelVector g)).anti ?_) hj
      simp only [Nat.cast_sub (not_lt.1 hi)]
      nlinarith
  · rw [firstMoment_shiftedJet, Filtration2.degree_smul, Filtration2.degree_smul, firstMoment_jets hg D.supportFiltration hoff.1 q]
    exact le_of_eq (by push_cast; ring)

theorem gram_jets_div_le (q : ℕ) (y : Filtration2 (M.Sub (Fin q))) : pairing2 (D.supportFiltration.jets g hg q) y / ξ ≤
    pairing2 (shiftedJetFiltration (ξ⁻¹ • D.supportFiltration.eval2 (kernelVector g)) q) y - pairing2 (shiftedJetFiltration (0 : M.F) q) y := by
  rw [← shiftedJet_zero_add_jets hg D hk hoff hξ h0 q]
  have h1 := inner_box_left_of_compatible y (shiftedJetFiltration (0 : M.F) q) (ξ⁻¹ • D.supportFiltration.jets g hg q)
  rw [inner_smul_right2] at h1
  rw [inner_comm (D.supportFiltration.jets g hg q), inner_comm _ y, inner_comm _ y, div_eq_inv_mul]
  push_cast at h1
  linarith

include hg in
theorem degree_div_le_eval (c : SaturatedFiltration M) : D.supportFiltration.genericInner c / ξ ≤ c.localPairing g (ξ⁻¹ • D.supportFiltration.eval2 (kernelVector g)) := by
  refine ge_of_tendsto (SaturatedFiltration.tendsto_localPairing hg c _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h1 := gram_jets_div_le hg D hk hoff hξ h0 q (c.jets g hg q)
  have h2 := SaturatedFiltration.mul_generic_inner_le_jet_gram hg D.supportFiltration c q
  rw [le_div_iff₀ (by exact_mod_cast hq), div_mul_eq_mul_div, mul_comm]
  exact le_trans (by gcongr) h1

include hg in
theorem localPairing_lower_bound (hM : M.mass2 = 1) (z : M.F) :
    norm2 (D.supportFiltration.eval2 (kernelVector g)).center2 ^ 2 / ξ - dist z.center2 (ξ⁻¹ • (D.supportFiltration.eval2 (kernelVector g)).center2) * norm2 (D.supportFiltration.eval2 (kernelVector g)).center2
      + z.mean2 * (D.supportFiltration.eval2 (kernelVector g)).mean2 ≤ D.supportFiltration.localPairing g z := by
  have hm : mass2 (M.Sub Unit) = 1 := hM
  have hLocalPairingTranslate : ∀ (x : M.F) (t : ℝ), D.supportFiltration.localPairing g (x.translate2 t) = D.supportFiltration.localPairing g x + t *
      (D.supportFiltration.eval2 (kernelVector g)).mean2 :=
    fun x t => by
    refine tendsto_nhds_unique (SaturatedFiltration.tendsto_localPairing hg D.supportFiltration _) ?_
    refine ((SaturatedFiltration.tendsto_localPairing hg D.supportFiltration x).add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [shiftedJet_translate, Filtration2.inner_translate_left, firstMoment_jets hg D.supportFiltration hoff.1 q]
    field_simp
    ring
  have hct := degree_div_le_eval hg D hk hoff hξ h0 D.supportFiltration
  rw [SaturatedFiltration.generic_self_eq_fiber_norm_sq D.supportFiltration hoff.1] at hct
  set h := D.supportFiltration.eval2 (kernelVector g)
  have hw : (ξ⁻¹ • h).center2 = ξ⁻¹ • h.center2 := by
    rw [Filtration2.center2, Filtration2.center2, smul_translate2 (inv_ne_zero h0), Filtration2.degree_smul]
    congr 1
    ring
  have hNormSqDecomp : norm2 h ^ 2 = norm2 h.center2 ^ 2 + h.mean2 ^ 2 := by rw [Filtration2.normOf_truncation_sq hm]; ring
  have hNormHNonneg : 0 ≤ norm2 h := dist_nonneg
  have hdist : ∀ s : ℝ, dist ((ξ⁻¹ • h).translate2 s) z ^ 2 =
      dist z.center2 (ξ⁻¹ • h.center2) ^ 2 + ((ξ : ℝ)⁻¹ * h.mean2 + s - z.mean2) ^ 2 := fun s => by
    rw [Filtration2.dist_sq_eq_truncation_add_degree hm, Filtration2.truncation_translate hm, hw, Filtration2.degree_translate, Filtration2.degree_smul, hm,
        dist_comm]
    push_cast
    ring
  set A := norm2 h.center2
  set m := h.mean2
  set μ := z.mean2
  set d := dist z.center2 (ξ⁻¹ • h.center2)
  have hA : 0 ≤ A := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (d + 1)
  have hε : 0 < ε := by positivity
  have hDMulEpsilonLeDelta : d * ε ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hA' : 0 < A + ε := by positivity
  set S := √((A + ε) ^ 2 + m ^ 2)
  have hS : S ^ 2 = (A + ε) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set s := d * m / (A + ε) + μ - (ξ : ℝ)⁻¹ * m with hs
  have hlip := SaturatedFiltration.local_pairing_sub_le_dist_mul_norm hg D.supportFiltration ((ξ⁻¹ • h).translate2 s) z
  rw [SaturatedFiltration.generic_self_eq_fiber_norm_sq D.supportFiltration hoff.1, Real.sqrt_sq hNormHNonneg, hLocalPairingTranslate] at hlip
  have hD : dist ((ξ⁻¹ • h).translate2 s) z ≤ d * S / (A + ε) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_eq ?_)
    rw [hdist, div_pow, mul_pow, hS, hs]
    field_simp
    ring
  have hNormHLeS : norm2 h ≤ S := (sq_le_sq₀ hNormHNonneg hS0).1 (by rw [hS, hNormSqDecomp]; nlinarith)
  have e1 : dist ((ξ⁻¹ • h).translate2 s) z * norm2 h ≤ d * S / (A + ε) * S := mul_le_mul hD hNormHLeS hNormHNonneg
      (by positivity)
  have e2 : d * S / (A + ε) * S = d * (A + ε) + d * m ^ 2 / (A + ε) := by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, hS]
    field_simp
  have hSMulMEq : s * m = d * m ^ 2 / (A + ε) + μ * m - (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hs]; ring
  have hNormSqDivXiEq : norm2 h ^ 2 / ξ = A ^ 2 / ξ + (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hNormSqDecomp]; ring
  linarith

end PolynomialAction
end LocalModels
end AuxiliaryTheory
